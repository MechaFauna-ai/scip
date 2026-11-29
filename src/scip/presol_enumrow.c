/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */
/*                                                                           */
/*                  This file is part of the program and library             */
/*         SCIP --- Solving Constraint Integer Programs                      */
/*                                                                           */
/*  Copyright (c) 2002-2026 Zuse Institute Berlin (ZIB)                      */
/*                                                                           */
/*  Licensed under the Apache License, Version 2.0 (the "License");          */
/*  you may not use this file except in compliance with the License.         */
/*  You may obtain a copy of the License at                                  */
/*                                                                           */
/*      http://www.apache.org/licenses/LICENSE-2.0                           */
/*                                                                           */
/*  Unless required by applicable law or agreed to in writing, software      */
/*  distributed under the License is distributed on an "AS IS" BASIS,        */
/*  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. */
/*  See the License for the specific language governing permissions and      */
/*  limitations under the License.                                           */
/*                                                                           */
/*  You should have received a copy of the Apache-2.0 license                */
/*  along with SCIP; see the file LICENSE. If not visit scipopt.org.         */
/*                                                                           */
/* * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * */

/**@file   presol_enumrow.c
 * @ingroup DEFPLUGINS_PRESOL
 * @brief  small binary row enumeration probing presolver
 *
 * For pure-binary rows with at most ENUMROW_MAXROWSIZE unfixed binary variables,
 * exhaustively enumerates all feasible 0/1 assignments in probing mode with full
 * domain propagation, intersecting the deduced variable bounds across all feasible
 * leaves to derive global bound tightenings, variable fixings, aggregations, and
 * cliques that single-variable probing cannot detect.
 */

/*---+----1----+----2----+----3----+----4----+----5----+----6----+----7----+----8----+----9----+----0----+----1----+----2*/

#include <stdint.h>

#include "blockmemshell/memory.h"
#include "scip/presol_enumrow.h"
#include "scip/pub_matrix.h"
#include "scip/pub_message.h"
#include "scip/pub_misc_sort.h"
#include "scip/pub_presol.h"
#include "scip/pub_tree.h"
#include "scip/pub_var.h"
#include "scip/scip_exact.h"
#include "scip/scip_general.h"
#include "scip/scip_mem.h"
#include "scip/scip_message.h"
#include "scip/scip_numerics.h"
#include "scip/scip_param.h"
#include "scip/scip_presol.h"
#include "scip/scip_prob.h"
#include "scip/scip_probing.h"
#include "scip/scip_solvingstats.h"
#include "scip/scip_tree.h"
#include "scip/scip_var.h"


#define PRESOL_NAME             "enumrow"
#define PRESOL_DESC             "enumeration probing on small binary rows"
#define PRESOL_PRIORITY         -150000 /**< priority of the presolver */
#define PRESOL_MAXROUNDS              2 /**< maximal number of presolving rounds */
#define PRESOL_TIMING           SCIP_PRESOLTIMING_EXHAUSTIVE

#define ENUMROW_MAXROWSIZE            8 /**< maximum number of unfixed binaries in an enumerated row */
#define ENUMROW_MAXSOLS             256 /**< 2^ENUMROW_MAXROWSIZE */
#define ENUMROW_MAXROWS             300 /**< maximum number of candidate rows to enumerate per call */
#define ENUMROW_MAXFAILS              8 /**< maximum consecutive unsuccessful rows before stopping */
#define ENUMROW_MAXPROPROUNDS        10 /**< propagation rounds per probing node */
#define ENUMROW_MAXROWNODES         512 /**< maximum probing nodes per row */
#define ENUMROW_MAXROWWORK        50000 /**< maximum domain changes per row */
#define ENUMROW_MAXTOTALWORK     400000 /**< maximum total domain changes per presolve call */
#define ENUMROW_MAXOVERLAPPCT        50 /**< maximum overlap percentage between selected rows */

#define ENUMROW_CHECK(x) do { if( (retcode = (x)) != SCIP_OKAY ) goto TERMINATE; } while( FALSE )


/** candidate pure-binary row extracted from SCIPmatrix */
typedef struct
{
   SCIP_Real             score;              /**< descending priority score */
   uint64_t              signature;          /**< 64-bit bloom filter of variable probindices */
   SCIP_VAR*             vars[ENUMROW_MAXROWSIZE]; /**< unfixed binary variables in row (sorted by probindex) */
   int                   varinds[ENUMROW_MAXROWSIZE]; /**< sorted probindices */
   int                   nvars;              /**< number of unfixed binary variables (2..ENUMROW_MAXROWSIZE) */
} ENUMROW_CAND;


/** sorts small integer/var pair array in ascending probindex order */
static
void sortSmallVars(
   int*                  inds,
   SCIP_VAR**            vars,
   int                   n
   )
{
   int i;

   for( i = 1; i < n; ++i )
   {
      int key = inds[i];
      SCIP_VAR* keyvar = vars[i];
      int j = i - 1;

      while( j >= 0 && inds[j] > key )
      {
         inds[j + 1] = inds[j];
         vars[j + 1] = vars[j];
         --j;
      }
      inds[j + 1] = key;
      vars[j + 1] = keyvar;
   }
}


/** computes sorted array overlap count */
static
int countSortedOverlap(
   const int*            a,
   int                   na,
   const int*            b,
   int                   nb
   )
{
   int ia = 0;
   int ib = 0;
   int ov = 0;

   while( ia < na && ib < nb )
   {
      if( a[ia] < b[ib] )
         ++ia;
      else if( a[ia] > b[ib] )
         ++ib;
      else
      {
         ++ov;
         ++ia;
         ++ib;
      }
   }
   return ov;
}


/** propagates current probing node and returns domain changes performed at this node */
static
SCIP_RETCODE propagateEnumNode(
   SCIP*                 scip,
   SCIP_Bool*            cutoff,
   SCIP_Longint*         work
   )
{
   SCIP_DOMCHG* domchg;
   SCIP_Longint ndomreds = 0;

   *cutoff = FALSE;
   SCIP_CALL( SCIPpropagateProbingImplications(scip, cutoff) );

   if( !(*cutoff) )
   {
      SCIP_CALL( SCIPpropagateProbing(scip, ENUMROW_MAXPROPROUNDS, cutoff, &ndomreds) );
   }

   domchg = SCIPnodeGetDomchg(SCIPgetCurrentNode(scip));
   *work += 1LL + (domchg != NULL ? (SCIP_Longint)SCIPdomchgGetNBoundchgs(domchg) : 0LL);

   return SCIP_OKAY;
}


/** copy method for presolver plugin */
static
SCIP_DECL_PRESOLCOPY(presolCopyEnumrow)
{  /*lint --e{715}*/
   assert(scip != NULL);
   assert(presol != NULL);

   SCIP_STRINGEQ( SCIPpresolGetName(presol), PRESOL_NAME, SCIP_INVALIDCALL );

   SCIP_CALL( SCIPincludePresolEnumrow(scip) );

   return SCIP_OKAY;
}


/** execution method of presolver */
static
SCIP_DECL_PRESOLEXEC(presolExecEnumrow)
{  /*lint --e{715}*/
   SCIP_RETCODE retcode = SCIP_OKAY;
   SCIP_MATRIX* matrix = NULL;
   ENUMROW_CAND* cands = NULL;
   int* candorder = NULL;
   SCIP_Real* candscores = NULL;
   int* selected = NULL;
   SCIP_Real* glblb = NULL;
   SCIP_Real* glbub = NULL;
   SCIP_Real* worstlb = NULL;
   SCIP_Real* worstub = NULL;
   int* candvars = NULL;
   SCIP_Bool* candmark = NULL;
   SCIP_VAR** candvarptrs = NULL;
   SCIP_Bool initialized = FALSE;
   SCIP_Bool complete = FALSE;
   SCIP_Bool infeasible = FALSE;
   int ncands = 0;
   int nselected = 0;
   int allocvars = 0;
   int nrows;
   int r;
   int s;
   int nfails = 0;
   SCIP_Longint totalwork = 0;

   assert(scip != NULL);
   assert(result != NULL);

   *result = SCIP_DIDNOTRUN;

   if( SCIPdoNotAggr(scip) || SCIPdoNotMultaggr(scip) || SCIPisExact(scip) || SCIPgetNBinVars(scip) < 2 )
      return SCIP_OKAY;

   if( SCIPisStopped(scip) )
      return SCIP_OKAY;

   SCIP_CALL( SCIPmatrixCreate(scip, &matrix, TRUE, &initialized, &complete, &infeasible,
         naddconss, ndelconss, nchgcoefs, nchgbds, nfixedvars) );

   if( infeasible )
   {
      *result = SCIP_CUTOFF;
      return SCIP_OKAY;
   }

   if( !initialized )
      return SCIP_OKAY;

   nrows = SCIPmatrixGetNRows(matrix);
   if( nrows <= 0 )
   {
      SCIPmatrixFree(scip, &matrix);
      return SCIP_OKAY;
   }

   *result = SCIP_DIDNOTFIND;

   /* collect pure-binary candidate rows with 2..ENUMROW_MAXROWSIZE unfixed binaries */
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &cands, nrows) );
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &candorder, nrows) );
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &candscores, nrows) );

   for( r = 0; r < nrows; ++r )
   {
      int* colinds = SCIPmatrixGetRowIdxPtr(matrix, r);
      int rownnz = SCIPmatrixGetRowNNonzs(matrix, r);
      ENUMROW_CAND cand;
      SCIP_Bool valid = TRUE;
      SCIP_Real scoresum = 0.0;
      int i;

      if( rownnz < 2 )
         continue;

      cand.nvars = 0;
      cand.signature = 0;

      for( i = 0; i < rownnz; ++i )
      {
         int col = colinds[i];
         SCIP_VAR* var = SCIPmatrixGetVar(matrix, col);
         int pidx;
         SCIP_Real lb;
         SCIP_Real ub;

         if( var == NULL || SCIPvarIsDeleted(var) || !SCIPvarIsActive(var) )
         {
            valid = FALSE;
            break;
         }

         lb = SCIPvarGetLbGlobal(var);
         ub = SCIPvarGetUbGlobal(var);

         /* skip already fixed variables */
         if( SCIPisEQ(scip, lb, ub) )
            continue;

         if( !SCIPvarIsBinary(var) || cand.nvars >= ENUMROW_MAXROWSIZE )
         {
            valid = FALSE;
            break;
         }

         pidx = SCIPvarGetProbindex(var);
         if( pidx < 0 )
         {
            valid = FALSE;
            break;
         }

         cand.vars[cand.nvars] = var;
         cand.varinds[cand.nvars] = pidx;
         cand.signature |= ((uint64_t)1 << ((unsigned)((uint64_t)pidx * 2654435761ULL) & 63U));
         ++cand.nvars;

         scoresum += (SCIP_Real)SCIPmatrixGetColNNonzs(matrix, col)
            + (SCIP_Real)SCIPvarGetNCliques(var, FALSE) + (SCIP_Real)SCIPvarGetNCliques(var, TRUE)
            + 0.5 * ((SCIP_Real)SCIPvarGetNImpls(var, FALSE) + (SCIP_Real)SCIPvarGetNImpls(var, TRUE));
      }

      if( !valid || cand.nvars < 2 )
         continue;

      sortSmallVars(cand.varinds, cand.vars, cand.nvars);

      /* slightly prefer tightly constrained rows (equations / smaller rows with high connectivity) */
      cand.score = scoresum / (SCIP_Real)cand.nvars;
      if( SCIPisEQ(scip, SCIPmatrixGetRowLhs(matrix, r), SCIPmatrixGetRowRhs(matrix, r)) )
         cand.score *= 1.5;

      cands[ncands] = cand;
      candorder[ncands] = ncands;
      candscores[ncands] = cand.score;
      ++ncands;
   }

   /* free matrix before modifying problem or entering probing mode */
   SCIPmatrixFree(scip, &matrix);

   if( ncands == 0 )
      goto TERMINATE;

   /* sort candidates by descending score */
   SCIPsortDownRealInt(candscores, candorder, ncands);

   /* select up to ENUMROW_MAXROWS non-overlapping rows */
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &selected, MIN(ncands, ENUMROW_MAXROWS)) );

   for( r = 0; r < ncands && nselected < ENUMROW_MAXROWS; ++r )
   {
      int idx = candorder[r];
      const ENUMROW_CAND* cr = &cands[idx];
      SCIP_Bool toosimilar = FALSE;
      int j;

      for( j = 0; j < nselected; ++j )
      {
         const ENUMROW_CAND* cs = &cands[selected[j]];
         int minlen;
         int ov;

         if( (cr->signature & cs->signature) == 0 )
            continue;

         minlen = MIN(cr->nvars, cs->nvars);
         ov = countSortedOverlap(cr->varinds, cr->nvars, cs->varinds, cs->nvars);
         if( 100 * ov > ENUMROW_MAXOVERLAPPCT * minlen )
         {
            toosimilar = TRUE;
            break;
         }
      }

      if( !toosimilar )
         selected[nselected++] = idx;
   }

   allocvars = SCIPgetNVars(scip);
   if( allocvars <= 0 || nselected == 0 )
      goto TERMINATE;

   ENUMROW_CHECK( SCIPallocBufferArray(scip, &glblb, allocvars) );
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &glbub, allocvars) );
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &worstlb, allocvars) );
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &worstub, allocvars) );
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &candvars, allocvars) );
   ENUMROW_CHECK( SCIPallocClearBufferArray(scip, &candmark, allocvars) );
   ENUMROW_CHECK( SCIPallocBufferArray(scip, &candvarptrs, allocvars) );

   /* enumerate each selected row in probing mode */
   for( s = 0; s < nselected; ++s )
   {
      const ENUMROW_CAND* cr = &cands[selected[s]];
      SCIP_VAR* rowvars[ENUMROW_MAXROWSIZE];
      SCIP_VAR* branchvar[ENUMROW_MAXROWSIZE];
      int branchval[ENUMROW_MAXROWSIZE];
      unsigned char sols[ENUMROW_MAXSOLS][ENUMROW_MAXROWSIZE];
      SCIP_VAR** vars;
      SCIP_NODE* probingroot;
      int nvars;
      int k = 0;
      int sp = 0;
      int nsols = 0;
      int minactive;
      int maxactive = 0;
      int ncandvars = 0;
      int nodesvisited = 0;
      SCIP_Longint rowwork = 0;
      SCIP_Bool aborted = FALSE;
      SCIP_Bool reduced = FALSE;
      int i;

      if( totalwork >= ENUMROW_MAXTOTALWORK || nfails >= ENUMROW_MAXFAILS || SCIPisStopped(scip) )
         break;

      {
         SCIP_Bool clqcutoff = FALSE;

         /* clean up dirty cliques from prior aggregations/fixings before multi-level probing,
          * since conflict analysis inside SCIPpropagateProbing calls SCIPshrinkDisjunctiveVarSet
          * which assumes all unfixed variables remaining in cliques are active (probindex >= 0)
          */
         ENUMROW_CHECK( SCIPcleanupCliques(scip, &clqcutoff) );
         if( clqcutoff )
         {
            *result = SCIP_CUTOFF;
            goto TERMINATE;
         }
      }

      /* refresh active unfixed binary variables of this row */
      for( i = 0; i < cr->nvars; ++i )
      {
         SCIP_VAR* v = cr->vars[i];

         if( v == NULL || SCIPvarIsDeleted(v) || !SCIPvarIsActive(v) || !SCIPvarIsBinary(v) )
         {
            k = 0;
            break;
         }
         if( SCIPvarGetLbGlobal(v) < 0.5 && SCIPvarGetUbGlobal(v) > 0.5 )
            rowvars[k++] = v;
      }

      if( k < 2 )
         continue;

      vars = SCIPgetVars(scip);
      nvars = SCIPgetNVars(scip);
      if( nvars > allocvars )
         break;

      for( i = 0; i < nvars; ++i )
      {
         glblb[i] = SCIPvarGetLbGlobal(vars[i]);
         glbub[i] = SCIPvarGetUbGlobal(vars[i]);
      }

      minactive = k;

      ENUMROW_CHECK( SCIPstartProbing(scip) );
      probingroot = SCIPgetCurrentNode(scip);

      /* explicit DFS over all 0/1 assignments of rowvars[0..k-1] */
      for( ;; )
      {
         int bidx = -1;
         SCIP_Bool dobacktrack = FALSE;

         for( i = 0; i < k; ++i )
         {
            if( SCIPvarGetLbLocal(rowvars[i]) < 0.5 && SCIPvarGetUbLocal(rowvars[i]) > 0.5 )
            {
               bidx = i;
               break;
            }
         }

         if( bidx == -1 )
         {
            /* feasible leaf: all row binaries are fixed and propagated */
            int activecnt = 0;

            assert(nsols < ENUMROW_MAXSOLS);

            if( nsols == 0 )
            {
               SCIP_NODE* node;

               /* collect variables whose bounds changed along probing path */
               for( node = SCIPgetCurrentNode(scip); node != probingroot && node != NULL; node = SCIPnodeGetParent(node) )
               {
                  SCIP_DOMCHG* domchg = SCIPnodeGetDomchg(node);
                  int nchg;
                  int c;

                  if( domchg == NULL )
                     continue;

                  nchg = SCIPdomchgGetNBoundchgs(domchg);
                  for( c = 0; c < nchg; ++c )
                  {
                     SCIP_BOUNDCHG* bchg = SCIPdomchgGetBoundchg(domchg, c);
                     SCIP_VAR* v = SCIPboundchgGetVar(bchg);
                     int pidx;

                     if( v == NULL || !SCIPvarIsActive(v) )
                        continue;

                     pidx = SCIPvarGetProbindex(v);
                     if( pidx < 0 || pidx >= nvars || candmark[pidx] )
                        continue;

                     {
                        SCIP_Real loclb = SCIPvarGetLbLocal(v);
                        SCIP_Real locub = SCIPvarGetUbLocal(v);

                        if( SCIPisGT(scip, loclb, glblb[pidx]) || SCIPisLT(scip, locub, glbub[pidx]) )
                        {
                           candmark[pidx] = TRUE;
                           candvars[ncandvars++] = pidx;
                           worstlb[pidx] = loclb;
                           worstub[pidx] = locub;
                        }
                     }
                  }
               }
            }
            else
            {
               int j = 0;

               while( j < ncandvars )
               {
                  int pidx = candvars[j];
                  SCIP_Real loclb = SCIPvarGetLbLocal(vars[pidx]);
                  SCIP_Real locub = SCIPvarGetUbLocal(vars[pidx]);

                  if( loclb < worstlb[pidx] )
                     worstlb[pidx] = loclb;
                  if( locub > worstub[pidx] )
                     worstub[pidx] = locub;

                  if( SCIPisLE(scip, worstlb[pidx], glblb[pidx]) && SCIPisGE(scip, worstub[pidx], glbub[pidx]) )
                  {
                     candmark[pidx] = FALSE;
                     candvars[j] = candvars[--ncandvars];
                  }
                  else
                  {
                     ++j;
                  }
               }
            }

            for( i = 0; i < k; ++i )
            {
               unsigned char val = (SCIPvarGetLbLocal(rowvars[i]) > 0.5) ? 1 : 0;
               sols[nsols][i] = val;
               activecnt += (int)val;
            }
            if( activecnt < minactive )
               minactive = activecnt;
            if( activecnt > maxactive )
               maxactive = activecnt;
            ++nsols;
            dobacktrack = TRUE;
         }
         else
         {
            SCIP_Bool cutoff = FALSE;

            if( nodesvisited >= ENUMROW_MAXROWNODES || rowwork >= ENUMROW_MAXROWWORK
               || totalwork + rowwork >= ENUMROW_MAXTOTALWORK || SCIPisStopped(scip) )
            {
               aborted = TRUE;
               break;
            }

            ENUMROW_CHECK( SCIPnewProbingNode(scip) );
            branchvar[sp] = rowvars[bidx];
            branchval[sp] = 0;
            ++sp;
            ++nodesvisited;

            ENUMROW_CHECK( SCIPfixVarProbing(scip, branchvar[sp - 1], 0.0) );
            ENUMROW_CHECK( propagateEnumNode(scip, &cutoff, &rowwork) );
            dobacktrack = cutoff;
         }

         if( dobacktrack )
         {
            while( sp > 0 )
            {
               ENUMROW_CHECK( SCIPbacktrackProbing(scip, sp - 1) );

               if( branchval[sp - 1] == 0 )
               {
                  SCIP_Bool cutoff = FALSE;

                  if( nodesvisited >= ENUMROW_MAXROWNODES || rowwork >= ENUMROW_MAXROWWORK
                     || totalwork + rowwork >= ENUMROW_MAXTOTALWORK || SCIPisStopped(scip) )
                  {
                     aborted = TRUE;
                     break;
                  }

                  branchval[sp - 1] = 1;
                  ENUMROW_CHECK( SCIPnewProbingNode(scip) );
                  ++nodesvisited;

                  ENUMROW_CHECK( SCIPfixVarProbing(scip, branchvar[sp - 1], 1.0) );
                  ENUMROW_CHECK( propagateEnumNode(scip, &cutoff, &rowwork) );

                  if( !cutoff )
                     break;
               }
               else
               {
                  --sp;
               }
            }

            if( aborted || sp == 0 )
               break;
         }
      }

      ENUMROW_CHECK( SCIPendProbing(scip) );
      totalwork += rowwork;

      /* snapshot variable pointers and clear candmark before applying deductions, since
       * tightening an integer variable to [0,1] can convert its type to binary and reorder SCIPgetVars()
       */
      for( i = 0; i < ncandvars; ++i )
      {
         int pidx = candvars[i];
         candvarptrs[i] = vars[pidx];
         candmark[pidx] = FALSE;
      }

      /* apply deductions only on complete enumerations */
      if( aborted )
         continue;

      if( nsols == 0 )
      {
         *result = SCIP_CUTOFF;
         goto TERMINATE;
      }

      /* 1. apply worst-case bound tightenings across all feasible leaves */
      for( i = 0; i < ncandvars; ++i )
      {
         int pidx = candvars[i];
         SCIP_VAR* v = candvarptrs[i];
         SCIP_Bool tightened = FALSE;
         SCIP_Bool inf = FALSE;

         if( SCIPvarIsDeleted(v) || !SCIPvarIsActive(v) )
            continue;

         if( SCIPisGT(scip, worstlb[pidx], SCIPvarGetLbGlobal(v)) )
         {
            ENUMROW_CHECK( SCIPtightenVarLb(scip, v, worstlb[pidx], FALSE, &inf, &tightened) );
            if( inf )
            {
               *result = SCIP_CUTOFF;
               goto TERMINATE;
            }
            if( tightened )
            {
               if( SCIPisEQ(scip, SCIPvarGetLbGlobal(v), SCIPvarGetUbGlobal(v)) )
                  ++(*nfixedvars);
               else
                  ++(*nchgbds);
               reduced = TRUE;
            }
         }

         if( SCIPisLT(scip, worstub[pidx], SCIPvarGetUbGlobal(v)) )
         {
            ENUMROW_CHECK( SCIPtightenVarUb(scip, v, worstub[pidx], FALSE, &inf, &tightened) );
            if( inf )
            {
               *result = SCIP_CUTOFF;
               goto TERMINATE;
            }
            if( tightened )
            {
               if( SCIPisEQ(scip, SCIPvarGetLbGlobal(v), SCIPvarGetUbGlobal(v)) )
                  ++(*nfixedvars);
               else
                  ++(*nchgbds);
               reduced = TRUE;
            }
         }
      }

      /* 2. add whole-row clique if all feasible solutions have <= 1 active (or >= k-1 active) binary */
      if( k >= 2 && (maxactive <= 1 || minactive >= k - 1) && SCIPgetNCliques(scip) < 50000 )
      {
         SCIP_Bool clqvals[ENUMROW_MAXROWSIZE];
         SCIP_Bool clqval = (maxactive <= 1) ? TRUE : FALSE;
         SCIP_Bool inf = FALSE;
         int nclqbdchgs = 0;

         for( i = 0; i < k; ++i )
            clqvals[i] = clqval;

         ENUMROW_CHECK( SCIPaddClique(scip, rowvars, clqvals, k, FALSE, &inf, &nclqbdchgs) );
         if( inf )
         {
            *result = SCIP_CUTOFF;
            goto TERMINATE;
         }
         if( nclqbdchgs > 0 )
         {
            *nchgbds += nclqbdchgs;
            reduced = TRUE;
         }
      }

      /* 3. detect identical / complementary binary pairs and pairwise cliques among row variables */
      for( i = 0; i < k - 1; ++i )
      {
         int j;

         if( SCIPvarIsDeleted(rowvars[i]) || !SCIPvarIsActive(rowvars[i])
            || SCIPvarGetLbGlobal(rowvars[i]) > 0.5 || SCIPvarGetUbGlobal(rowvars[i]) < 0.5 )
            continue;

         for( j = i + 1; j < k; ++j )
         {
            SCIP_Bool seen00 = FALSE;
            SCIP_Bool seen01 = FALSE;
            SCIP_Bool seen10 = FALSE;
            SCIP_Bool seen11 = FALSE;
            int sol;

            if( SCIPvarIsDeleted(rowvars[j]) || !SCIPvarIsActive(rowvars[j])
               || SCIPvarGetLbGlobal(rowvars[j]) > 0.5 || SCIPvarGetUbGlobal(rowvars[j]) < 0.5 )
               continue;

            for( sol = 0; sol < nsols; ++sol )
            {
               unsigned char vi = sols[sol][i];
               unsigned char vj = sols[sol][j];

               if( vi == 0 && vj == 0 )
                  seen00 = TRUE;
               else if( vi == 0 && vj == 1 )
                  seen01 = TRUE;
               else if( vi == 1 && vj == 0 )
                  seen10 = TRUE;
               else
                  seen11 = TRUE;

               if( seen00 && seen01 && seen10 && seen11 )
                  break;
            }

            if( !seen01 && !seen10 )
            {
               /* rowvars[i] == rowvars[j] */
               SCIP_Bool inf = FALSE;
               SCIP_Bool redundant = FALSE;
               SCIP_Bool aggregated = FALSE;

               ENUMROW_CHECK( SCIPaggregateVars(scip, rowvars[i], rowvars[j], 1.0, -1.0, 0.0,
                     &inf, &redundant, &aggregated) );
               if( inf )
               {
                  *result = SCIP_CUTOFF;
                  goto TERMINATE;
               }
               if( aggregated )
               {
                  ++(*naggrvars);
                  reduced = TRUE;
                  if( !SCIPvarIsActive(rowvars[i]) )
                     break;
               }
            }
            else if( !seen00 && !seen11 )
            {
               /* rowvars[i] + rowvars[j] == 1 */
               SCIP_Bool inf = FALSE;
               SCIP_Bool redundant = FALSE;
               SCIP_Bool aggregated = FALSE;

               ENUMROW_CHECK( SCIPaggregateVars(scip, rowvars[i], rowvars[j], 1.0, 1.0, 1.0,
                     &inf, &redundant, &aggregated) );
               if( inf )
               {
                  *result = SCIP_CUTOFF;
                  goto TERMINATE;
               }
               if( aggregated )
               {
                  ++(*naggrvars);
                  reduced = TRUE;
                  if( !SCIPvarIsActive(rowvars[i]) )
                     break;
               }
            }
            else if( (!seen00 || !seen01 || !seen10 || !seen11) && SCIPgetNCliques(scip) < 50000 )
            {
               SCIP_VAR* pairvars[2];
               SCIP_Bool pairvals[2];
               SCIP_Bool inf = FALSE;
               int nclqbdchgs = 0;

               pairvars[0] = rowvars[i];
               pairvars[1] = rowvars[j];

               if( !seen11 )
               {
                  pairvals[0] = TRUE;
                  pairvals[1] = TRUE;
               }
               else if( !seen00 )
               {
                  pairvals[0] = FALSE;
                  pairvals[1] = FALSE;
               }
               else if( !seen10 )
               {
                  pairvals[0] = TRUE;
                  pairvals[1] = FALSE;
               }
               else
               {
                  pairvals[0] = FALSE;
                  pairvals[1] = TRUE;
               }

               ENUMROW_CHECK( SCIPaddClique(scip, pairvars, pairvals, 2, FALSE, &inf, &nclqbdchgs) );
               if( inf )
               {
                  *result = SCIP_CUTOFF;
                  goto TERMINATE;
               }
               if( nclqbdchgs > 0 )
               {
                  *nchgbds += nclqbdchgs;
                  reduced = TRUE;
               }
            }
         }
      }

      if( reduced )
      {
         *result = SCIP_SUCCESS;
         nfails = 0;
      }
      else
      {
         ++nfails;
      }
   }

TERMINATE:
   if( SCIPinProbing(scip) )
   {
      SCIP_RETCODE endret = SCIPendProbing(scip);
      if( retcode == SCIP_OKAY )
         retcode = endret;
   }
   if( matrix != NULL )
      SCIPmatrixFree(scip, &matrix);

   SCIPfreeBufferArrayNull(scip, &candvarptrs);
   SCIPfreeBufferArrayNull(scip, &candmark);
   SCIPfreeBufferArrayNull(scip, &candvars);
   SCIPfreeBufferArrayNull(scip, &worstub);
   SCIPfreeBufferArrayNull(scip, &worstlb);
   SCIPfreeBufferArrayNull(scip, &glbub);
   SCIPfreeBufferArrayNull(scip, &glblb);
   SCIPfreeBufferArrayNull(scip, &selected);
   SCIPfreeBufferArrayNull(scip, &candscores);
   SCIPfreeBufferArrayNull(scip, &candorder);
   SCIPfreeBufferArrayNull(scip, &cands);

   return retcode;
}


/** creates the enumrow presolver and includes it in SCIP */
SCIP_RETCODE SCIPincludePresolEnumrow(
   SCIP*                 scip                /**< SCIP data structure */
   )
{
   SCIP_PRESOL* presol;

   assert(scip != NULL);

   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, PRESOL_NAME, PRESOL_DESC, PRESOL_PRIORITY,
         PRESOL_MAXROUNDS, PRESOL_TIMING, presolExecEnumrow, NULL) );
   assert(presol != NULL);

   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyEnumrow) );

   return SCIP_OKAY;
}
