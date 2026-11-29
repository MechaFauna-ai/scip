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

/**@file   presol_cliquelift.c
 * @ingroup DEFPLUGINS_PRESOL
 * @brief  clique-table-based set-packing lifting and set-partitioning fixing presolver
 */

#include "blockmemshell/memory.h"
#include "scip/cons_setppc.h"
#include "scip/presol_cliquelift.h"
#include "scip/pub_cons.h"
#include "scip/pub_implics.h"
#include "scip/pub_message.h"
#include "scip/pub_presol.h"
#include "scip/pub_var.h"
#include "scip/scip_cons.h"
#include "scip/scip_exact.h"
#include "scip/scip_general.h"
#include "scip/scip_mem.h"
#include "scip/scip_message.h"
#include "scip/scip_param.h"
#include "scip/scip_presol.h"
#include "scip/scip_prob.h"
#include "scip/scip_solvingstats.h"
#include "scip/scip_var.h"


#define PRESOL_NAME            "cliquelift"
#define PRESOL_DESC            "lifts set-packing constraints and fixes variables in set-partitioning constraints via the global clique table"
#define PRESOL_PRIORITY        -200000 /**< run after exhaustive probing populates the clique table */
#define PRESOL_MAXROUNDS            -1 /**< maximal number of presolving rounds (-1: unlimited) */
#define PRESOL_TIMING           SCIP_PRESOLTIMING_EXHAUSTIVE

#define DEFAULT_MAXWORK        2000000 /**< maximal clique-check work units per call */
#define DEFAULT_MAXLIFTPERCONS      64 /**< maximal number of lifted variables per set-packing constraint */
#define DEFAULT_MAXTOTALNEWNNZ   25000 /**< maximal total lifted nonzeros per presolving call */
#define DEFAULT_MAXCONSSIZE        128 /**< skip setppc constraints larger than this */

/*
 * Data structures
 */

struct SCIP_PresolData
{
   int                   lastncliques;       /**< clique count at last execution */
   int                   cumulativelifted;   /**< cumulative lifted nonzeros across calls in current solving run */
   int                   maxwork;            /**< maximal work units per call */
   int                   maxliftpercons;     /**< maximal lifted variables per constraint */
   int                   maxtotalnewnnz;     /**< maximal total lifted nonzeros across calls */
   int                   maxconssize;        /**< maximal constraint size to process */
};


/*
 * Callback methods of presolver
 */

/** copy method for presolver plugins */
static
SCIP_DECL_PRESOLCOPY(presolCopyCliquelift)
{  /*lint --e{715}*/
   assert(scip != NULL);
   assert(presol != NULL);

   SCIP_STRINGEQ( SCIPpresolGetName(presol), PRESOL_NAME, SCIP_INVALIDCALL );

   SCIP_CALL( SCIPincludePresolCliquelift(scip) );

   return SCIP_OKAY;
}

/** destructor of presolver to free user data */
static
SCIP_DECL_PRESOLFREE(presolFreeCliquelift)
{  /*lint --e{715}*/
   SCIP_PRESOLDATA* presoldata;

   presoldata = SCIPpresolGetData(presol);
   assert(presoldata != NULL);

   SCIPfreeBlockMemory(scip, &presoldata);
   SCIPpresolSetData(presol, NULL);

   return SCIP_OKAY;
}

/** initialization method of presolver (called after problem was transformed) */
static
SCIP_DECL_PRESOLINIT(presolInitCliquelift)
{  /*lint --e{715}*/
   SCIP_PRESOLDATA* presoldata;

   presoldata = SCIPpresolGetData(presol);
   assert(presoldata != NULL);

   presoldata->lastncliques = -1;
   presoldata->cumulativelifted = 0;

   return SCIP_OKAY;
}

/** presolving initialization method of presolver (called when presolving is about to begin) */
static
SCIP_DECL_PRESOLINITPRE(presolInitpreCliquelift)
{  /*lint --e{715}*/
   SCIP_PRESOLDATA* presoldata;

   presoldata = SCIPpresolGetData(presol);
   assert(presoldata != NULL);

   presoldata->lastncliques = -1;
   presoldata->cumulativelifted = 0;

   return SCIP_OKAY;
}

/** execution method of presolver */
static
SCIP_DECL_PRESOLEXEC(presolExecCliquelift)
{  /*lint --e{715}*/
   SCIP_PRESOLDATA* presoldata;
   SCIP_CONSHDLR* setppchdlr;
   SCIP_CONS** conss;
   SCIP_VAR** litvars;
   SCIP_Bool* litvals;
   SCIP_VAR** candvars;
   SCIP_Bool* candvals;
   SCIP_VAR** extvars;
   SCIP_Bool* extvals;
   int* varseen;
   int* litseen;
   int nconss;
   int nprobvars;
   int ncliques;
   int stamp;
   int candsize;
   int totallifted;
   SCIP_Longint work;
   int c;

   assert(scip != NULL);
   assert(presol != NULL);
   assert(result != NULL);

   *result = SCIP_DIDNOTRUN;

   if( SCIPisExact(scip) || SCIPisStopped(scip) )
      return SCIP_OKAY;

   presoldata = SCIPpresolGetData(presol);
   assert(presoldata != NULL);

   ncliques = SCIPgetNCliques(scip);
   if( ncliques <= 0 )
      return SCIP_OKAY;

   /* skip if clique table has not grown since last call or cumulative lift cap reached */
   if( ncliques == presoldata->lastncliques || presoldata->cumulativelifted >= presoldata->maxtotalnewnnz )
      return SCIP_OKAY;

   setppchdlr = SCIPfindConshdlr(scip, "setppc");
   if( setppchdlr == NULL )
      return SCIP_OKAY;

   nconss = SCIPconshdlrGetNConss(setppchdlr);
   nprobvars = SCIPgetNVars(scip);
   if( nconss <= 0 || nprobvars <= 0 )
      return SCIP_OKAY;

   conss = SCIPconshdlrGetConss(setppchdlr);
   assert(conss != NULL);

   *result = SCIP_DIDNOTFIND;

   candsize = 2 * nprobvars;
   SCIP_CALL( SCIPallocBufferArray(scip, &litvars, presoldata->maxconssize) );
   SCIP_CALL( SCIPallocBufferArray(scip, &litvals, presoldata->maxconssize) );
   SCIP_CALL( SCIPallocBufferArray(scip, &candvars, candsize) );
   SCIP_CALL( SCIPallocBufferArray(scip, &candvals, candsize) );
   SCIP_CALL( SCIPallocBufferArray(scip, &extvars, presoldata->maxliftpercons) );
   SCIP_CALL( SCIPallocBufferArray(scip, &extvals, presoldata->maxliftpercons) );
   SCIP_CALL( SCIPallocClearBufferArray(scip, &varseen, nprobvars) );
   SCIP_CALL( SCIPallocClearBufferArray(scip, &litseen, 2 * nprobvars) );

   stamp = 0;
   totallifted = presoldata->cumulativelifted;
   work = 0;

   for( c = 0; c < nconss && !SCIPisStopped(scip); ++c )
   {
      SCIP_CONS* cons;
      SCIP_SETPPCTYPE type;
      SCIP_VAR** cvars;
      SCIP_CLIQUE** varcliques;
      int cnvars;
      int nlits;
      int bestidx;
      int bestnclq;
      int ncands;
      int i;
      SCIP_Bool skipcons;

      if( work >= presoldata->maxwork || totallifted >= presoldata->maxtotalnewnnz )
         break;

      cons = conss[c];
      if( cons == NULL || !SCIPconsIsActive(cons) || SCIPconsIsDeleted(cons)
         || SCIPconsIsModifiable(cons) || SCIPconsIsLocal(cons) )
         continue;

      type = SCIPgetTypeSetppc(scip, cons);
      if( type != SCIP_SETPPCTYPE_PACKING && type != SCIP_SETPPCTYPE_PARTITIONING )
         continue;

      cnvars = SCIPgetNVarsSetppc(scip, cons);
      if( cnvars < 2 || cnvars > presoldata->maxconssize )
         continue;

      cvars = SCIPgetVarsSetppc(scip, cons);
      assert(cvars != NULL);

      /* advance generation stamp; reset arrays on wrap-around */
      ++stamp;
      if( stamp == INT_MAX )
      {
         BMSclearMemoryArray(varseen, nprobvars);
         BMSclearMemoryArray(litseen, 2 * nprobvars);
         stamp = 1;
      }

      /* collect active unfixed binary literals of this constraint */
      nlits = 0;
      skipcons = FALSE;
      bestidx = -1;
      bestnclq = INT_MAX;

      for( i = 0; i < cnvars; ++i )
      {
         SCIP_VAR* pvar;
         SCIP_Bool negated;
         SCIP_Bool pval;
         int pidx;
         int vclqs;

         pvar = cvars[i];
         negated = FALSE;
         SCIP_CALL( SCIPgetProbvarBinary(scip, &pvar, &negated) );
         pval = !negated;

         if( !SCIPvarIsActive(pvar) || !SCIPvarIsBinary(pvar) )
         {
            skipcons = TRUE;
            break;
         }

         /* check if variable is globally fixed */
         if( SCIPvarGetLbGlobal(pvar) > 0.5 )
         {
            if( pval )
            {
               skipcons = TRUE;
               break;
            }
            continue;
         }
         if( SCIPvarGetUbGlobal(pvar) < 0.5 )
         {
            if( !pval )
            {
               skipcons = TRUE;
               break;
            }
            continue;
         }

         pidx = SCIPvarGetProbindex(pvar);
         if( pidx < 0 || pidx >= nprobvars || varseen[pidx] == stamp )
         {
            skipcons = TRUE;
            break;
         }

         varseen[pidx] = stamp;
         litvars[nlits] = pvar;
         litvals[nlits] = pval;

         vclqs = SCIPvarGetNCliques(pvar, pval);
         if( vclqs < bestnclq )
         {
            bestnclq = vclqs;
            bestidx = nlits;
         }
         ++nlits;
      }

      if( skipcons || nlits < 2 || bestidx < 0 || bestnclq <= 0 )
         continue;

      /* gather candidate literals sharing at least one clique with the sparsest literal */
      varcliques = SCIPvarGetCliques(litvars[bestidx], litvals[bestidx]);
      ncands = 0;

      for( i = 0; i < bestnclq; ++i )
      {
         SCIP_CLIQUE* clq;
         SCIP_VAR** clqvars;
         SCIP_Bool* clqvals;
         int clqnvars;
         int j;

         clq = varcliques[i];
         clqnvars = SCIPcliqueGetNVars(clq);
         clqvars = SCIPcliqueGetVars(clq);
         clqvals = SCIPcliqueGetValues(clq);

         work += clqnvars;
         if( work >= presoldata->maxwork )
            break;

         for( j = 0; j < clqnvars; ++j )
         {
            SCIP_VAR* w;
            SCIP_Bool wval;
            int widx;
            int lidx;

            w = clqvars[j];
            wval = clqvals[j];

            if( !SCIPvarIsActive(w) || !SCIPvarIsBinary(w) )
               continue;
            if( SCIPvarGetLbGlobal(w) > 0.5 || SCIPvarGetUbGlobal(w) < 0.5 )
               continue;

            widx = SCIPvarGetProbindex(w);
            if( widx < 0 || widx >= nprobvars || varseen[widx] == stamp )
               continue;

            lidx = 2 * widx + (wval ? 1 : 0);
            if( litseen[lidx] == stamp )
               continue;

            litseen[lidx] = stamp;

            assert(ncands < candsize);
            candvars[ncands] = w;
            candvals[ncands] = wval;
            ++ncands;
         }
      }

      if( ncands == 0 || work >= presoldata->maxwork )
         continue;

      /* intersect candidates with the clique neighbourhood of every other literal in cons */
      for( i = 0; i < nlits && ncands > 0; ++i )
      {
         int k;
         int keep;

         if( i == bestidx )
            continue;

         keep = 0;
         for( k = 0; k < ncands; ++k )
         {
            int nclq1 = SCIPvarGetNCliques(litvars[i], litvals[i]);
            int nclq2 = SCIPvarGetNCliques(candvars[k], candvals[k]);

            work += 1 + MIN(nclq1, nclq2);
            if( work >= presoldata->maxwork )
               break;
            if( SCIPvarsHaveCommonClique(litvars[i], litvals[i], candvars[k], candvals[k], TRUE) )
            {
               candvars[keep] = candvars[k];
               candvals[keep] = candvals[k];
               ++keep;
            }
         }
         ncands = keep;

         if( work >= presoldata->maxwork )
            break;
      }

      if( ncands == 0 || work >= presoldata->maxwork )
         continue;

      if( type == SCIP_SETPPCTYPE_PARTITIONING )
      {
         /* every surviving candidate literal conflicts with all literals of an equation sum = 1,
          * so that literal must be FALSE globally
          */
         int k;

         for( k = 0; k < ncands; ++k )
         {
            SCIP_Bool infeasible;
            SCIP_Bool fixed;

            if( SCIPvarGetLbGlobal(candvars[k]) > 0.5 || SCIPvarGetUbGlobal(candvars[k]) < 0.5 )
               continue;

            SCIP_CALL( SCIPfixVar(scip, candvars[k], candvals[k] ? 0.0 : 1.0, &infeasible, &fixed) );
            if( infeasible )
            {
               *result = SCIP_CUTOFF;
               goto TERMINATE;
            }
            if( fixed )
            {
               (*nfixedvars)++;
               *result = SCIP_SUCCESS;
            }
         }
      }
      else
      {
         /* SCIP_SETPPCTYPE_PACKING: greedily select a maximal mutually-clique extension subset */
         int next;
         int k;
         int maxadd;

         assert(type == SCIP_SETPPCTYPE_PACKING);

         maxadd = MIN(presoldata->maxliftpercons, presoldata->maxtotalnewnnz - totallifted);
         next = 0;

         for( k = 0; k < ncands && next < maxadd; ++k )
         {
            SCIP_VAR* w;
            SCIP_Bool wval;
            SCIP_Bool ok;
            int e;

            w = candvars[k];
            wval = candvals[k];

            if( SCIPvarGetLbGlobal(w) > 0.5 || SCIPvarGetUbGlobal(w) < 0.5 )
               continue;

            ok = TRUE;
            for( e = 0; e < next; ++e )
            {
               int nclq1 = SCIPvarGetNCliques(extvars[e], extvals[e]);
               int nclq2 = SCIPvarGetNCliques(w, wval);

               work += 1 + MIN(nclq1, nclq2);
               if( work >= presoldata->maxwork )
               {
                  ok = FALSE;
                  break;
               }
               if( extvars[e] == w || !SCIPvarsHaveCommonClique(extvars[e], extvals[e], w, wval, TRUE) )
               {
                  ok = FALSE;
                  break;
               }
            }

            if( ok )
            {
               extvars[next] = w;
               extvals[next] = wval;
               ++next;
            }
         }

         if( next > 0 )
         {
            int e;
            SCIP_VAR** clqaddvars;
            SCIP_Bool* clqaddvals;
            SCIP_Bool infeasible;
            int nbdchgs;

            for( e = 0; e < next; ++e )
            {
               SCIP_VAR* addvar;

               if( extvals[e] )
                  addvar = extvars[e];
               else
               {
                  SCIP_CALL( SCIPgetNegatedVar(scip, extvars[e], &addvar) );
               }

               SCIP_CALL( SCIPaddCoefSetppc(scip, cons, addvar) );
               (*nchgcoefs)++;
               ++totallifted;
               *result = SCIP_SUCCESS;
            }

            /* register the extended clique in the global clique table */
            SCIP_CALL( SCIPallocBufferArray(scip, &clqaddvars, nlits + next) );
            SCIP_CALL( SCIPallocBufferArray(scip, &clqaddvals, nlits + next) );
            BMScopyMemoryArray(clqaddvars, litvars, nlits);
            BMScopyMemoryArray(clqaddvals, litvals, nlits);
            BMScopyMemoryArray(clqaddvars + nlits, extvars, next);
            BMScopyMemoryArray(clqaddvals + nlits, extvals, next);

            infeasible = FALSE;
            nbdchgs = 0;
            SCIP_CALL( SCIPaddClique(scip, clqaddvars, clqaddvals, nlits + next, FALSE, &infeasible, &nbdchgs) );

            SCIPfreeBufferArray(scip, &clqaddvals);
            SCIPfreeBufferArray(scip, &clqaddvars);

            if( infeasible )
            {
               *result = SCIP_CUTOFF;
               goto TERMINATE;
            }
            *nchgbds += nbdchgs;
         }
      }
   }

   presoldata->cumulativelifted = totallifted;

   if( work < presoldata->maxwork && totallifted < presoldata->maxtotalnewnnz && !SCIPisStopped(scip) )
      presoldata->lastncliques = SCIPgetNCliques(scip);

 TERMINATE:
   presoldata->cumulativelifted = totallifted;
   SCIPfreeBufferArray(scip, &litseen);
   SCIPfreeBufferArray(scip, &varseen);
   SCIPfreeBufferArray(scip, &extvals);
   SCIPfreeBufferArray(scip, &extvars);
   SCIPfreeBufferArray(scip, &candvals);
   SCIPfreeBufferArray(scip, &candvars);
   SCIPfreeBufferArray(scip, &litvals);
   SCIPfreeBufferArray(scip, &litvars);

   return SCIP_OKAY;
}


/*
 * presolver specific interface methods
 */

/** creates the cliquelift presolver and includes it in SCIP */
SCIP_RETCODE SCIPincludePresolCliquelift(
   SCIP*                 scip                /**< SCIP data structure */
   )
{
   SCIP_PRESOLDATA* presoldata;
   SCIP_PRESOL* presol;

   SCIP_CALL( SCIPallocBlockMemory(scip, &presoldata) );
   presoldata->lastncliques = -1;

   SCIP_CALL( SCIPincludePresolBasic(scip, &presol, PRESOL_NAME, PRESOL_DESC, PRESOL_PRIORITY, PRESOL_MAXROUNDS,
         PRESOL_TIMING, presolExecCliquelift, presoldata) );

   SCIP_CALL( SCIPsetPresolCopy(scip, presol, presolCopyCliquelift) );
   SCIP_CALL( SCIPsetPresolFree(scip, presol, presolFreeCliquelift) );
   SCIP_CALL( SCIPsetPresolInit(scip, presol, presolInitCliquelift) );
   SCIP_CALL( SCIPsetPresolInitpre(scip, presol, presolInitpreCliquelift) );

   SCIP_CALL( SCIPaddIntParam(scip,
         "presolving/" PRESOL_NAME "/maxwork",
         "maximal clique-check work units per presolving call",
         &presoldata->maxwork, TRUE, DEFAULT_MAXWORK, 0, INT_MAX, NULL, NULL) );

   SCIP_CALL( SCIPaddIntParam(scip,
         "presolving/" PRESOL_NAME "/maxliftpercons",
         "maximal number of variables lifted into a single set-packing constraint",
         &presoldata->maxliftpercons, TRUE, DEFAULT_MAXLIFTPERCONS, 0, INT_MAX, NULL, NULL) );

   SCIP_CALL( SCIPaddIntParam(scip,
         "presolving/" PRESOL_NAME "/maxtotalnewnnz",
         "maximal total number of lifted nonzeros per presolving call",
         &presoldata->maxtotalnewnnz, TRUE, DEFAULT_MAXTOTALNEWNNZ, 0, INT_MAX, NULL, NULL) );

   SCIP_CALL( SCIPaddIntParam(scip,
         "presolving/" PRESOL_NAME "/maxconssize",
         "skip setppc constraints with more variables than this limit",
         &presoldata->maxconssize, TRUE, DEFAULT_MAXCONSSIZE, 2, INT_MAX, NULL, NULL) );

   return SCIP_OKAY;
}
