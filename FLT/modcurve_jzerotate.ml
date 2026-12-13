(* ========================================================================= *)
(* The Tate modules of J_0(N), a determinant criterion for values at         *)
(* places, and the finite generation, constants and canonical degree of      *)
(* the function field of X_0(N) over an algebraically closed field.          *)
(*                                                                           *)
(* The file needs FLT/modcurve_ffbar.ml. As there: the function field of     *)
(* X_0(N) is modular_function_field_bar l h n for an algebraically closed    *)
(* field l with a ring homomorphism h from Q; J_0(N) is jzero l h n; the     *)
(* Tate module is tate_module with tate_module_smul; a finite module is      *)
(* finitely_generated_module; the value at a place is curve_eval; the        *)
(* Riemann-Roch space is curve_lspace. No new definitions.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
needs "100/perfect.ml";;
needs "FLT/curvepic0finite.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/curvecurve.ml";;
needs "FLT/curveresdata.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/curvepoles.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/curvetaylor.ml";;
needs "FLT/curvetaterank.ml";;
needs "FLT/curvetatepair.ml";;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := true;;

let modcurve_jzerotate_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tate modules of J_0(n).                                                   *)
(* ------------------------------------------------------------------------- *)

(* RATIONAL_TATE_MODULE_SMUL_PADIC_INTEGER: on the Tate module, the          *)
(* rational Tate module action of the image of a p-adic integer a is         *)
(* tate_module_smul by a. Copy of the local let                              *)
(* QH496_TATE_SMUL_RATIONAL of FLT/jonetorsion.ml.                           *)
let RATIONAL_TATE_MODULE_SMUL_PADIC_INTEGER = prove
 (`!(g:A group) p a x.
     prime p /\ abelian_group g /\ a IN ring_carrier(padic_integer_ring p) /\
     x IN group_carrier(tate_module g p)
     ==> SND(rational_tate_module g p) (padic_integer_inclusion p a) x =
         tate_module_smul g p a x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[field_of_fractions] o
    MATCH_MP PADIC_NUMBER_FIELD) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `x:num->A`]
    TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `padic_integer_inclusion p a IN ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `padic_integer_inclusion p a`;
                 `x:num->A`; `0`; `a:num->int->bool`; `0`]
    RATIONAL_TATE_MODULE_SMUL_EQ) THEN
  ASM_SIMP_TAC[EXP; RING_OF_NUM_1; RING_MUL_RID; GROUP_POW_1; GROUP_ID] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[tate_module_smul; ADD_CLAUSES]);;

(* TATE_MODULE_GROUP_SUM_COMPONENT: a finite group_sum in tate_module g p    *)
(* is computed componentwise in g. Copy of the local let                     *)
(* QH496_TATE_SUM_COMPONENT of FLT/jonetorsion.ml.                           *)
let TATE_MODULE_GROUP_SUM_COMPONENT = prove
 (`!(g:A group) p k (f:K->num->A) n.
     abelian_group g /\ FINITE k /\
     (!i. i IN k ==> f i IN group_carrier(tate_module g p))
     ==> group_sum (tate_module g p) k f n = group_sum g k (\i. f i n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tate_module (g:A group) p`; `g:A group`;
                 `\y:num->A. y n`; `k:K->bool`; `f:K->num->A`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[tate_module; ABELIAN_SUBGROUP_GENERATED; ABELIAN_PRODUCT_GROUP;
               FINITE_RESTRICT] THEN
  REWRITE_TAC[GSYM tate_module] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; TATE_MODULE_MUL_ID; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[IN_TATE_MODULE]);;

(* FINITELY_GENERATED_TATE_MODULE_DIVISIBLE: if g is abelian and             *)
(* p-divisible and its p^n-torsion has p^(n d) elements for every n, the     *)
(* Tate module of g is finitely generated over the p-adic integers. Copy     *)
(* of the local let QH496_TATE_MODULE_FG of FLT/jonetorsion.ml.              *)
let FINITELY_GENERATED_TATE_MODULE_DIVISIBLE = prove
 (`!(g:A group) p d.
     abelian_group g /\ prime p /\
     (!x. x IN group_carrier g
          ==> ?z. z IN group_carrier g /\ group_pow g z p = x) /\
     (!n. {z | z IN group_carrier g /\ group_pow g z (p EXP n) = group_id g}
          HAS_SIZE p EXP (n * d))
     ==> finitely_generated_module (padic_integer_ring p)
           (tate_module g p,tate_module_smul g p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `d:num`] TATE_MODULE_BASIS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[EXP_1; MULT_CLAUSES];
    DISCH_THEN(X_CHOOSE_THEN `X:(num->A)->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `FINITE (X:(num->A)->bool) /\ CARD X = d` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `X:(num->A)->bool` THEN ASM_REWRITE_TAC[module_span] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTERS; IN_ELIM_THM] THEN
    X_GEN_TAC `u:num->A` THEN
    DISCH_THEN(MP_TAC o SPEC `group_carrier(tate_module (g:A group) p)`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[submodule; CARRIER_SUBGROUP_OF; IN_INTER] THEN
    ASM_SMT_TAC[TATE_MODULE_SMUL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTERS; IN_ELIM_THM] THEN
  X_GEN_TAC `u:num->A` THEN DISCH_TAC THEN
  X_GEN_TAC `t:(num->A)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`; `u:num->A`]
    TATE_MODULE_PADIC_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
DISCH_THEN(X_CHOOSE_THEN `al:(num->A)->num->int->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_sum (FST(rational_tate_module g p)) X
    (\x. SND(rational_tate_module g p) (padic_integer_inclusion p (al x)) x) =
    group_sum (tate_module (g:A group) p) X
      (\x. tate_module_smul g p (al x) x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`;
      `\x:num->A. SND(rational_tate_module g p)
                    (padic_integer_inclusion p (al x)) x`; `n:num`]
      RATIONAL_TATE_MODULE_GROUP_SUM_COMPONENT) THEN
    MP_TAC(ISPECL [`g:A group`; `p:num`; `X:(num->A)->bool`;
      `\x:num->A. tate_module_smul g p (al x) x`; `n:num`]
      TATE_MODULE_GROUP_SUM_COMPONENT) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TATE_MODULE_SMUL; SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN group_carrier(tate_module (g:A group) p)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RATIONAL_TATE_MODULE_SMUL_PADIC_INTEGER] THEN
      ASM_SMT_TAC[TATE_MODULE_SMUL; TATE_MODULE_IN_RATIONAL_TATE_MODULE];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_SMUL_PADIC_INTEGER THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[] THEN X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [submodule]) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[]; ASM SET_TAC[]]);;

(* For N <> 0 and p prime the p-adic Tate module of J_0(N) is a finite       *)
(* module over the p-adic integers, over any algebraically closed l with h.  *)
(* Proof:                                                                    *)
(* FINITELY_GENERATED_TATE_MODULE_DIVISIBLE with d = 2 g                     *)
(* (JZERO_TORSION_CARD_GENUS, JZERO_ZPOW_SURJECTIVE).                        *)
let MODULE_FINITE_PADIC_INT_TATE_MODULE_JZERO = prove
 (`!(l:B ring) (h:real->B) n p.
     algebraically_closed_field l /\ ring_homomorphism(rational_field,l) h /\
     ~(n = 0) /\ prime p
     ==> finitely_generated_module (padic_integer_ring p)
           (tate_module (jzero l h n) p,tate_module_smul (jzero l h n) p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITELY_GENERATED_TATE_MODULE_DIVISIBLE THEN
  EXISTS_TAC `2 * curve_genus (l,modular_function_field_bar l h n)
                              (laurent_const (l:B ring))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    ASM_SMT_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION; field_extension;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `&p:int`]
      JZERO_ZPOW_SURJECTIVE) THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ; GROUP_NPOW];
    X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `p:num`; `m:num`]
      JZERO_TORSION_CARD_GENUS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[MULT_AC]]);;

(* ------------------------------------------------------------------------- *)
(* Finite generation, constants and the canonical degree.                    *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_jzerotate_saved_interface;;
