(* ========================================================================= *)
(* Lemmas for Abel-Jacobi fibre sums on X_0(N).                              *)
(*                                                                           *)
(* On top of FLT/modcurve_periodalong.ml and the modular curve files of its  *)
(* needs.                                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 11 theorems of this file are kept.   *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/integer.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "100/green.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;
needs "FLT/modcurve_periodalong.ml";;
needs "FLT/modcurve_periodparabolic.ml";;
needs "FLT/mf_levelone_action.ml";;
needs "FLT/complexaux.ml";;
needs "FLT/complexresidues.ml";;

let modcurve_abelfibre_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The period lattice of Gamma0(N) and general lemmas                        *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_EQ = prove
 (`!N x y:(complex->complex)->complex.
        x IN gamma0_period_lattice N /\
        (!f. cusp_form 2 (congruence_subgroup_0 N) f ==> y f = x f)
        ==> y IN gamma0_period_lattice N`,
  REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN MESON_TAC[]);;

let GAMMA0_PERIOD_LATTICE_RESTRICT = prove
 (`!N x:(complex->complex)->complex.
        x IN gamma0_period_lattice N
        ==>
        (\f. if cusp_form 2 (congruence_subgroup_0 N) f then x f else Cx(&0))
            IN
            group_carrier(gamma0_period_lattice_group N)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_EQ THEN
  EXISTS_TAC `x:(complex->complex)->complex` THEN ASM_SIMP_TAC[]);;

let GAMMA0_PERIOD_LATTICE_CARRIER = prove
 (`!N x:(complex->complex)->complex.
        x IN group_carrier(gamma0_period_lattice_group N)
        ==> x IN gamma0_period_lattice N`,
  SIMP_TAC[GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM]);;

let GAMMA0_PERIOD_LATTICE_ADD = prove
 (`!N x y:(complex->complex)->complex.
        x IN gamma0_period_lattice N /\ y IN gamma0_period_lattice N
        ==> (\f. x f + y f) IN gamma0_period_lattice N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_EQ THEN
  EXISTS_TAC
   `group_mul (gamma0_period_lattice_group N)
     (\f. if cusp_form 2 (congruence_subgroup_0 N) f
          then (x:(complex->complex)->complex) f else Cx(&0))
     (\f. if cusp_form 2 (congruence_subgroup_0 N) f
          then (y:(complex->complex)->complex) f else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_CARRIER THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_RESTRICT];
    SIMP_TAC[GAMMA0_PERIOD_LATTICE_GROUP]]);;

let GAMMA0_PERIOD_LATTICE_0 = prove
 (`!N. (\f:complex->complex. Cx(&0)) IN gamma0_period_lattice N`,
  GEN_TAC THEN MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_CARRIER THEN
  MP_TAC(ISPEC `gamma0_period_lattice_group N` GROUP_ID) THEN
  SIMP_TAC[GAMMA0_PERIOD_LATTICE_GROUP]);;

let GAMMA0_PERIOD_LATTICE_INT_MUL = prove
 (`!N n x:(complex->complex)->complex.
        x IN gamma0_period_lattice N
        ==> (\f. Cx(real_of_int n) * x f) IN gamma0_period_lattice N`,
  REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
   (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`s:mat2->bool`; `\A:mat2. n * (c:mat2->int) A`] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; int_mul_th; CX_MUL; COMPLEX_MUL_ASSOC]);;

let GAMMA0_PERIOD_LATTICE_EPERIOD = prove
 (`!N A. A IN congruence_subgroup_0 N
  ==> (\f. eperiod f A) IN gamma0_period_lattice N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`{A:mat2}`; `\B:mat2. &1:int`] THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; VSUM_SING; int_of_num_th;
                  COMPLEX_MUL_LID]);;

let GAMMA0_PERIOD_LATTICE_VSUM = prove
 (`!N (x:K->(complex->complex)->complex) s.
        FINITE s /\ (!i. i IN s ==> x i IN gamma0_period_lattice N)
        ==> (\f. vsum s (\i. x i f)) IN gamma0_period_lattice N`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; GAMMA0_PERIOD_LATTICE_0;
           FORALL_IN_INSERT] THEN
  X_GEN_TAC `a:K` THEN X_GEN_TAC `s:K->bool` THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `(x:K->(complex->complex)->complex) a`;
                 `\f. vsum s (\i. (x:K->(complex->complex)->complex) i f)`]
         GAMMA0_PERIOD_LATTICE_ADD) THEN
  ASM_SIMP_TAC[]);;

the_interface := modcurve_abelfibre_saved_interface;;
