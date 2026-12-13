(* ========================================================================= *)
(* Langlands-Tunnell at 3, cyclic base change for GL2 by the cuspidal simple *)
(* trace formula: the weighted L2 space of a slab fundamental domain, the    *)
(* continuous members, coset systems of product levels, and the adjoint and  *)
(* the eigenvalues of the Hecke operators.                                   *)
(*                                                                           *)
(* Statements:                                                               *)
(*                                                                           *)
(* GPS_DEFINITE          a continuous member that vanishes almost everywhere *)
(*                       on a slab domain is zero (from                      *)
(*                       EQ_ZERO_OF_TO_CARRIER_EQ_ZERO of the tree).         *)
(* GPS_WEIGHTED_INTEGRAL, GPS_WEIGHTED_LP, GPS_WEIGHTED_FINITE               *)
(*                       the weighted measure |det x|^(-md) dx of a slab     *)
(*                       domain: its integrals are Haar integrals with the   *)
(*                       weight, its L2 is the L2 of the Haar measure on the *)
(*                       domain (the weight lies between positive bounds),   *)
(*                       it is finite with the same null sets.               *)
(* GPS_CONT_MEMBERS_SUBSPACE, GPS_CONT_MEMBERS_IPS_SPACE                     *)
(*                       the continuous members form a subspace of that L2   *)
(*                       and an inner product space for the pairing          *)
(*                       INT cnj(u x) * v x (the second from                 *)
(*                       MEASURE_LP_2_IPS_SPACE_SUBSPACE of                  *)
(*                       FLT/cbd_hs_kernel.ml).                              *)
(* GPS_L2_DOMAIN, GPS_DOMAIN                                                 *)
(*                       square integrability of an invariant continuous     *)
(*                       function with a central character of a Hecke        *)
(*                       character, and hence the class spaces, do not       *)
(*                       depend on the slab domain (transfer between         *)
(*                       fundamental domains, and between slabs by a scalar  *)
(*                       matrix whose determinant has the right norm).       *)
(* GPS_COSET_SYSTEM, GPS_SHRINK                                              *)
(*                       one system of N(pr) + 1 embedded local matrices is  *)
(*                       a coset system of the Hecke generator at pr for     *)
(*                       every level with pr outside its bad set (a level    *)
(*                       is a product and its component at pr is the full    *)
(*                       integral group); class spaces grow when the level   *)
(*                       shrinks and the bad set grows.                      *)
(* GPS_HECKE_ADJOINT     the Hecke operator of a coset system keeps the      *)
(*                       invariant members and                               *)
(*                       <T u,v> = N(pr)^(-md) * inv(xc(det gen)) * <u,T v>: *)
(*                       RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_  *)
(*                       XI_FUNCTION of the tree for each representative,    *)
(*                       invariance of y |-> <u, R_y v> under the level on   *)
(*                       both sides, and inv(gen) = scalar * w gen w with    *)
(*                       the embedded local swap w, which lies in the level. *)
(* GPS_HECKE_REAL        for a nonzero class space: the bound of a P (the    *)
(*                       triangle inequality in L2 and the norm of a right   *)
(*                       translate), the norm of b P (central character)     *)
(*                       and cnj(a P) in terms of a P and b P                *)
(*                       (GPS_HECKE_ADJOINT on an eigenvector).              *)
(*                                                                           *)
(* GPS_PRINCIPAL, GPS_PRINCIPAL_LEVEL and the level rules                    *)
(* GPS_LEVEL_CONJUGATE, GPS_LEVEL_PRINCIPAL, GPS_PRINCIPAL_SAME are in       *)
(* FLT/cbd_gps_levels.ml.                                                    *)
(*                                                                           *)
(* The first section holds general lemmas (measures with a bounded density,  *)
(* restrictions, fundamental domains, L^p membership). The names GPSD_...    *)
(* are the auxiliary lemmas of this file.                                    *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)

let cbd_gps_domain_saved_tie = !type_invention_error;;
(* The 17 needs lines of FLT/cbd_defs.ml that come before its Fourier        *)
(* file, in its order, then FLT/adele_glhaar.ml (it must be loaded           *)
(* BEFORE Autoformalization/fourier_transform.ml: it uses eta as a           *)
(* variable), then the definitions and the other files.                      *)
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/adelicheckecoset.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/idelemaxcompact.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspliftconv.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/heckeseams.ml";;
(* MEASURE_LP_2_IPS_SPACE_SUBSPACE, for GPS_CONT_MEMBERS_IPS_SPACE.          *)
type_invention_error := false;;
needs "FLT/cbd_hs_kernel.ml";;
type_invention_error := true;;

let cbd_gps_domain_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles of k:A ring, of the finite adeles of its ring of      *)
(* integers and of the completions at a prime (parsing only; removed at the  *)
(* end of the file).                                                         *)
new_type_abbrev("gpsd_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("gpsd_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("gpsd_lf",`:(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* General lemmas (no constant of FLT/cbd_defs.ml).                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* L2 of a density measure whose density lies between two positive bounds is *)
(* L2 of the measure.                                                        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_DENSITY_BOUNDED = prove
 (`!(m:A measure_space) (w:A->real) (c1:real) (c2:real).
        measure_measurable m (lift o w) /\ &0 < c1 /\
        (!x. x IN measure_carrier m ==> c1 <= w x /\ w x <= c2)
        ==> measure_lp (density_measure m w) (&2) =
            (measure_lp m (&2):(A->real^N)->bool)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN measure_carrier m ==> &0 < w x` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `w:A->real`] DENSITY_MEASURE_POS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:A->real^N` THEN
  REWRITE_TAC[measure_lp; IN_ELIM_THM; RPOW_POW] THEN
  SUBGOAL_THEN
   `measure_measurable (density_measure m w) (f:A->real^N) <=>
    measure_measurable m f`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[measure_measurable]; ALL_TAC] THEN
  ASM_CASES_TAC `measure_measurable m (f:A->real^N)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_measurable m (lift o (\x:A. norm((f:A->real^N) x) pow 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `f:A->real^N`;
                   `\v:real^N. lift(norm v pow 2)`]
      MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
    REWRITE_TAC[CONTINUOUS_AT_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `w:A->real`;
                 `\x:A. norm((f:A->real^N) x) pow 2`]
    MEASURE_REAL_INTEGRAL_DENSITY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((f:A->real^N) x) pow 2`;
                   `\x:A. inv c1 * (norm((f:A->real^N) x) pow 2 * w x)`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. norm((f:A->real^N) x) pow 2 * w x`; `inv c1:real`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `inv c1 * (norm((f:A->real^N) x) pow 2 * c1)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_FIELD `&0 < c ==> inv c * (a * c) = a`;
                     REAL_LE_REFL];
        MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_POW_2]]];
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. norm((f:A->real^N) x) pow 2 * w x`;
                   `\x:A. c2 * norm((f:A->real^N) x) pow 2`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. norm((f:A->real^N) x) pow 2`; `w:A->real`]
        MEASURE_MEASURABLE_LIFT_O_MUL) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`m:A measure_space`;
                     `\x:A. norm((f:A->real^N) x) pow 2`; `c2:real`]
        MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE];
        GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_POW_2]]]]);;

(* ------------------------------------------------------------------------- *)
(* A nonnegative measurable function that is integrable on a measurable set  *)
(* is integrable on its measurable subsets; integrable on two measurable     *)
(* sets, it is integrable on every measurable set inside their union.        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRABLE_RESTRICT_SUBSET = prove
 (`!(m:A measure_space) (s:A->bool) (t:A->bool) (f:A->real).
        s IN measure_sets m /\ t IN measure_sets m /\ t SUBSET s /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_real_integrable (restrict_measure m s) f
        ==> measure_real_integrable (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `measure_real_integrable (restrict_measure m s) (f:A->real)` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. if x IN t then (f:A->real) x else &0`;
                 `\x:A. if x IN s then (f:A->real) x else &0`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (f:A->real) x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(x:A) IN t` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(x:A) IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[REAL_LE_REFL]];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]]);;

let MEASURE_REAL_INTEGRABLE_RESTRICT_UNION = prove
 (`!(m:A measure_space) (s:A->bool) (t:A->bool) (u:A->bool) (f:A->real).
        s IN measure_sets m /\ t IN measure_sets m /\ u IN measure_sets m /\
        u SUBSET s UNION t /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        measure_real_integrable (restrict_measure m s) f /\
        measure_real_integrable (restrict_measure m t) f
        ==> measure_real_integrable (restrict_measure m u) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `measure_real_integrable (restrict_measure m t) (f:A->real)` THEN
  UNDISCH_TAC `measure_real_integrable (restrict_measure m s) (f:A->real)` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\x:A. if x IN u then (f:A->real) x else &0`;
                 `\x:A. (if x IN s then (f:A->real) x else &0) +
                        (if x IN t then f x else &0)`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. if x IN s then (f:A->real) x else &0`;
                   `\x:A. if x IN t then (f:A->real) x else &0`]
      MEASURE_REAL_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (f:A->real) x` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(x:A) IN u` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(x:A) IN s \/ x IN t` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(x:A) IN s` THEN ASM_CASES_TAC `(x:A) IN t` THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Fundamental domains and invariant subsets. If s is a fundamental domain   *)
(* for the measure restricted to sb and en is a measurable invariant subset  *)
(* of sb, then s INTER en is a fundamental domain for the measure restricted *)
(* to en.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_RESTRICT_INVARIANT_SUBSET = prove
 (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (sb:A->bool) (s:A->bool)
    (en:A->bool).
        fundamental_domain h act (restrict_measure m sb) s /\
        sb IN measure_sets m /\ en IN measure_sets m /\ en SUBSET sb /\
        (!z x. z IN h /\ x IN en ==> act z x IN en)
        ==> fundamental_domain h act (restrict_measure m en) (s INTER en)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(sb:A->bool) IN measure_sets m` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(en:A->bool) IN measure_sets m` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[fundamental_domain; measure_ae; MEASURE_NULL_RESTRICT;
               RESTRICT_MEASURE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC)
                    (LABEL_TAC "ovl"))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[];
    SET_TAC[];
    EXISTS_TAC `n INTER en:A->bool` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_SUBSET THEN EXISTS_TAC `n:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      SET_TAC[];
      X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?z:B. z IN h /\ (act:B->A->A) z x IN s` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
        MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
    REMOVE_THEN "ovl" (MP_TAC o SPECL [`z:B`; `w:B`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
      EXISTS_TAC `IMAGE ((act:B->A->A) z) s INTER IMAGE (act w) s` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN
      X_GEN_TAC `y:A` THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Two fundamental domains of a countable subgroup gam for a left invariant  *)
(* measure restricted to a measurable gam-invariant set en give the same     *)
(* integral of a gam-invariant function (the general lemma                   *)
(* FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_INVARIANT_EQ of the tree at the          *)
(* restricted measure; the steps are those of the tree's proof of            *)
(* FUNDAMENTAL_DOMAIN_TRANSLATE_REAL_INTEGRAL).                              *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_RESTRICT_REAL_INTEGRAL_EQ = prove
 (`!(G:A group) (m:A measure_space) (gam:A->bool) (en:A->bool)
    (s:A->bool) (t:A->bool) (f:A->real).
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        en IN measure_sets m /\
        (!z x. z IN gam /\ x IN en ==> group_mul G z x IN en) /\
        fundamental_domain gam (group_mul G) (restrict_measure m en) s /\
        fundamental_domain gam (group_mul G) (restrict_measure m en) t /\
        measure_measurable m (lift o f) /\
        (!z x. z IN gam /\ x IN group_carrier G ==> f(group_mul G z x) = f x)
        ==> (measure_real_integrable (restrict_measure m s) f <=>
             measure_real_integrable (restrict_measure m t) f) /\
            measure_real_integral (restrict_measure m s) f =
            measure_real_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier G
        ==> pushforward_measure (group_mul G a) (group_carrier G) m =
            (m:A measure_space)`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gam SUBSET group_carrier(G:A group) /\
    (!z. z IN gam ==> group_inv G z IN gam)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN gam ==> (z:A) IN group_carrier G) /\
    (!x. x IN en ==> (x:A) IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `en:A->bool`]
      MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (subgroup_generated G gam) (en:A->bool) (group_mul G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_action] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN gam
        ==> pushforward_measure (group_mul G z) en (restrict_measure m en) =
            restrict_measure m (en:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                   `group_mul G (z:A)`; `en:A->bool`]
      PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `x = group_mul G (group_inv G z) (group_mul G z (x:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                   GROUP_INV];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s IN measure_sets m /\ (s:A->bool) SUBSET en /\
    t IN measure_sets m /\ (t:A->bool) SUBSET en`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m en) (s:A->bool)`) THEN
    MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m en) (t:A->bool)`) THEN
    REWRITE_TAC[fundamental_domain] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (gam:A->bool)`; `group_mul(G:A group)`;
                 `restrict_measure m (en:A->bool)`; `s:A->bool`; `t:A->bool`;
                 `f:A->real`]
    FUNDAMENTAL_DOMAIN_REAL_INTEGRAL_INVARIANT_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICT_MEASURE;
               MEASURE_MEASURABLE_RESTRICT_MEASURE;
               RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET] THEN
  (ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] ORELSE
   ALL_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Transfer of integrability between fundamental domains of two invariant    *)
(* sets: a nonnegative invariant function that is integrable on a            *)
(* fundamental domain s of sb is integrable on t INTER sb for every          *)
(* fundamental domain t of every invariant set tb.                           *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_REAL_INTEGRABLE_TRANSFER = prove
 (`!(G:A group) (m:A measure_space) (gam:A->bool) (sb:A->bool) (s:A->bool)
    (tb:A->bool) (t:A->bool) (f:A->real).
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        sb IN measure_sets m /\ tb IN measure_sets m /\
        (!z x. z IN gam /\ x IN sb ==> group_mul G z x IN sb) /\
        (!z x. z IN gam /\ x IN tb ==> group_mul G z x IN tb) /\
        fundamental_domain gam (group_mul G) (restrict_measure m sb) s /\
        fundamental_domain gam (group_mul G) (restrict_measure m tb) t /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> f(group_mul G z x) = f x) /\
        measure_real_integrable (restrict_measure m s) f
        ==> measure_real_integrable (restrict_measure m (t INTER sb)) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `s IN measure_sets m /\ (s:A->bool) SUBSET sb /\
    t IN measure_sets m /\ (t:A->bool) SUBSET tb`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m sb) (s:A->bool)`) THEN
    MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m tb) (t:A->bool)`) THEN
    REWRITE_TAC[fundamental_domain] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `en = sb INTER (tb:A->bool)` THEN
  SUBGOAL_THEN
   `(en:A->bool) IN measure_sets m /\ en SUBSET sb /\ en SUBSET tb /\
    (!z x. z IN gam /\ x IN en ==> group_mul G z x IN en)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "en" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[];
      SET_TAC[];
      SET_TAC[];
      REWRITE_TAC[IN_INTER] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gam:A->bool`; `group_mul (G:A group)`; `m:A measure_space`;
                 `sb:A->bool`; `s:A->bool`; `en:A->bool`]
    FUNDAMENTAL_DOMAIN_RESTRICT_INVARIANT_SUBSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`gam:A->bool`; `group_mul (G:A group)`; `m:A measure_space`;
                 `tb:A->bool`; `t:A->bool`; `en:A->bool`]
    FUNDAMENTAL_DOMAIN_RESTRICT_INVARIANT_SUBSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `gam:A->bool`;
                 `en:A->bool`; `s INTER en:A->bool`; `t INTER en:A->bool`;
                 `f:A->real`]
    FUNDAMENTAL_DOMAIN_RESTRICT_REAL_INTEGRAL_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `t INTER en = t INTER (sb:A->bool)` SUBST1_TAC THENL
   [UNDISCH_TAC `(t:A->bool) SUBSET tb` THEN EXPAND_TAC "en" THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_RESTRICT_SUBSET THEN
  EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[]; SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for a central translate: if f is nonnegative, gam-invariant and  *)
(* f(c x) = d f(x) for a central element c (d > 0), and f is integrable on a *)
(* fundamental domain s of sb, then f is integrable on the part of every     *)
(* fundamental domain t of tb that lies in the translate                     *)
(* {x | c x IN sb} of sb.                                                    *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_TRANSLATE_REAL_INTEGRABLE_TRANSFER = prove
 (`!(G:A group) (m:A measure_space) (gam:A->bool) (sb:A->bool) (s:A->bool)
    (tb:A->bool) (t:A->bool) (c:A) (f:A->real) (d:real).
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        sb IN measure_sets m /\ tb IN measure_sets m /\
        (!z x. z IN gam /\ x IN sb ==> group_mul G z x IN sb) /\
        (!z x. z IN gam /\ x IN tb ==> group_mul G z x IN tb) /\
        fundamental_domain gam (group_mul G) (restrict_measure m sb) s /\
        fundamental_domain gam (group_mul G) (restrict_measure m tb) t /\
        c IN group_carrier G /\
        (!x. x IN group_carrier G ==> group_mul G c x = group_mul G x c) /\
        measure_measurable m (lift o f) /\
        (!x. x IN measure_carrier m ==> &0 <= f x) /\
        (!z x. z IN gam /\ x IN group_carrier G
               ==> f(group_mul G z x) = f x) /\
        &0 < d /\
        (!x. x IN group_carrier G ==> f(group_mul G c x) = d * f x) /\
        measure_real_integrable (restrict_measure m s) f
        ==> {x | x IN group_carrier G /\ group_mul G c x IN sb} IN
            measure_sets m /\
            measure_real_integrable
             (restrict_measure m
               (t INTER {x | x IN group_carrier G /\ group_mul G c x IN sb}))
             f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN gam ==> (z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `s IN measure_sets m /\ (s:A->bool) SUBSET sb`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m sb) (s:A->bool)`) THEN
    REWRITE_TAC[fundamental_domain] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tz = {x:A | x IN group_carrier G /\ group_mul G c x IN sb}` THEN
  ABBREV_TAC
   `dz = {x:A | x IN group_carrier G /\ group_mul G c x IN s}` THEN
  SUBGOAL_THEN
   `!z x. z IN gam /\ x IN tz
          ==> group_mul G z x IN (tz:A->bool) /\
              group_mul G c (group_mul G z x) =
              group_mul G z (group_mul G c x)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:A`; `x:A`] THEN EXPAND_TAC "tz" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G c (group_mul G z x) =
      group_mul G z (group_mul G c (x:A))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `group_mul G (group_mul G c z) (x:A)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `group_mul G c z = group_mul G z (c:A)` SUBST1_TAC THENL
         [UNDISCH_TAC
           `!x. x IN group_carrier G
                ==> group_mul G c x = group_mul G x (c:A)` THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gam:A->bool`; `group_mul(G:A group)`; `m:A measure_space`;
                 `group_mul G (c:A)`; `sb:A->bool`; `s:A->bool`;
                 `tz:A->bool`]
    FUNDAMENTAL_DOMAIN_RESTRICT_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[GROUP_MUL];
      ASM_SMT_TAC[left_invariant_measure];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x:A | x IN tz /\ group_mul G c x IN s} = dz` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tz"; "dz"] THEN
    UNDISCH_TAC `(s:A->bool) SUBSET sb` THEN SET_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(dz:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m tz) (dz:A->bool)`) THEN
    REWRITE_TAC[fundamental_domain] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A`; `s:A->bool`;
                 `dz:A->bool`; `f:A->real`]
    LEFT_INVARIANT_RESTRICT_REAL_INTEGRAL_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "dz" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `measure_real_integrable (restrict_measure m dz) (f:A->real)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`restrict_measure m (dz:A->bool)`; `f:A->real`;
                   `\x:A. inv d * (f:A->real)(group_mul G c x)`]
      MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN EXPAND_TAC "dz" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(f:A->real)(group_mul G c x) = d * f x` SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
      DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`restrict_measure m (dz:A->bool)`;
                   `\x:A. (f:A->real)(group_mul G c x)`; `inv d:real`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `gam:A->bool`;
                 `tz:A->bool`; `dz:A->bool`; `tb:A->bool`; `t:A->bool`;
                 `f:A->real`]
    FUNDAMENTAL_DOMAIN_REAL_INTEGRABLE_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Membership of L^p depends only on the values on the carrier.              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_EQ_ON = prove
 (`!(m:A measure_space) p (f:A->real^N) f'.
        f IN measure_lp m p /\
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> f' IN measure_lp m p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC `f:A->real^N` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`m:A measure_space`; `\x:A. norm((f:A->real^N) x) rpow p`;
      `\x:A. norm((f':A->real^N) x) rpow p`]
     MEASURE_REAL_INTEGRAL_EQ_ON) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Definiteness: a continuous member that vanishes almost everywhere on a    *)
(* slab domain is the zero function.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* "Almost everywhere" for the weighted measure and for the Haar measure     *)
(* restricted to the slab domain is the same notion.                         *)
(* ------------------------------------------------------------------------- *)

let GPSD_AE_WEIGHTED = prove
 (`!(k:A ring) alpha beta s0 md (P:gpsd_ad^2^2->bool).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> (measure_ae (weighted_measure k s0 md) P <=>
             measure_ae
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[weighted_measure] THEN
  MATCH_MP_TAC MEASURE_AE_DENSITY_POS THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GPS_DEFINITE, from EQ_ZERO_OF_TO_CARRIER_EQ_ZERO of the tree (the nonzero *)
(* set of a continuous member is open and invariant under GL2(k) and the     *)
(* centre; Haar measure is positive on nonempty open sets).                  *)
(* ------------------------------------------------------------------------- *)

let GPS_DEFINITE = prove
 (`!(k:A ring) alpha beta s0 xc v.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\
        v IN cbd_cont_members k s0 xc /\
        measure_ae
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                                           (adele_topology k)) m)
           s0)
         (\x. v x = Cx(&0))
        ==> v = (\x. Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cont_members; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `&0`; `xc:gpsd_ad->complex`;
                 `v:gpsd_ad^2^2->complex`]
    EQ_ZERO_OF_TO_CARRIER_EQ_ZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[hecke_character];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `spectrum_to_carrier (k:A ring) s0 (&0) xc v = v`
      SUBST1_TAC THENL
       [REWRITE_TAC[spectrum_to_carrier] THEN
        UNDISCH_TAC `v IN cont_member_submodule (k:A ring) s0 xc` THEN
        SIMP_TAC[cont_member_submodule; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                     `s0:gpsd_ad^2^2->bool`; `&0`;
                     `\x:gpsd_ad^2^2. (v:gpsd_ad^2^2->complex) x = Cx(&0)`]
        GPSD_AE_WEIGHTED) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:gpsd_ad^2^2` THEN
    ASM_CASES_TAC
     `(x:gpsd_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The weighted measure of a slab domain: integrals, L2, finiteness.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The chosen Haar measure of GL2 of the adeles is a Haar measure, and a     *)
(* slab domain has finite Haar measure (ADELE_GL2_HAAR_FUNDAMENTAL_DOMAIN_   *)
(* DET_BAND_FINITE of the tree, FLT/siegelvolume.ml).                        *)
(* ------------------------------------------------------------------------- *)

let GPSD_HAAR = prove
 (`!k:A ring.
        number_field k
        ==> haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k))
              ((@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               :(gpsd_ad^2^2)measure_space)`,
  REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
  ASM_REWRITE_TAC[]);;

let GPSD_SLAB_DOMAIN_FINITE = prove
 (`!(k:A ring) alpha beta (s0:gpsd_ad^2^2->bool).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> s0 IN measure_finite
                   (@m. haar_measure (general_linear_group(adele_ring k))
                          (general_linear_topology (adele_ring k)
                                                   (adele_topology k)) m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring k) (adele_topology k)) m)
     :(gpsd_ad^2^2)measure_space`;
    `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`]
    ADELE_GL2_HAAR_FUNDAMENTAL_DOMAIN_DET_BAND_FINITE) THEN
  REWRITE_TAC[IN_REAL_INTERVAL; GSYM det_norm_slab] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  ASM_SIMP_TAC[GPSD_HAAR] THEN
  ASM_SIMP_TAC[SET_RULE `(s:B->bool) SUBSET t ==> s INTER t = s`]);;

(* ------------------------------------------------------------------------- *)
(* GPS_WEIGHTED_INTEGRAL: the integral for the weighted measure is the       *)
(* integral of the weight times the function for the Haar measure restricted *)
(* to the slab domain.                                                       *)
(* ------------------------------------------------------------------------- *)

let GPS_WEIGHTED_INTEGRAL = prove
 (`!(k:A ring) alpha beta s0 md (hh:gpsd_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> (measure_integrable (weighted_measure k s0 md) hh <=>
             measure_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)
              (\x. Cx((idele_norm k (ring_matrix_det (adele_ring k) x)) rpow
                      (--md)) * hh x)) /\
            measure_integral (weighted_measure k s0 md) hh =
            measure_integral
             (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s0)
             (\x. Cx((idele_norm k (ring_matrix_det (adele_ring k) x)) rpow
                     (--md)) * hh x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:gpsd_ad^2^2->bool)`;
    `spectrum_weight (k:A ring) md`; `hh:gpsd_ad^2^2->complex`]
    MEASURE_INTEGRAL_DENSITY_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[weighted_measure; spectrum_weight; COMPLEX_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* GPS_WEIGHTED_LP: on a slab domain the weight lies between two positive    *)
(* constants, so L2 of the weighted measure is L2 of the restricted Haar     *)
(* measure.                                                                  *)
(* ------------------------------------------------------------------------- *)

let GPS_WEIGHTED_LP = prove
 (`!(k:A ring) alpha beta s0 md.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> measure_lp (weighted_measure k s0 md) (&2) =
            (measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)
              (&2):(gpsd_ad^2^2->complex)->bool)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  REWRITE_TAC[weighted_measure] THEN
  MATCH_MP_TAC MEASURE_LP_2_DENSITY_BOUNDED THEN
  MAP_EVERY EXISTS_TAC
   [`inv(alpha rpow md + beta rpow md)`;
    `alpha rpow (--md) + beta rpow (--md)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `alpha <= idele_norm (k:A ring)
              (ring_matrix_det (adele_ring k) (x:gpsd_ad^2^2)) /\
    idele_norm k (ring_matrix_det (adele_ring k) x) <= beta`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s0:gpsd_ad^2^2->bool) SUBSET
                 det_norm_slab (k:A ring) alpha beta` THEN
    REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[spectrum_weight; RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  MP_TAC(ISPECL
   [`alpha:real`; `beta:real`;
    `idele_norm (k:A ring) (ring_matrix_det (adele_ring k) (x:gpsd_ad^2^2))`;
    `md:real`] RPOW_SLAB_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_WEIGHTED_FINITE: the weighted measure lives on the slab domain, is    *)
(* finite, hence sigma-finite, and has the null sets of the restricted Haar  *)
(* measure.                                                                  *)
(* ------------------------------------------------------------------------- *)

let GPSD_WEIGHT_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 md.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> measure_real_integrable
             (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               s0)
             (spectrum_weight k md)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`] GPSD_SLAB_DOMAIN_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:gpsd_ad^2^2->bool)`;
    `spectrum_weight (k:A ring) md`;
    `\x:gpsd_ad^2^2. alpha rpow (--md) + beta rpow (--md)`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`restrict_measure
         (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                (general_linear_topology (adele_ring k) (adele_topology k)) m)
         (s0:gpsd_ad^2^2->bool)`;
      `alpha rpow (--md) + beta rpow (--md)`]
      MEASURE_REAL_INTEGRAL_CONST) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL];
      SIMP_TAC[]];
    ASM_MESON_TAC[REAL_LT_IMP_LE]]);;

let GPS_WEIGHTED_FINITE = prove
 (`!(k:A ring) alpha beta s0 md.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> measure_carrier (weighted_measure k s0 md) = s0 /\
            measure_carrier (weighted_measure k s0 md) IN
            measure_finite (weighted_measure k s0 md) /\
            sigma_finite_measure (weighted_measure k s0 md) /\
            (!n. measure_null (weighted_measure k s0 md) n <=>
                 measure_null
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`] GPSD_SLAB_DOMAIN_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`]
    GPSD_WEIGHT_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:gpsd_ad^2^2.
        x IN measure_carrier
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)
        ==> &0 < spectrum_weight k md x`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:gpsd_ad^2^2->bool)`;
    `spectrum_weight (k:A ring) md`] DENSITY_MEASURE_POS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM weighted_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
   (CONJUNCTS_THEN2 (LABEL_TAC "sets")
     (CONJUNCTS_THEN2 (LABEL_TAC "fin") (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `measure_carrier (weighted_measure (k:A ring) s0 md) =
    (s0:gpsd_ad^2^2->bool)`
  ASSUME_TAC THENL
   [USE_THEN "car" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:gpsd_ad^2^2->bool) IN
    measure_finite (weighted_measure (k:A ring) s0 md)`
  ASSUME_TAC THENL
   [USE_THEN "fin" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `restrict_measure
       (restrict_measure
         (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
                (general_linear_topology (adele_ring k) (adele_topology k)) m)
         s0) s0 =
      restrict_measure
       (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:gpsd_ad^2^2->bool)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[sigma_finite_measure] THEN
    EXISTS_TAC `{s0:gpsd_ad^2^2->bool}` THEN
    REWRITE_TAC[COUNTABLE_SING; SING_SUBSET; UNIONS_1] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC];
    GEN_TAC THEN REWRITE_TAC[weighted_measure] THEN
    MATCH_MP_TAC MEASURE_NULL_DENSITY_POS THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The continuous members are a subspace of L2 of the weighted measure       *)
(* (GPS_CONT_MEMBERS_SUBSPACE) and, with its pairing, a definite inner       *)
(* product space (GPS_CONT_MEMBERS_IPS_SPACE, from                           *)
(* MEASURE_LP_2_IPS_SPACE_SUBSPACE of FLT/cbd_hs_kernel.ml).                 *)
(* ------------------------------------------------------------------------- *)

let GPS_CONT_MEMBERS_SUBSPACE = prove
 (`!(k:A ring) alpha beta s0 xc md.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> (cbd_cont_members k s0 xc) SUBSET
            measure_lp (weighted_measure k s0 md) (&2) /\
            (\a. Cx(&0)) IN (cbd_cont_members k s0 xc) /\
            (!x y. x IN (cbd_cont_members k s0 xc) /\
                   y IN (cbd_cont_members k s0 xc)
                   ==> (\a. x a + y a) IN (cbd_cont_members k s0 xc)) /\
            (!c x. x IN (cbd_cont_members k s0 xc)
                   ==> (\a. c * x a) IN (cbd_cont_members k s0 xc))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`] GPS_WEIGHTED_LP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s0:gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`]
    CONT_MEMBER_SUBMODULE_ZERO_ADD_CMUL) THEN
  STRIP_TAC THEN
  REWRITE_TAC[cbd_cont_members; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cont_member_submodule; member_submodule;
                automorphic_function; IN_ELIM_THM] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_ADD_LID];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

let GPSD_CXI_DEFINITE_AE = prove
 (`!(k:A ring) alpha beta s0 xc md u.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ u IN cbd_cont_members k s0 xc /\
        measure_ae (weighted_measure k s0 md) (\x. u x = Cx(&0))
        ==> u = (\x. Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GPS_DEFINITE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `md:real`;
                 `\x:gpsd_ad^2^2. (u:gpsd_ad^2^2->complex) x = Cx(&0)`]
    GPSD_AE_WEIGHTED) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let GPS_CONT_MEMBERS_IPS_SPACE = prove
 (`!(k:A ring) alpha beta s0 xc md.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc
        ==> ips_space (cbd_cont_members k s0 xc)
              (\u v. measure_integral (weighted_measure k s0 md)
                       (\x. cnj(u x) * v x))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:gpsd_ad^2^2`,`:A`]
    MEASURE_LP_2_IPS_SPACE_SUBSPACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`; `md:real`]
    GPS_CONT_MEMBERS_SUBSPACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSD_CXI_DEFINITE_AE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Slab domains: the L2 condition does not depend on the slab domain.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Global points, invariance of the slabs, measurability of continuous       *)
(* functions for the chosen Haar measure.                                    *)
(* ------------------------------------------------------------------------- *)

let GPSD_GLOBAL_POINTS_IN_GL = prove
 (`!(k:A ring) (q:A^2^2).
        number_field k /\ q IN group_carrier(general_linear_group k)
        ==> ring_matrix_map (adele_map k) q IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  MP_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
    GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let GPSD_SLAB_INVARIANT = prove
 (`!(k:A ring) a b z (x:gpsd_ad^2^2).
        number_field k /\
        z IN IMAGE (ring_matrix_map (adele_map k))
                   (group_carrier(general_linear_group k)) /\
        x IN det_norm_slab k a b
        ==> group_mul (general_linear_group(adele_ring k)) z x IN
            det_norm_slab k a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) MP_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`] GPSD_GLOBAL_POINTS_IN_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL; IDELE_NORM_DET_GLOBAL_POINTS;
               REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

let GPSD_CONTINUOUS_MEASURABLE = prove
 (`!(k:A ring) (v:gpsd_ad^2^2->complex).
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v
        ==> measure_measurable
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m) v /\
            measure_measurable
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (lift o (\x. norm(v x) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring k) (adele_topology (k:A ring))
      :(gpsd_ad^2^2)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:A ring` GPSD_HAAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [haar_measure]);
    DISCH_TAC THEN
    SUBGOAL_THEN
     `lift o (\x. norm((v:gpsd_ad^2^2->complex) x) pow 2) =
      (\w:complex. lift(norm w pow 2)) o v`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM_POW_2]]);;

let GPSD_REAL_SCALE_BOUNDS = prove
 (`!alpha beta a n.
        &0 < alpha /\ &0 < a /\ a <= n /\ n <= a * (beta / alpha)
        ==> alpha <= alpha / a * n /\ alpha / a * n <= beta`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `alpha / a * a` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_DIV_RMUL; REAL_LT_IMP_NZ; REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `alpha / a * (a * (beta / alpha))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC `&0 < alpha` THEN UNDISCH_TAC `&0 < a` THEN
      CONV_TAC REAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* One central translate: if norm(v x) pow 2 is integrable on the slab       *)
(* domain s0 of [alpha,beta], it is integrable on the part of any other slab *)
(* domain s0' on which the idele norm of the determinant lies in             *)
(* [a, a * (beta / alpha)].                                                  *)
(* ------------------------------------------------------------------------- *)

let GPSD_L2_SLAB_PIECE = prove
 (`!(k:A ring) alpha beta s0 alpha' beta' s0' xc
    (v:gpsd_ad^2^2->complex) a.
        number_field k /\ hecke_character k xc /\
        is_slab_fundamental_domain k alpha beta s0 /\
        is_slab_fundamental_domain k alpha' beta' s0' /\
        is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        measure_real_integrable
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                                           (adele_topology k)) m)
           s0)
         (\x. norm(v x) pow 2) /\
        &0 < a
        ==> measure_real_integrable
             (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               (s0' INTER det_norm_slab k a (a * (beta / alpha))))
             (\x. norm(v x) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha':real`; `beta':real`;
                 `s0':gpsd_ad^2^2->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha':real`; `beta':real`;
                 `s0':gpsd_ad^2^2->bool`; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ASSUME `is_slab_fundamental_domain (k:A ring) alpha beta s0`) THEN
  REWRITE_TAC[is_slab_fundamental_domain] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_HAAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:gpsd_ad^2^2->complex`]
    GPSD_CONTINUOUS_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `is_ls_xi_function (k:A ring)
                  {z | ring_unit (adele_ring k) z} xc v`) THEN
  REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?z:gpsd_ad. ring_unit (adele_ring (k:A ring)) z /\
                idele_norm k z pow 2 = alpha / a`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `sqrt(alpha / a)`]
      EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POW_2 THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((xc:gpsd_ad->complex) z = Cx(&0))` ASSUME_TAC THENL
   [MP_TAC(ASSUME `hecke_character (k:A ring) xc`) THEN
    REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cz:gpsd_ad^2^2 = ring_matrix_scalar (adele_ring (k:A ring)) z` THEN
  SUBGOAL_THEN
   `(cz:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "cz" THEN ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q x:gpsd_ad^2^2.
        q IN IMAGE (ring_matrix_map (adele_map (k:A ring)))
                   (group_carrier(general_linear_group k)) /\
        x IN det_norm_slab k alpha beta
        ==> group_mul (general_linear_group(adele_ring k)) q x IN
            det_norm_slab k alpha beta) /\
    (!q x:gpsd_ad^2^2.
        q IN IMAGE (ring_matrix_map (adele_map (k:A ring)))
                   (group_carrier(general_linear_group k)) /\
        x IN det_norm_slab k alpha' beta'
        ==> group_mul (general_linear_group(adele_ring k)) q x IN
            det_norm_slab k alpha' beta')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GPSD_SLAB_INVARIANT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q x:gpsd_ad^2^2.
        q IN IMAGE (ring_matrix_map (adele_map (k:A ring)))
                   (group_carrier(general_linear_group k)) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> norm(v(group_mul (general_linear_group(adele_ring k)) q x)) pow 2 =
            norm((v:gpsd_ad^2^2->complex) x) pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:gpsd_ad^2^2.
        x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        ==> norm(v(group_mul (general_linear_group(adele_ring k)) cz x))
            pow 2 =
            norm((xc:gpsd_ad->complex) z) pow 2 *
            norm((v:gpsd_ad^2^2->complex) x) pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    EXPAND_TAC "cz" THEN ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm((xc:gpsd_ad->complex) z) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[COMPLEX_NORM_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:gpsd_ad^2^2.
        x IN det_norm_slab (k:A ring) a (a * (beta / alpha))
        ==> group_mul (general_linear_group(adele_ring k)) cz x IN
            det_norm_slab k alpha beta`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:gpsd_ad^2^2` THEN
    REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    SUBGOAL_THEN
     `idele_norm (k:A ring)
        (ring_matrix_det (adele_ring k)
          (ring_matrix_mul (adele_ring k) cz (x:gpsd_ad^2^2))) =
      alpha / a * idele_norm k (ring_matrix_det (adele_ring k) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "cz" THEN
      ASM_SIMP_TAC[IDELE_NORM_RING_MATRIX_DET_SCALAR];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)))] THEN
      ASM_SIMP_TAC[GROUP_MUL];
      MATCH_MP_TAC GPSD_REAL_SCALE_BOUNDS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:gpsd_ad^2^2.
        x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        ==> group_mul (general_linear_group(adele_ring k)) cz x =
            group_mul (general_linear_group(adele_ring k)) x cz`
  ASSUME_TAC THENL
   [EXPAND_TAC "cz" THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring k) (adele_topology k)) m)
     :(gpsd_ad^2^2)measure_space`;
    `IMAGE (ring_matrix_map (adele_map (k:A ring)))
           (group_carrier(general_linear_group k:(A^2^2)group))`;
    `det_norm_slab (k:A ring) alpha beta`; `s0:gpsd_ad^2^2->bool`;
    `det_norm_slab (k:A ring) alpha' beta'`; `s0':gpsd_ad^2^2->bool`;
    `cz:gpsd_ad^2^2`;
    `\x:gpsd_ad^2^2. norm((v:gpsd_ad^2^2->complex) x) pow 2`;
    `norm((xc:gpsd_ad->complex) z) pow 2`]
    FUNDAMENTAL_DOMAIN_TRANSLATE_REAL_INTEGRABLE_TRANSFER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LE_POW_2]; STRIP_TAC] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_RESTRICT_SUBSET THEN
  EXISTS_TAC
   `(s0':gpsd_ad^2^2->bool) INTER
    {x | x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
         group_mul (general_linear_group(adele_ring k)) cz x IN
         det_norm_slab k alpha beta}` THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:gpsd_ad^2^2` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `(x:gpsd_ad^2^2) IN det_norm_slab (k:A ring) a (a * (beta / alpha))` THEN
    SIMP_TAC[det_norm_slab; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many central translates: by induction on n the function is       *)
(* integrable on the part of s0' where the idele norm of the determinant     *)
(* lies in [a, a * (beta / alpha) pow (n + 1)].                              *)
(* ------------------------------------------------------------------------- *)

let GPSD_L2_SLAB_POW = prove
 (`!(k:A ring) alpha beta s0 alpha' beta' s0' xc
    (v:gpsd_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\
        is_slab_fundamental_domain k alpha beta s0 /\
        is_slab_fundamental_domain k alpha' beta' s0' /\
        is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        measure_real_integrable
         (restrict_measure
           (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k)
                                           (adele_topology k)) m)
           s0)
         (\x. norm(v x) pow 2)
        ==> !n a. &0 < a
                  ==> measure_real_integrable
                       (restrict_measure
                         (@m. haar_measure
                                (general_linear_group(adele_ring k))
                                (general_linear_topology (adele_ring k)
                                   (adele_topology k)) m)
                         (s0' INTER
                          det_norm_slab k a
                            (a * (beta / alpha) pow (n + 1))))
                       (\x. norm(v x) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha':real`; `beta':real`;
                 `s0':gpsd_ad^2^2->bool`; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ASSUME `is_slab_fundamental_domain (k:A ring) alpha beta s0`) THEN
  REWRITE_TAC[is_slab_fundamental_domain] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPEC `k:A ring` GPSD_HAAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:gpsd_ad^2^2->complex`]
    GPSD_CONTINUOUS_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < beta / alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. det_norm_slab (k:A ring) a b IN
          measure_sets
           ((@m. haar_measure (general_linear_group(adele_ring k))
                   (general_linear_topology (adele_ring k)
                                            (adele_topology k)) m)
            :(gpsd_ad^2^2)measure_space)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC DET_NORM_SLAB_HAAR_MEASURABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `a:real` THEN DISCH_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; REAL_POW_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                   `s0:gpsd_ad^2^2->bool`; `alpha':real`; `beta':real`;
                   `s0':gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`;
                   `v:gpsd_ad^2^2->complex`; `a:real`]
      GPSD_L2_SLAB_PIECE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a * (beta / alpha) pow (SUC n + 1) =
    (a * (beta / alpha) pow (n + 1)) * (beta / alpha)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < a * (beta / alpha) pow (n + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_RESTRICT_UNION THEN
  MAP_EVERY EXISTS_TAC
   [`(s0':gpsd_ad^2^2->bool) INTER
     det_norm_slab (k:A ring) a (a * (beta / alpha) pow (n + 1))`;
    `(s0':gpsd_ad^2^2->bool) INTER
     det_norm_slab (k:A ring) (a * (beta / alpha) pow (n + 1))
       ((a * (beta / alpha) pow (n + 1)) * (beta / alpha))`] THEN
  ASM_SIMP_TAC[MEASURE_SETS_INTER; REAL_LE_POW_2] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNION; IN_INTER; det_norm_slab; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                   `s0:gpsd_ad^2^2->bool`; `alpha':real`; `beta':real`;
                   `s0':gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`;
                   `v:gpsd_ad^2^2->complex`;
                   `a * (beta / alpha) pow (n + 1)`]
      GPSD_L2_SLAB_PIECE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_L2_DOMAIN: for a continuous function that is invariant under GL2(k)   *)
(* and has a central character, square integrability on one slab domain is   *)
(* square integrability on every slab domain.                                *)
(* ------------------------------------------------------------------------- *)

let GPSD_L2_DOMAIN_IMP = prove
 (`!(k:A ring) alpha beta s0 alpha' beta' s0' xc
    (v:gpsd_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\
        is_slab_fundamental_domain k alpha beta s0 /\
        is_slab_fundamental_domain k alpha' beta' s0' /\
        is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        v IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2)
        ==> v IN measure_lp
                  (restrict_measure
                    (@m. haar_measure (general_linear_group(adele_ring k))
                           (general_linear_topology (adele_ring k)
                                                    (adele_topology k)) m)
                    s0') (&2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_MEASURE_LP_2_COMPLEX] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha':real`; `beta':real`;
                 `s0':gpsd_ad^2^2->bool`; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:gpsd_ad^2^2->complex`]
    GPSD_CONTINUOUS_MEASURABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ASSUME `is_slab_fundamental_domain (k:A ring) alpha beta s0`) THEN
  MP_TAC(ASSUME `is_slab_fundamental_domain (k:A ring) alpha' beta' s0'`) THEN
  REWRITE_TAC[is_slab_fundamental_domain] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`beta / alpha`; `beta' / alpha'`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                 `s0:gpsd_ad^2^2->bool`; `alpha':real`; `beta':real`;
                 `s0':gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`;
                 `v:gpsd_ad^2^2->complex`]
    GPSD_L2_SLAB_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `alpha':real`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(s0':gpsd_ad^2^2->bool) INTER
    det_norm_slab (k:A ring) alpha' (alpha' * (beta / alpha) pow (n + 1)) =
    s0'`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  MATCH_MP_TAC(SET_RULE `(s:B->bool) SUBSET t ==> s INTER t = s`) THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `det_norm_slab (k:A ring) alpha' beta'` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; det_norm_slab; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `beta':real` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `beta' / alpha' <= (beta / alpha) pow (n + 1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(beta / alpha) pow n` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_POW_MONO THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ARITH_TAC];
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC]);;

let GPS_L2_DOMAIN = prove
 (`!(k:A ring) alpha beta s0 alpha' beta' s0' xc
    (v:gpsd_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\
        is_slab_fundamental_domain k alpha beta s0 /\
        is_slab_fundamental_domain k alpha' beta' s0' /\
        is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v
        ==> (v IN measure_lp
                   (restrict_measure
                     (@m. haar_measure (general_linear_group(adele_ring k))
                            (general_linear_topology (adele_ring k)
                                                     (adele_topology k)) m)
                     s0) (&2) <=>
             v IN measure_lp
                   (restrict_measure
                     (@m. haar_measure (general_linear_group(adele_ring k))
                            (general_linear_topology (adele_ring k)
                                                     (adele_topology k)) m)
                     s0') (&2))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
                   `s0:gpsd_ad^2^2->bool`; `alpha':real`; `beta':real`;
                   `s0':gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`;
                   `v:gpsd_ad^2^2->complex`] GPSD_L2_DOMAIN_IMP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `alpha':real`; `beta':real`;
                   `s0':gpsd_ad^2^2->bool`; `alpha:real`; `beta:real`;
                   `s0:gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`;
                   `v:gpsd_ad^2^2->complex`] GPSD_L2_DOMAIN_IMP) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_DOMAIN: only the L2 clause of a class space depends on the slab       *)
(* domain.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GPS_DOMAIN = prove
 (`!(k:A ring) alpha beta s0 alpha' beta' s0' xc U s chis tb.
     number_field k /\ hecke_character k xc /\
     is_slab_fundamental_domain k alpha beta s0 /\
     is_slab_fundamental_domain k alpha' beta' s0'
     ==> cbd_class_space k s0 xc U s chis tb =
         cbd_class_space k s0' xc U s chis tb`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `v:gpsd_ad^2^2->complex` THEN
  ASM_CASES_TAC
   `is_ls_xi_function (k:A ring) {z | ring_unit (adele_ring k) z} xc v /\
    continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      v` THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
      `alpha':real`; `beta':real`; `s0':gpsd_ad^2^2->bool`;
      `xc:gpsd_ad->complex`; `v:gpsd_ad^2^2->complex`] GPS_L2_DOMAIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[cbd_class_space; production_pins_of;
                    isotypic_cusp_form_at; adelic_cusp_form;
                    automorphic_function; IN_ELIM_THM];
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
                adelic_cusp_form; automorphic_function; IN_ELIM_THM;
                is_ls_xi_function] THEN
    DISCH_TAC THEN MATCH_MP_TAC(TAUT `~a /\ ~b ==> (a <=> b)`) THEN
    CONJ_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Coset systems of product levels.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The component at a prime of an adelic matrix (local_at of                 *)
(* FLT/unitfactor.ml) in the notation of FLT/adelicgl2.ml: it is             *)
(* multiplicative on GL2 of the adeles, and the component of an embedded     *)
(* local matrix is the matrix at its own prime and 1 elsewhere.              *)
(* ------------------------------------------------------------------------- *)

let GPSD_LOCAL_AT = prove
 (`!(k:A ring) p (x:gpsd_ad^2^2).
        local_at k p x = ring_matrix_map (\a. a p) (ring_matrix_map SND x)`,
  REWRITE_TAC[local_at; ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let GPSD_LOCAL_AT_EMBED = prove
 (`!(k:A ring) P p (m:gpsd_lf^2^2).
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)})
        ==> local_at k p
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) =
            (if p = P then m
             else ring_matrix_1
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GPSD_LOCAL_AT; FINITE_GL_EMBEDDING_COMPONENTS] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT]);;

let GPSD_SND_RING_MATRIX = prove
 (`!(k:A ring) (x:gpsd_ad^2^2).
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix (adele_ring k) x /\
            ring_matrix (finite_adele_ring(ring_of_integers k))
                        (ring_matrix_map SND x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELICGL2_SND_GL) THEN
  POP_ASSUM MP_TAC THEN
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let GPSD_LOCAL_AT_MUL = prove
 (`!(k:A ring) p (x:gpsd_ad^2^2) y.
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> local_at k p (ring_matrix_mul (adele_ring k) x y) =
            ring_matrix_mul
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (local_at k p x) (local_at k p y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:gpsd_ad^2^2`] GPSD_SND_RING_MATRIX) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:gpsd_ad^2^2`] GPSD_SND_RING_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GPSD_LOCAL_AT] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX; ADELICGL2_EVAL_MATRIX]);;

(* ------------------------------------------------------------------------- *)
(* At a prime P outside the bad set a level contains the embedded integral   *)
(* group GL2(O_P): the sixth clause of cbd_level.                            *)
(* ------------------------------------------------------------------------- *)

let GPSD_EMBED_INTEGRAL_IN_LEVEL = prove
 (`!(k:A ring) s lev P (m:gpsd_lf^2^2).
        number_field k /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        m IN IMAGE (ring_matrix_map
                     (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers k) P) a}))
                   (group_carrier(general_linear_group
                      (adic_completion_ring (ring_of_integers k) P)))
        ==> finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P m) IN lev`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `(m:gpsd_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (INST_TYPE [`:2`,`:N`]
      GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `m:gpsd_lf^2^2`] RING_MATRIX_MAP_GL_IMAGE_ENTRIES)) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_carrier(ring_of_integers (k:A ring))`;
                 `m:gpsd_lf^2^2`]
    FINITE_GL_EMBEDDING_LOCAL_INTEGRAL_LEVEL_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_CARRIER] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      PRIME_IMP_PROPER_IDEAL) THEN
    ASM_REWRITE_TAC[proper_ideal] THEN SET_TAC[];
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC] THEN
  MP_TAC(ASSUME `cbd_level (k:A ring) s lev`) THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers (k:A ring))`]
      ADELIC_LEVEL_ONE_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ASSUME `cbd_level (k:A ring) s lev`) THEN
    REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool` o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `p:A->bool`; `m:gpsd_lf^2^2`]
      GPSD_LOCAL_AT_EMBED) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The component at a prime of an element of a level lies in the integral    *)
(* group GL2(O_P) (second clause of cbd_level: the level is integral).       *)
(* ------------------------------------------------------------------------- *)

let GPSD_LEVEL_LOCAL_COMPONENT = prove
 (`!(k:A ring) s lev P (x:gpsd_ad^2^2).
        number_field k /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN lev
        ==> local_at k P x IN
            IMAGE (ring_matrix_map
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) a}))
                  (group_carrier(general_linear_group
                     (adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ASSUME `cbd_level (k:A ring) s lev`) THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN
  REWRITE_TAC[is_integral_level] THEN
  DISCH_THEN(MP_TAC o SPEC `x:gpsd_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ring_matrix_map; finite_level_zero; IN_ELIM_THM] THEN
  REWRITE_TAC[GPSD_LOCAL_AT] THEN
  ABBREV_TAC `z:gpsd_fa^2^2 = ring_matrix_map SND (x:gpsd_ad^2^2)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))),
      general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     (ring_matrix_map (\b:gpsd_fa. b P):gpsd_fa^2^2->gpsd_lf^2^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
    `ring_matrix_map (\b:gpsd_fa. b P) (z:gpsd_fa^2^2):gpsd_lf^2^2`]
    RING_MATRIX_MAP_GL_IMAGE_ENTRIES)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  SUBGOAL_THEN
   `ring_matrix_inv
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     (ring_matrix_map (\b:gpsd_fa. b P) (z:gpsd_fa^2^2)) =
    ring_matrix_map (\b. b P)
     (ring_matrix_inv (finite_adele_ring(ring_of_integers k)) z)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `z:gpsd_fa^2^2` o
      MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  MP_TAC(ASSUME
   `finite_level_zero_matrix (ring_of_integers (k:A ring))
      (ring_carrier(ring_of_integers k)) (z:gpsd_fa^2^2)`) THEN
  MP_TAC(ASSUME
   `finite_level_zero_matrix (ring_of_integers (k:A ring))
      (ring_carrier(ring_of_integers k))
      (ring_matrix_inv (finite_adele_ring(ring_of_integers k))
                       (z:gpsd_fa^2^2))`) THEN
  REWRITE_TAC[finite_level_zero_matrix; integral_finite_adeles;
              cartesian_product; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An embedded local matrix that lies in a level is integral.                *)
(* ------------------------------------------------------------------------- *)

let GPSD_LEVEL_BACK = prove
 (`!(k:A ring) s lev P (m:gpsd_lf^2^2).
        number_field k /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P m) IN lev
        ==> m IN
            IMAGE (ring_matrix_map
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) a}))
                  (group_carrier(general_linear_group
                     (adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`; `P:A->bool`;
    `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (m:gpsd_lf^2^2))`]
    GPSD_LEVEL_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `P:A->bool`; `m:gpsd_lf^2^2`]
    GPSD_LOCAL_AT_EMBED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of GL2(K_P) into GL2 of the adeles is a homomorphism, and   *)
(* an element of the finite adelic group whose component at P is 1 commutes  *)
(* with the embedded local matrices.                                         *)
(* ------------------------------------------------------------------------- *)

let GPSD_EMBED_HOMOMORPHISM = prove
 (`!(k:A ring) P.
        group_homomorphism
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)),
          general_linear_group(adele_ring k))
         (\y:gpsd_lf^2^2.
            finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P y))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     :(gpsd_lf^2^2)group`;
    `general_linear_group(finite_adele_ring(ring_of_integers (k:A ring)))
     :(gpsd_fa^2^2)group`;
    `general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `local_gl_embedding (ring_of_integers (k:A ring)) P
     :gpsd_lf^2^2->gpsd_fa^2^2`;
    `finite_gl_embedding (k:A ring):gpsd_fa^2^2->gpsd_ad^2^2`]
    GROUP_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF; GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
   (ISPEC `k:A ring` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  SIMP_TAC[group_monomorphism]);;

let GPSD_LOCAL_TRIVIAL_COMMUTES = prove
 (`!(k:A ring) P (y:gpsd_ad^2^2) (m:gpsd_lf^2^2).
        prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0(ring_of_integers k)}) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_matrix_map FST y = ring_matrix_1 (infinite_adele_ring k) /\
        local_at k P y =
        ring_matrix_1
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        m IN group_carrier(general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring k) y
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) =
            ring_matrix_mul (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P m)) y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GPSD_LOCAL_AT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:gpsd_ad^2^2`] GPSD_SND_RING_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `m:gpsd_lf^2^2`]
    ADELICGL2_FGE_LGE_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GPSD_SND_RING_MATRIX o
    CONJUNCT1) THEN
  GEN_REWRITE_TAC I [RING_MATRIX_MAP_FST_SND_EQ] THEN
  ASM_SIMP_TAC[ADELICGL2_FST_SND_MATRIX] THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  MATCH_MP_TAC FINITE_ADELE_MATRIX_LOCAL_COMM THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(m:gpsd_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
  THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The integral group GL2(O_P), as a subgroup of GL2(K_P).                   *)
(* ------------------------------------------------------------------------- *)

let GPSD_LOCAL_INTEGRAL_SUBGROUP = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> IMAGE (ring_matrix_map
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) a}))
                  (group_carrier(general_linear_group
                     (adic_completion_ring (ring_of_integers k) P)))
            subgroup_of
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
             :(gpsd_lf^2^2)group)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `general_linear_group (adic_completion_ring (ring_of_integers (k:A ring)) P)
    :((num->A->bool)^2^2)group` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP; CARRIER_SUBGROUP_OF]);;

(* ------------------------------------------------------------------------- *)
(* The splitting of a level at a prime P outside the bad set: every element  *)
(* is the embedded image of its component at P (an integral matrix) times an *)
(* element of the level that commutes with the embedded local matrices.      *)
(* ------------------------------------------------------------------------- *)

let GPSD_LEVEL_SPLIT = prove
 (`!(k:A ring) s lev P (gP:gpsd_lf^2^2) (x:gpsd_ad^2^2).
        number_field k /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        gP IN group_carrier(general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        x IN lev
        ==> ?a0 a1.
              a0 IN
              IMAGE (ring_matrix_map
                      (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) P)
                              a}))
                    (group_carrier(general_linear_group
                       (adic_completion_ring (ring_of_integers k) P))) /\
              a1 IN lev /\
              x = group_mul (general_linear_group(adele_ring k))
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) P a0)) a1 /\
              group_mul (general_linear_group(adele_ring k)) a1
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P gP)) =
              group_mul (general_linear_group(adele_ring k))
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) P gP)) a1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`; `P:A->bool`;
    `x:gpsd_ad^2^2`] GPSD_LEVEL_LOCAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a0:gpsd_lf^2^2 = local_at (k:A ring) P x` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`; `P:A->bool`;
    `a0:gpsd_lf^2^2`] GPSD_EMBED_INTEGRAL_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ea:gpsd_ad^2^2 =
    finite_gl_embedding (k:A ring)
     (local_gl_embedding (ring_of_integers k) P (a0:gpsd_lf^2^2))` THEN
  DISCH_TAC THEN
  MP_TAC(ASSUME `cbd_level (k:A ring) s lev`) THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!y:gpsd_ad^2^2.
        y IN lev
        ==> y IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `a1:gpsd_ad^2^2 =
    group_mul (general_linear_group(adele_ring (k:A ring)))
     (group_inv (general_linear_group(adele_ring k)) ea) x` THEN
  SUBGOAL_THEN `(a1:gpsd_ad^2^2) IN lev` ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a0:gpsd_lf^2^2`; `a1:gpsd_ad^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "a1" THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MATCH_MP_TAC GPSD_LOCAL_TRIVIAL_COMMUTES THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ASSUME `cbd_level (k:A ring) s lev`) THEN
    REWRITE_TAC[cbd_level] THEN DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN
    REWRITE_TAC[is_integral_level] THEN
    DISCH_THEN(MP_TAC o SPEC `a1:gpsd_ad^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GSYM ring_matrix_map; el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_LOCAL_INTEGRAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a0:gpsd_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  EXPAND_TAC "a1" THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`;
    `group_inv (general_linear_group(adele_ring (k:A ring)))
               (ea:gpsd_ad^2^2)`;
    `x:gpsd_ad^2^2`] GPSD_LOCAL_AT_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  DISCH_THEN(MP_TAC o SPEC `a0:gpsd_lf^2^2` o
    MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GPSD_LOCAL_AT_EMBED] THEN
  REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     :(gpsd_lf^2^2)group`;
    `a0:gpsd_lf^2^2`] GROUP_MUL_LINV) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* A local Hecke coset system at a prime P outside the bad set, for the      *)
(* integral group GL2(O_P), embeds into a Hecke coset system of the level    *)
(* (HECKE_COSET_SYSTEM_SPLIT_TRANSFER of the tree; the analogue for product  *)
(* levels of HECKE_COSET_SYSTEM_LOCAL_ADELIC).                               *)
(* ------------------------------------------------------------------------- *)

let GPSD_LEVEL_SPLIT_TRANSFER = prove
 (`!(k:A ring) s lev P (gP:gpsd_lf^2^2) (sr:gpsd_lf^2^2->bool).
        number_field k /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s) /\
        gP IN group_carrier(general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))) /\
        hecke_coset_system
         (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (IMAGE (ring_matrix_map
                  (ring_fractionate
                    (adic_completion_ring (ring_of_integers k) P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) P) a}))
                (group_carrier(general_linear_group
                   (adic_completion_ring (ring_of_integers k) P))))
         gP sr (\y. y)
        ==> hecke_coset_system (general_linear_group(adele_ring k)) lev
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P gP))
             (IMAGE (\y. finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) P y)) sr)
             (\y. y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     :(gpsd_lf^2^2)group`;
    `general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `\y:gpsd_lf^2^2.
        finite_gl_embedding (k:A ring)
         (local_gl_embedding (ring_of_integers k) P y)`;
    `IMAGE (ring_matrix_map
             (ring_fractionate
               (adic_completion_ring (ring_of_integers (k:A ring)) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a}))
           (group_carrier(general_linear_group
              (adic_completion_ring (ring_of_integers k) P)))
     :gpsd_lf^2^2->bool`;
    `lev:gpsd_ad^2^2->bool`; `gP:gpsd_lf^2^2`; `sr:gpsd_lf^2^2->bool`]
    HECKE_COSET_SYSTEM_SPLIT_TRANSFER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GPSD_EMBED_HOMOMORPHISM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSD_LOCAL_INTEGRAL_SUBGROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(ASSUME `cbd_level (k:A ring) s lev`) THEN
    REWRITE_TAC[cbd_level] THEN DISCH_THEN(ACCEPT_TAC o el 0 o CONJUNCTS);
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `w:(num->A->bool)^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC GPSD_EMBED_INTEGRAL_IN_LEVEL THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:gpsd_lf^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
      `P:A->bool`; `m:gpsd_lf^2^2`] GPSD_LEVEL_BACK) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
      `P:A->bool`; `gP:gpsd_lf^2^2`; `x:gpsd_ad^2^2`] GPSD_LEVEL_SPLIT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_COSET_SYSTEM: at a prime pr there are N(pr) + 1 embedded local        *)
(* matrices that form a Hecke coset system of hecke_generator k pr for       *)
(* EVERY level whose bad set does not contain pr. The local system is the    *)
(* one of GL2_LOCAL_HECKE_COSET_SYSTEM (as in the tree's proof of            *)
(* GL2_ADELIC_HECKE_COSET_SYSTEM), enumerated by 0..N(pr) with the size      *)
(* theorem GL2_HECKE_COSET_SYSTEM_DIAG_PI_HAS_SIZE_NORM_ADD_ONE.             *)
(* ------------------------------------------------------------------------- *)

let GPSD_LOCAL_SYSTEM_NUMSEG = prove
 (`!(k:A ring) pr.
        number_field k /\ prime_ideal (ring_of_integers k) pr /\
        ~(pr = {ring_0 k})
        ==> ?(gP:gpsd_lf^2^2) (tl:gpsd_lf^2^2->bool) (rl:num->gpsd_lf^2^2).
              gP IN group_carrier(general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) pr))) /\
              finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) pr gP) =
              hecke_generator k pr /\
              hecke_coset_system
               (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) pr)))
               (IMAGE (ring_matrix_map
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) pr)
                          {a | ring_regular
                                (adic_completion_ring (ring_of_integers k) pr)
                                a}))
                      (group_carrier(general_linear_group
                         (adic_completion_ring (ring_of_integers k) pr))))
               gP tl (\y. y) /\
              (!m. m < ideal_norm (ring_of_integers k) pr + 1
                   ==> rl m IN tl) /\
              (!x. x IN tl
                   ==> ?m. m < ideal_norm (ring_of_integers k) pr + 1 /\
                           rl m = x) /\
              (!i j. i < ideal_norm (ring_of_integers k) pr + 1 /\
                     j < ideal_norm (ring_of_integers k) pr + 1 /\
                     rl i = rl j
                     ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(pr = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `pr:A->bool`; `u:A`]
    DEDEKIND_ADIC_COMPLETION_UNIFORMIZER_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `pr:A->bool`]
    RING_IDEAL_COSET_REPS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `pr:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `pr:A->bool`; `u:A`;
                 `c:A->bool`] DEDEKIND_ADIC_COMPLETION_RESIDUE_REPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (pr:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (pr:A->bool))`;
    `ring_fractionate (adic_completion_ring (ring_of_integers k) pr)
       {a | ring_regular (adic_completion_ring (ring_of_integers k)
                                               (pr:A->bool)) a}`;
    `adic_completion_ring_map (ring_of_integers k) pr (u:A)`;
    `IMAGE (adic_completion_ring_map (ring_of_integers k) pr) (c:A->bool)`]
   GL2_LOCAL_HECKE_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let hd,args = strip_comb(concl th) in
    if fst(dest_const hd) = "hecke_coset_system" then
      MAP_EVERY EXISTS_TAC [el 2 args; el 3 args] THEN
      MP_TAC(ISPECL
       [`ring_of_integers(k:A ring)`; `pr:A->bool`;
        `fraction_ring
          (adic_completion_ring (ring_of_integers k) (pr:A->bool))`;
        `ring_fractionate (adic_completion_ring (ring_of_integers k) pr)
           {a | ring_regular (adic_completion_ring (ring_of_integers k)
                                                   (pr:A->bool)) a}`;
        `adic_completion_ring_map (ring_of_integers k) pr (u:A)`;
        el 3 args; el 4 args]
       GL2_HECKE_COSET_SYSTEM_DIAG_PI_HAS_SIZE_NORM_ADD_ONE)
    else failwith "") THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ideal_norm] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rl:num->gpsd_lf^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_OF_FRACTIONS_DIAG_IRREDUCIBLE_IN_GL THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers k) (pr:A->bool)` THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let GPS_COSET_SYSTEM = prove
 (`!(k:A ring) pr.
     number_field k /\ prime_ideal (ring_of_integers k) pr /\
     ~(pr = {ring_0 k})
     ==> ?reps.
           (!i. i IN 0..ideal_norm (ring_of_integers k) pr
                ==> ?r. r IN group_carrier(general_linear_group
                          (fraction_ring
                            (adic_completion_ring
                              (ring_of_integers k) pr))) /\
                        reps i =
                        finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) pr r)) /\
           !s lev.
              cbd_level k s lev /\ ~(pr IN s)
              ==> hecke_coset_system (general_linear_group(adele_ring k)) lev
                    (hecke_generator k pr)
                    (0..ideal_norm (ring_of_integers k) pr) reps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPSD_LOCAL_SYSTEM_NUMSEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gP:gpsd_lf^2^2`
   (X_CHOOSE_THEN `tl:gpsd_lf^2^2->bool`
     (X_CHOOSE_THEN `rl:num->gpsd_lf^2^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!y:gpsd_lf^2^2.
        y IN tl
        ==> y IN group_carrier(general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers (k:A ring)) pr)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr))
       :(gpsd_lf^2^2)group`;
      `IMAGE (ring_matrix_map
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers (k:A ring)) pr)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) pr) a}))
             (group_carrier(general_linear_group
                (adic_completion_ring (ring_of_integers k) pr)))
       :gpsd_lf^2^2->bool`;
      `gP:gpsd_lf^2^2`; `tl:gpsd_lf^2^2->bool`; `\y:gpsd_lf^2^2. y`]
      HECKE_COSET_SYSTEM_REPS_IN_CARRIER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPSD_LOCAL_INTEGRAL_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i:num. finite_gl_embedding (k:A ring)
             (local_gl_embedding (ring_of_integers k) pr
               ((rl:num->gpsd_lf^2^2) i))` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(rl:num->gpsd_lf^2^2) i` THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[ARITH_RULE `m <= n ==> m < n + 1`];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_REINDEX THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (\i:num. finite_gl_embedding (k:A ring)
               (local_gl_embedding (ring_of_integers k) pr
                 ((rl:num->gpsd_lf^2^2) i)))
            (0..ideal_norm (ring_of_integers k) pr) =
      IMAGE (\y. finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) pr y))
            (tl:gpsd_lf^2^2->bool)`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_NUMSEG; LE_0] THEN
      ASM_SMT_TAC[ARITH_RULE `m < n + 1 <=> m <= n`];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
      `pr:A->bool`; `gP:gpsd_lf^2^2`; `tl:gpsd_lf^2^2->bool`]
      GPSD_LEVEL_SPLIT_TRANSFER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `i < ideal_norm (ring_of_integers (k:A ring)) pr + 1 /\
    j < ideal_norm (ring_of_integers (k:A ring)) pr + 1`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rl:num->gpsd_lf^2^2) i IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr))) /\
    rl j IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) pr)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(rl:num->gpsd_lf^2^2) i = rl j` ASSUME_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
     [`ring_of_integers(k:A ring)`; `pr:A->bool`]
     GROUP_MONOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(INST_TYPE [`:2`,`:N`] (ISPEC `k:A ring`
     GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GPS_SHRINK: a class space for (U,s) lies in the class space for a smaller *)
(* level U' and a larger bad set s'. Only three clauses of                   *)
(* isotypic_cusp_form_at change: the invariance under the level, the Hecke   *)
(* clause (the system of GPS_COSET_SYSTEM serves U and U', and the coset sum *)
(* does not depend on the system: HECKE_COSET_SYSTEM_SUM_EQ) and the central *)
(* clause.                                                                   *)
(* ------------------------------------------------------------------------- *)

let GPS_SHRINK = prove
 (`!(k:A ring) alpha beta s0 xc U s U' s' chis tb.
     number_field k /\ hecke_character k xc /\
     is_slab_fundamental_domain k alpha beta s0 /\
     cbd_level k s U /\ cbd_level k s' U' /\ U' SUBSET U /\ s SUBSET s'
     ==> cbd_class_space k s0 xc U s chis tb SUBSET
         cbd_class_space k s0 xc U' s' chis tb`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; cbd_class_space; IN_ELIM_THM] THEN
  X_GEN_TAC `f:gpsd_ad^2^2->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ASSUME `cbd_level (k:A ring) s' U'`) THEN
  MP_TAC(ASSUME `cbd_level (k:A ring) s U`) THEN
  REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS) THEN
  DISCH_THEN(ASSUME_TAC o el 3 o CONJUNCTS) THEN
  REWRITE_TAC[production_pins_of; isotypic_cusp_form_at] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[SUBSET]] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((P:A->bool) IN s)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    try is_exists(rand(snd(dest_forall(concl th))))
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps0:num->gpsd_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPS_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `reps1:num->gpsd_ad^2^2`
   (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`s:(A->bool)->bool`; `U:gpsd_ad^2^2->bool`] th) THEN
    MP_TAC(SPECL [`s':(A->bool)->bool`; `U':gpsd_ad^2^2->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `reps1:num->gpsd_ad^2^2` THEN
  MATCH_MP_TAC(TAUT `(a /\ b /\ c) /\ d ==> a /\ b /\ c /\ d`) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[hecke_coset_system]); ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_coset_system (general_linear_group(adele_ring (k:A ring)))
      U (hecke_generator k P)
      (0..ideal_norm (ring_of_integers k) P)
      (reps0:num->gpsd_ad^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[hecke_coset_system] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:gpsd_ad^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `U:gpsd_ad^2^2->bool`; `hecke_generator (k:A ring) P`;
    `0..ideal_norm (ring_of_integers (k:A ring)) P`;
    `reps0:num->gpsd_ad^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) P`;
    `reps1:num->gpsd_ad^2^2`; `f:gpsd_ad^2^2->complex`; `y:gpsd_ad^2^2`]
    HECKE_COSET_SYSTEM_SUM_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[HECKE_GENERATOR];
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The adjoint of a Hecke operator on right invariant members.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The determinant of an element of a level has idele norm 1: the element is *)
(* integral at every prime and its archimedean part is the identity          *)
(* (IDELE_NORM_DET_ADELIC_LEVEL_ZERO of the tree).                           *)
(* ------------------------------------------------------------------------- *)

let GPSD_LEVEL_DET_NORM = prove
 (`!(k:A ring) s lev (h:gpsd_ad^2^2).
        number_field k /\ cbd_level k s lev /\ h IN lev
        ==> idele_norm k (ring_matrix_det (adele_ring k) h) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `cbd_level (k:A ring) s lev`) THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
                       MP_TAC(el 1 (CONJUNCTS th))) THEN
  REWRITE_TAC[is_integral_level] THEN
  DISCH_THEN(MP_TAC o SPEC `h:gpsd_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:gpsd_ad^2^2`]
    IDELE_NORM_DET_ADELIC_LEVEL_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[adelic_level_zero; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC PRODUCT_EQ_1 THEN X_GEN_TAC `e:A->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((lambda i j. FST((h:gpsd_ad^2^2)$i$j) (e:A->complex)):complex^2^2) =
    ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP); ring_matrix_1;
                CART_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; COMPLEX_RING_CLAUSES];
    REWRITE_TAC[RING_MATRIX_DET_1; COMPLEX_RING_CLAUSES; COMPLEX_NORM_CX;
                REAL_ABS_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of the Hecke generator at P is the uniformizer idele at   *)
(* P (the tree has this as LTHC_HECKE_GENERATOR_DET in FLT/                  *)
(* ltheckechar.ml, outside the closure of this file, and as a local lemma of *)
(* FLT/dirichletidele.ml, whose proof is repeated here); its idele norm      *)
(* is the inverse of the norm of P.                                          *)
(* ------------------------------------------------------------------------- *)

let GPSD_HECKE_GENERATOR_DET = prove
 (`!(k:A ring) (P:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 k})
     ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
         uniformizer_idele k P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$1 IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$2 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$1 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$2 = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                finite_adele_splice; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO] THEN
  SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
           LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
  REWRITE_TAC[uniformizer_idele; PAIR_EQ; finite_adele_splice;
              FINITE_ADELE_RING; RESTRICTION_EXTENSION;
              CONJUNCT1 RING_OF_INTEGERS] THEN
  SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]);;

let GPSD_HECKE_GENERATOR_DET_NORM = prove
 (`!(k:A ring) (P:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 k})
     ==> idele_norm k (ring_matrix_det (adele_ring k) (hecke_generator k P)) =
         inv(&(ideal_norm (ring_of_integers k) P))`,
  SIMP_TAC[GPSD_HECKE_GENERATOR_DET; IDELE_NORM_UNIFORMIZER_IDELE]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke generator is diag(a,1) over the adele ring, a its determinant.  *)
(* ------------------------------------------------------------------------- *)

let GPSD_HECKE_GENERATOR_MAT2 = prove
 (`!(k:A ring) (P:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 k})
     ==> hecke_generator k P =
         ring_mat2 (ring_matrix_det (adele_ring k) (hecke_generator k P))
                   (ring_0 (adele_ring k)) (ring_0 (adele_ring k))
                   (ring_1 (adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$1 IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$2 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$1 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$2 = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                finite_adele_splice; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RATOR_CONV o RATOR_CONV o
                   RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The local swap matrix lies in the integral group GL2(O_P).                *)
(* ------------------------------------------------------------------------- *)

let GPSD_LOCAL_SWAP_INTEGRAL = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ((lambda i j.
               if i = j
               then ring_0 (fraction_ring
                             (adic_completion_ring (ring_of_integers k) P))
               else ring_1 (fraction_ring
                             (adic_completion_ring (ring_of_integers k) P)))
             :gpsd_lf^2^2) IN
            IMAGE (ring_matrix_map
                    (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) P)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) a}))
                  (group_carrier(general_linear_group
                     (adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `ring_mat2 (ring_0 (adic_completion_ring (ring_of_integers (k:A ring)) P))
              (ring_1 (adic_completion_ring (ring_of_integers k) P))
              (ring_1 (adic_completion_ring (ring_of_integers k) P))
              (ring_0 (adic_completion_ring (ring_of_integers k) P))
    :(num->A->bool)^2^2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_0; RING_1; ring_sub;
             RING_ADD_LZERO; RING_NEG; RING_UNIT_NEG; RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the Hecke generator at a prime outside s is the generator  *)
(* itself up to a central element and two elements of the level:             *)
(* gen = diag(a,1) with a = det gen, the embedded local swap w lies in the   *)
(* level, w gen w = diag(1,a) and gen^-1 = diag(inv a,1) =                   *)
(* scalar(inv a) * diag(1,a).                                                *)
(* ------------------------------------------------------------------------- *)

let GPSD_HECKE_GENERATOR_INV = prove
 (`!(k:A ring) s lev P.
     number_field k /\ cbd_level k s lev /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s)
     ==> ?z u1 u2.
           ring_unit (adele_ring k) z /\ u1 IN lev /\ u2 IN lev /\
           ring_matrix_inv (adele_ring k) (hecke_generator k P) =
           ring_matrix_mul (adele_ring k)
            (ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) z) u1)
              (hecke_generator k P))
            u2 /\
           ring_mul (adele_ring k) z
            (ring_matrix_det (adele_ring k) (hecke_generator k P)) =
           ring_1 (adele_ring k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_LOCAL_SWAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `jl:gpsd_lf^2^2 =
    lambda i j.
       if i = j
       then ring_0 (fraction_ring
                     (adic_completion_ring (ring_of_integers (k:A ring)) P))
       else ring_1 (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`; `P:A->bool`;
    `jl:gpsd_lf^2^2`] GPSD_EMBED_INTEGRAL_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_HECKE_GENERATOR_MAT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_matrix_det (adele_ring k) (hecke_generator k P))`
  MP_TAC THENL
   [UNDISCH_TAC
     `hecke_generator (k:A ring) P IN
      group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?gP:gpsd_lf^2^2.
        gP IN group_carrier(general_linear_group
          (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) P))) /\
        finite_gl_embedding k (local_gl_embedding (ring_of_integers k) P gP) =
        hecke_generator k P`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_LOCAL_SYSTEM_NUMSEG) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_LOCAL_INTEGRAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(jl:gpsd_lf^2^2) IN
    group_carrier(general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `gP:gpsd_lf^2^2`]
    FINITE_GL_EMBEDDING_LOCAL_SWAP_CONJ) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `(gP:gpsd_lf^2^2) IN
      group_carrier(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)))`
    THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                     DIMINDEX_2] THEN MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(a:gpsd_ad) IN ring_carrier(adele_ring (k:A ring))`
   ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_SWAP_CONJ_MAT2; RING_0; RING_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GPSD_EMBED_HOMOMORPHISM) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(BETA_RULE(REWRITE_RULE[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]
      (MATCH_MP GROUP_HOMOMORPHISM_MUL th))) THEN
    MP_TAC(BETA_RULE(REWRITE_RULE
     [group_homomorphism; SUBSET; FORALL_IN_IMAGE] th))) THEN
  DISCH_THEN(MP_TAC o SPEC `jl:gpsd_lf^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     :(gpsd_lf^2^2)group`;
    `jl:gpsd_lf^2^2`; `gP:gpsd_lf^2^2`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv (adele_ring (k:A ring)) (a:gpsd_ad)`;
    `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (jl:gpsd_lf^2^2))`;
    `finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) P (jl:gpsd_lf^2^2))`] THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_LINV; RING_MATRIX_INV_MAT2_DIAG] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
     (finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) P (jl:gpsd_lf^2^2))) /\
    ring_matrix (adele_ring k)
     (ring_mat2 (a:gpsd_ad) (ring_0 (adele_ring k)) (ring_0 (adele_ring k))
                (ring_1 (adele_ring k))) /\
    ring_matrix (adele_ring k)
     (ring_matrix_scalar (adele_ring k)
       (ring_inv (adele_ring k) (a:gpsd_ad)):gpsd_ad^2^2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `finite_gl_embedding (k:A ring)
         (local_gl_embedding (ring_of_integers k) P (jl:gpsd_lf^2^2)) IN
        group_carrier (general_linear_group (adele_ring k))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      UNDISCH_TAC
       `hecke_generator (k:A ring) P IN
        group_carrier (general_linear_group (adele_ring k))` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      MATCH_MP_TAC RING_MATRIX_SCALAR THEN ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl) o
    check (fun th -> free_in `ring_1 (adele_ring (k:A ring))` (concl th) &&
                     free_in `jl:gpsd_lf^2^2` (concl th))) THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring (k:A ring))
      (ring_inv (adele_ring k) (a:gpsd_ad)):gpsd_ad^2^2 =
    ring_mat2 (ring_inv (adele_ring k) a) (ring_0 (adele_ring k))
              (ring_0 (adele_ring k)) (ring_inv (adele_ring k) a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2;
             ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_INV; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
               RING_ADD_LZERO; RING_MUL_LINV; RING_INV; RING_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Products in adelic GL2, the members in terms of their four properties,    *)
(* and the right translate of a member by any element of the group (the      *)
(* tree has this for determinants of norm one only; the square               *)
(* integrability for all y is the first part of                              *)
(* RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION).           *)
(* ------------------------------------------------------------------------- *)

let GPSD_GL_MUL = prove
 (`!(k:A ring) (x:gpsd_ad^2^2) y.
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k) x y IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `x:gpsd_ad^2^2`; `y:gpsd_ad^2^2`] GROUP_MUL) THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let GPSD_GL_MUL_ASSOC = prove
 (`!(k:A ring) (x:gpsd_ad^2^2) y y'.
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        y' IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) x y) y' =
            ring_matrix_mul (adele_ring k) x
              (ring_matrix_mul (adele_ring k) y y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `x:gpsd_ad^2^2`; `y:gpsd_ad^2^2`; `y':gpsd_ad^2^2`] GROUP_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let GPSD_GL_INV = prove
 (`!(k:A ring) (x:gpsd_ad^2^2).
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_inv (adele_ring k) x IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `x:gpsd_ad^2^2`] GROUP_INV) THEN
  ASM_REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let GPSD_CONT_MEMBERS = prove
 (`!(k:A ring) s0 xc (u:gpsd_ad^2^2->complex).
        u IN cbd_cont_members k s0 xc <=>
        is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc u /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) u /\
        u IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0) (&2) /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
             ==> u x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_cont_members; cont_member_submodule; member_submodule;
              IN_ELIM_THM; automorphic_function; is_ls_xi_function] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let GPSD_RIGHT_TRANSLATE_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc md u y.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        u IN cbd_cont_members k s0 xc /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> right_translate k y u IN cbd_cont_members k s0 xc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GPSD_CONT_MEMBERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `u:gpsd_ad^2^2->complex`;
    `u:gpsd_ad^2^2->complex`; `y:gpsd_ad^2^2`]
    RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `is_slab_fundamental_domain (k:A ring) alpha beta s0` THEN
    UNDISCH_TAC `hecke_character (k:A ring) xc` THEN
    SIMP_TAC[is_slab_fundamental_domain; hecke_character];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`; `md:real`]
   SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `is_ls_xi_function (k:A ring) {x | ring_unit (adele_ring k) x} xc u` THEN
    REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY; GPSD_GL_MUL; GPSD_GLOBAL_POINTS_IN_GL;
                 GPSD_GL_MUL_ASSOC; IN_GENERAL_LINEAR_GROUP_SCALAR];
    MATCH_MP_TAC CONTINUOUS_RIGHT_TRANSLATE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_LP_EQ_ON THEN
    EXISTS_TAC
     `\x:gpsd_ad^2^2.
        (u:gpsd_ad^2^2->complex) (ring_matrix_mul (adele_ring (k:A ring)) x y)`
    THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RIGHT_TRANSLATE_APPLY THEN
    UNDISCH_TAC
     `(s0:gpsd_ad^2^2->bool) SUBSET
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SIMP_TAC[right_translate]]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint relation of right translation for the pairing of the weighted *)
(* measure, and the congruence of its integrals on the group.                *)
(* ------------------------------------------------------------------------- *)

let GPSD_PAIRING_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md u v y.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) * v(ring_matrix_mul (adele_ring k) x y)) =
            Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow md) *
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u(ring_matrix_mul (adele_ring k) x
                         (ring_matrix_inv (adele_ring k) y))) * v x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GPSD_CONT_MEMBERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `v:gpsd_ad^2^2->complex`;
    `u:gpsd_ad^2^2->complex`; `y:gpsd_ad^2^2`]
    RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `is_slab_fundamental_domain (k:A ring) alpha beta s0` THEN
    UNDISCH_TAC `hecke_character (k:A ring) xc` THEN
    SIMP_TAC[is_slab_fundamental_domain; hecke_character];
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`; `md:real`]
   GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP); COMPLEX_MUL_AC]);;

let GPSD_WEIGHTED_INTEGRAL_EQ = prove
 (`!(k:A ring) alpha beta s0 md (f:gpsd_ad^2^2->complex) f'.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> f x = f' x)
        ==> measure_integral (weighted_measure k s0 md) f =
            measure_integral (weighted_measure k s0 md) f'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`; `f:gpsd_ad^2^2->complex`;
    `f':gpsd_ad^2^2->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`; `md:real`]
   GPS_WEIGHTED_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`; `md:real`]
   SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_TAC THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `x:gpsd_ad^2^2` o
    check (is_forall o concl)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairing y |-> INT cnj(u x) * v(x y) is invariant under the level on   *)
(* both sides and transforms by the central character.                       *)
(* ------------------------------------------------------------------------- *)

let GPSD_PAIRING_RIGHT_LEVEL = prove
 (`!(k:A ring) alpha beta s0 md (lev:gpsd_ad^2^2->bool) u v y h.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> v(ring_matrix_mul (adele_ring k) x y) = v x) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        h IN group_carrier(general_linear_group(adele_ring k)) /\ h IN lev
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) *
                  v(ring_matrix_mul (adele_ring k) x
                      (ring_matrix_mul (adele_ring k) y h))) =
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) * v(ring_matrix_mul (adele_ring k) x y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM GPSD_GL_MUL_ASSOC; GPSD_GL_MUL]);;

let GPSD_PAIRING_LEFT_LEVEL = prove
 (`!(k:A ring) alpha beta s0 xc md s lev u v y h.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> u(ring_matrix_mul (adele_ring k) x y) = u x) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\ h IN lev
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) *
                  v(ring_matrix_mul (adele_ring k) x
                      (ring_matrix_mul (adele_ring k) h y))) =
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) * v(ring_matrix_mul (adele_ring k) x y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    ring_matrix_inv (adele_ring k) h IN lev`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[subgroup_of; SUBSET;
                el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `v:gpsd_ad^2^2->complex`;
    `y:gpsd_ad^2^2`] GPSD_RIGHT_TRANSLATE_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `u:gpsd_ad^2^2->complex`;
    `right_translate (k:A ring) y (v:gpsd_ad^2^2->complex)`;
    `h:gpsd_ad^2^2`] GPSD_PAIRING_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
    `h:gpsd_ad^2^2`] GPSD_LEVEL_DET_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RPOW_ONE; COMPLEX_MUL_LID] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (weighted_measure (k:A ring) s0 md)
     (\x. cnj((u:gpsd_ad^2^2->complex) x) *
          right_translate k y (v:gpsd_ad^2^2->complex)
            (ring_matrix_mul (adele_ring k) x h))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY; GPSD_GL_MUL; GPSD_GL_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY]);;

let GPSD_PAIRING_CENTRAL = prove
 (`!(k:A ring) alpha beta s0 xc md u v y z.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        v IN cbd_cont_members k s0 xc /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (adele_ring k) z
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) *
                  v(ring_matrix_mul (adele_ring k) x
                      (ring_matrix_mul (adele_ring k)
                        (ring_matrix_scalar (adele_ring k) z) y))) =
            xc z *
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) * v(ring_matrix_mul (adele_ring k) x y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GPSD_CONT_MEMBERS] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring (k:A ring)) (z:gpsd_ad):gpsd_ad^2^2 IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:gpsd_ad^2^2)
      (ring_matrix_scalar (adele_ring k) z) =
    ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adele_ring (k:A ring)`; `z:gpsd_ad`; `x:gpsd_ad^2^2`]
      RING_MATRIX_MUL_SCALAR) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      UNDISCH_TAC
       `(x:gpsd_ad^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:gpsd_ad^2^2)
      (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                       (y:gpsd_ad^2^2)) =
    ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
      (ring_matrix_mul (adele_ring k) x y)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GSYM GPSD_GL_MUL_ASSOC]; ALL_TAC] THEN
  UNDISCH_TAC
   `is_ls_xi_function (k:A ring) {x | ring_unit (adele_ring k) x} xc v` THEN
  REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`z:gpsd_ad`;
    `ring_matrix_mul (adele_ring (k:A ring)) (x:gpsd_ad^2^2)
                     (y:gpsd_ad^2^2)`] o
   CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator of a system of representatives in the group maps the   *)
(* members to members.                                                       *)
(* ------------------------------------------------------------------------- *)

let GPSD_HECKE_SUM_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc md (reps:num->gpsd_ad^2^2) u.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        u IN cbd_cont_members k s0 xc
        ==> !n. (!i. i <= n
                     ==> reps i IN
                         group_carrier(general_linear_group(adele_ring k)))
                ==> (\x. if x IN
                            group_carrier(general_linear_group(adele_ring k))
                         then vsum (0..n)
                               (\i. u(ring_matrix_mul (adele_ring k) x
                                        (reps i)))
                         else Cx(&0)) IN cbd_cont_members k s0 xc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE; VSUM_SING_NUMSEG; FORALL_UNWIND_THM2] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM right_translate] THEN
    MATCH_MP_TAC GPSD_RIGHT_TRANSLATE_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `(\x. if x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then vsum (0..n)
               (\i. (u:gpsd_ad^2^2->complex)
                      (ring_matrix_mul (adele_ring k) x
                        ((reps:num->gpsd_ad^2^2) i))) +
              u(ring_matrix_mul (adele_ring k) x (reps(SUC n)))
         else Cx(&0)) =
    (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
          then vsum (0..n)
                (\i. u(ring_matrix_mul (adele_ring k) x (reps i)))
          else Cx(&0)) +
         right_translate k (reps(SUC n)) u x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; right_translate] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\x. if x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then vsum (0..n)
               (\i. (u:gpsd_ad^2^2->complex)
                      (ring_matrix_mul (adele_ring k) x
                        ((reps:num->gpsd_ad^2^2) i)))
         else Cx(&0)`;
    `right_translate (k:A ring) ((reps:num->gpsd_ad^2^2)(SUC n))
                     (u:gpsd_ad^2^2->complex)`] o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC GPSD_RIGHT_TRANSLATE_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let GPSD_HECKE_OP_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc md pr reps u.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        u IN cbd_cont_members k s0 xc /\
        (!i. i IN 0..ideal_norm (ring_of_integers k) pr
             ==> reps i IN group_carrier(general_linear_group(adele_ring k)))
        ==> cbd_hecke_op k pr reps u IN cbd_cont_members k s0 xc`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_hecke_op] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `reps:num->gpsd_ad^2^2`;
    `u:gpsd_ad^2^2->complex`] GPSD_HECKE_SUM_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG; LE_0]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator of a coset system of the level keeps the invariance    *)
(* under the level (left multiplication by the level permutes the cosets).   *)
(* ------------------------------------------------------------------------- *)

let GPSD_HECKE_OP_INVARIANT = prove
 (`!(k:A ring) (lev:gpsd_ad^2^2->bool) y0 pr reps u.
        lev subgroup_of general_linear_group(adele_ring k) /\
        y0 IN group_carrier(general_linear_group(adele_ring k)) /\
        hecke_coset_system (general_linear_group(adele_ring k)) lev y0
          (0..ideal_norm (ring_of_integers k) pr) reps /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> u(ring_matrix_mul (adele_ring k) x y) = u x)
        ==> !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN lev
                  ==> cbd_hecke_op k pr reps u
                        (ring_matrix_mul (adele_ring k) x y) =
                      cbd_hecke_op k pr reps u x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(y:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[cbd_hecke_op; GPSD_GL_MUL] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `lev:gpsd_ad^2^2->bool`; `y0:gpsd_ad^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
    `reps:num->gpsd_ad^2^2`] HECKE_COSET_SYSTEM_REPS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `lev:gpsd_ad^2^2->bool`; `y0:gpsd_ad^2^2`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
    `reps:num->gpsd_ad^2^2`; `y:gpsd_ad^2^2`]
    HECKE_COSET_SYSTEM_EXISTS_BIJECTION_MUL_EQ) THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\j. (u:gpsd_ad^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring)) x
             ((reps:num->gpsd_ad^2^2) j))`;
    `p:num->num`; `0..ideal_norm (ring_of_integers (k:A ring)) pr`]
    VSUM_BIJECTION) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `BIJ (p:num->num) (0..ideal_norm (ring_of_integers (k:A ring)) pr)
          (0..ideal_norm (ring_of_integers k) pr)` THEN
    REWRITE_TAC[BIJ; INJ; SURJ; EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(p:num->num) i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `BIJ (p:num->num) (0..ideal_norm (ring_of_integers (k:A ring)) pr)
          (0..ideal_norm (ring_of_integers k) pr)` THEN
    REWRITE_TAC[BIJ; INJ] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:gpsd_ad^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(h:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GPSD_GL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[GSYM GPSD_GL_MUL_ASSOC; GPSD_GL_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The pairings with the Hecke operator as sums over the representatives.    *)
(* ------------------------------------------------------------------------- *)

let GPSD_PAIRING_VSUM = prove
 (`!(k:A ring) alpha beta s0 xc md n
    (fu:num->gpsd_ad^2^2->complex) (fv:num->gpsd_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        (!i. i IN 0..n
             ==> fu i IN cbd_cont_members k s0 xc /\
                 fv i IN cbd_cont_members k s0 xc)
        ==> measure_integral (weighted_measure k s0 md)
             (\x. vsum (0..n) (\i. cnj(fu i x) * fv i x)) =
            vsum (0..n)
             (\i. measure_integral (weighted_measure k s0 md)
                    (\x. cnj(fu i x) * fv i x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`;
    `\i x. cnj((fu:num->gpsd_ad^2^2->complex) i x) *
           (fv:num->gpsd_ad^2^2->complex) i x`;
    `0..n`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`;
    `(fu:num->gpsd_ad^2^2->complex) i`;
    `(fv:num->gpsd_ad^2^2->complex) i`] MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]);;

let GPSD_HECKE_PAIRING_SUM = prove
 (`!(k:A ring) alpha beta s0 xc md pr reps u v.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        (!i. i IN 0..ideal_norm (ring_of_integers k) pr
             ==> reps i IN group_carrier(general_linear_group(adele_ring k)))
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) * cbd_hecke_op k pr reps v x) =
            vsum (0..ideal_norm (ring_of_integers k) pr)
             (\i. measure_integral (weighted_measure k s0 md)
                   (\x. cnj(u x) *
                        v(ring_matrix_mul (adele_ring k) x (reps i)))) /\
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(cbd_hecke_op k pr reps u x) * v x) =
            vsum (0..ideal_norm (ring_of_integers k) pr)
             (\i. measure_integral (weighted_measure k s0 md)
                   (\x. cnj(u(ring_matrix_mul (adele_ring k) x (reps i))) *
                        v x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN 0..ideal_norm (ring_of_integers (k:A ring)) pr
        ==> right_translate k ((reps:num->gpsd_ad^2^2) i)
              (u:gpsd_ad^2^2->complex) IN cbd_cont_members k s0 xc /\
            right_translate k (reps i) (v:gpsd_ad^2^2->complex) IN
            cbd_cont_members k s0 xc`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC GPSD_RIGHT_TRANSLATE_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
      `xc:gpsd_ad->complex`; `md:real`;
      `ideal_norm (ring_of_integers (k:A ring)) pr`;
      `\i:num. (u:gpsd_ad^2^2->complex)`;
      `\i. right_translate (k:A ring) ((reps:num->gpsd_ad^2^2) i)
                           (v:gpsd_ad^2^2->complex)`] GPSD_PAIRING_VSUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral (weighted_measure (k:A ring) s0 md)
       (\x. vsum (0..ideal_norm (ring_of_integers k) pr)
             (\i. cnj((u:gpsd_ad^2^2->complex) x) *
                  right_translate k ((reps:num->gpsd_ad^2^2) i)
                                  (v:gpsd_ad^2^2->complex) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[cbd_hecke_op; RIGHT_TRANSLATE_APPLY; VSUM_COMPLEX_LMUL;
                   FINITE_NUMSEG];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY]];
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
      `xc:gpsd_ad->complex`; `md:real`;
      `ideal_norm (ring_of_integers (k:A ring)) pr`;
      `\i. right_translate (k:A ring) ((reps:num->gpsd_ad^2^2) i)
                           (u:gpsd_ad^2^2->complex)`;
      `\i:num. (v:gpsd_ad^2^2->complex)`] GPSD_PAIRING_VSUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral (weighted_measure (k:A ring) s0 md)
       (\x. vsum (0..ideal_norm (ring_of_integers k) pr)
             (\i. cnj(right_translate k ((reps:num->gpsd_ad^2^2) i)
                                      (u:gpsd_ad^2^2->complex) x) *
                  (v:gpsd_ad^2^2->complex) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[cbd_hecke_op; RIGHT_TRANSLATE_APPLY; CNJ_VSUM;
                   VSUM_COMPLEX_RMUL; FINITE_NUMSEG];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RIGHT_TRANSLATE_APPLY]]]);;

(* ------------------------------------------------------------------------- *)
(* Small facts for the assembly: the character at an inverse, the norm of    *)
(* the determinant of an inverse, and the pairing on a double coset of the   *)
(* level.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GPSD_CHARACTER_INV = prove
 (`!(k:A ring) xc (z:gpsd_ad) a.
        hecke_character k xc /\
        ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) a /\
        ring_mul (adele_ring k) z a = ring_1 (adele_ring k)
        ==> xc z = inv(xc a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> LABEL_TAC "nz" (CONJUNCT1 th) THEN
              LABEL_TAC "mul" (CONJUNCT1(CONJUNCT2 th)))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(xc:gpsd_ad->complex)(ring_1(adele_ring (k:A ring))) = Cx(&1)`
  ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL
     [`ring_1(adele_ring (k:A ring))`; `ring_1(adele_ring (k:A ring))`]) THEN
    USE_THEN "nz" (MP_TAC o SPEC `ring_1(adele_ring (k:A ring))`) THEN
    SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL [`z:gpsd_ad`; `a:gpsd_ad`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let GPSD_IDELE_NORM_DET_INV = prove
 (`!(k:A ring) (y:gpsd_ad^2^2).
        number_field k /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> idele_norm k (ring_matrix_det (adele_ring k)
                           (ring_matrix_inv (adele_ring k) y)) =
            inv(idele_norm k (ring_matrix_det (adele_ring k) y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_matrix_inv (adele_ring (k:A ring)) (y:gpsd_ad^2^2)`;
    `y:gpsd_ad^2^2`] IDELE_NORM_DET_RING_MATRIX_MUL) THEN
  ASM_SIMP_TAC[GPSD_GL_INV] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `y:gpsd_ad^2^2`] GROUP_MUL_LINV) THEN
  ASM_REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP);
                  el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[IDELE_NORM_DET_GROUP_ID] THEN
  CONV_TAC REAL_FIELD);;

let GPSD_PAIRING_DOUBLE_COSET = prove
 (`!(k:A ring) alpha beta s0 xc md s lev u v y h h'.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> u(ring_matrix_mul (adele_ring k) x y) = u x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> v(ring_matrix_mul (adele_ring k) x y) = v x) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        h IN lev /\ h' IN lev
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) *
                  v(ring_matrix_mul (adele_ring k) x
                      (ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k) h y) h'))) =
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) * v(ring_matrix_mul (adele_ring k) x y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (h':gpsd_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`; `md:real`;
    `lev:gpsd_ad^2^2->bool`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring)) (h:gpsd_ad^2^2)
                     (y:gpsd_ad^2^2)`;
    `h':gpsd_ad^2^2`] GPSD_PAIRING_RIGHT_LEVEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GPSD_PAIRING_LEFT_LEVEL THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `xc:gpsd_ad->complex`; `s:(A->bool)->bool`;
    `lev:gpsd_ad^2^2->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairing at the inverse of the Hecke generator.                        *)
(* ------------------------------------------------------------------------- *)

let GPSD_PAIRING_GENERATOR_INV = prove
 (`!(k:A ring) alpha beta s0 xc md s lev pr u v.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        ~(pr IN s) /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> u(ring_matrix_mul (adele_ring k) x y) = u x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> v(ring_matrix_mul (adele_ring k) x y) = v x)
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) *
                  v(ring_matrix_mul (adele_ring k) x
                      (ring_matrix_inv (adele_ring k)
                        (hecke_generator k pr)))) =
            inv(xc(ring_matrix_det (adele_ring k) (hecke_generator k pr))) *
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) *
                  v(ring_matrix_mul (adele_ring k) x (hecke_generator k pr)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_generator (k:A ring) pr IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_matrix_det (adele_ring k) (hecke_generator k pr))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_generator (k:A ring) pr IN
      group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`; `pr:A->bool`]
   GPSD_HECKE_GENERATOR_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:gpsd_ad` (X_CHOOSE_THEN `h:gpsd_ad^2^2`
   (X_CHOOSE_THEN `h':gpsd_ad^2^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(h:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (h':gpsd_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring (k:A ring)) (z:gpsd_ad):gpsd_ad^2^2 IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`; `md:real`;
    `lev:gpsd_ad^2^2->bool`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_scalar (adele_ring k) (z:gpsd_ad)) (h:gpsd_ad^2^2))
      (hecke_generator k pr)`;
    `h':gpsd_ad^2^2`] GPSD_PAIRING_RIGHT_LEVEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_scalar (adele_ring k) (z:gpsd_ad)) (h:gpsd_ad^2^2))
      (hecke_generator k pr) =
    ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
      (ring_matrix_mul (adele_ring k) h (hecke_generator k pr))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL_ASSOC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`;
    `ring_matrix_mul (adele_ring (k:A ring)) (h:gpsd_ad^2^2)
                     (hecke_generator k pr)`;
    `z:gpsd_ad`] GPSD_PAIRING_CENTRAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `s:(A->bool)->bool`;
    `lev:gpsd_ad^2^2->bool`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`; `hecke_generator (k:A ring) pr`;
    `h:gpsd_ad^2^2`] GPSD_PAIRING_LEFT_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC GPSD_CHARACTER_INV THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two pairings at a representative r = (h gen) h' of the double coset   *)
(* of the Hecke generator.                                                   *)
(* ------------------------------------------------------------------------- *)

let GPSD_GL_INV_MUL = prove
 (`!(k:A ring) (x:gpsd_ad^2^2) y.
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_inv (adele_ring k)
              (ring_matrix_mul (adele_ring k) x y) =
            ring_matrix_mul (adele_ring k)
              (ring_matrix_inv (adele_ring k) y)
              (ring_matrix_inv (adele_ring k) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `x:gpsd_ad^2^2`; `y:gpsd_ad^2^2`] GROUP_INV_MUL) THEN
  ASM_REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP);
                  el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let GPSD_GL_INV_INV = prove
 (`!(k:A ring) (x:gpsd_ad^2^2).
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_inv (adele_ring k)
              (ring_matrix_inv (adele_ring k) x) = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `x:gpsd_ad^2^2`] GROUP_INV_INV) THEN
  ASM_REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let GPSD_PAIRING_REPRESENTATIVE = prove
 (`!(k:A ring) alpha beta s0 xc md s lev pr u v h h'.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        ~(pr IN s) /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> u(ring_matrix_mul (adele_ring k) x y) = u x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> v(ring_matrix_mul (adele_ring k) x y) = v x) /\
        h IN lev /\ h' IN lev
        ==> measure_integral (weighted_measure k s0 md)
             (\x. cnj(u(ring_matrix_mul (adele_ring k) x
                         (ring_matrix_mul (adele_ring k)
                           (ring_matrix_mul (adele_ring k) h
                             (hecke_generator k pr)) h'))) * v x) =
            Cx(&(ideal_norm (ring_of_integers k) pr) rpow (--md)) *
            inv(xc(ring_matrix_det (adele_ring k) (hecke_generator k pr))) *
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) *
                  v(ring_matrix_mul (adele_ring k) x
                      (ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k) h
                          (hecke_generator k pr)) h')))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_generator (k:A ring) pr IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_matrix_det (adele_ring k) (hecke_generator k pr))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_generator (k:A ring) pr IN
      group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (h':gpsd_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_inv (adele_ring k) h IN lev /\
    ring_matrix_inv (adele_ring k) h' IN lev`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN REWRITE_TAC[cbd_level] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[subgroup_of; SUBSET;
                el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_inv (adele_ring k) (h':gpsd_ad^2^2))
        (ring_matrix_inv (adele_ring k) (hecke_generator k pr)))
      (ring_matrix_inv (adele_ring k) (h:gpsd_ad^2^2)) =
    ring_matrix_inv (adele_ring k)
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k) h (hecke_generator k pr)) h')`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GPSD_GL_INV_MUL; GPSD_GL_MUL; GPSD_GL_MUL_ASSOC;
                 GPSD_GL_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring)
     (ring_matrix_det (adele_ring k)
       (ring_matrix_mul (adele_ring k)
         (ring_matrix_mul (adele_ring k) (h:gpsd_ad^2^2)
           (hecke_generator k pr)) (h':gpsd_ad^2^2))) =
    inv(&(ideal_norm (ring_of_integers k) pr))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL; GPSD_GL_MUL;
                 GPSD_HECKE_GENERATOR_DET_NORM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
      `h:gpsd_ad^2^2`] GPSD_LEVEL_DET_NORM) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
      `h':gpsd_ad^2^2`] GPSD_LEVEL_DET_NORM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (h:gpsd_ad^2^2)
        (hecke_generator k pr)) (h':gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GPSD_GL_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr) rpow md) = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC RPOW_POS_LT THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k pr)`]
     IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[GPSD_HECKE_GENERATOR_DET_NORM; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `s:(A->bool)->bool`;
    `lev:gpsd_ad^2^2->bool`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`; `hecke_generator (k:A ring) pr`;
    `h:gpsd_ad^2^2`; `h':gpsd_ad^2^2`] GPSD_PAIRING_DOUBLE_COSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `s:(A->bool)->bool`;
    `lev:gpsd_ad^2^2->bool`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`;
    `ring_matrix_inv (adele_ring (k:A ring)) (hecke_generator k pr)`;
    `ring_matrix_inv (adele_ring (k:A ring)) (h':gpsd_ad^2^2)`;
    `ring_matrix_inv (adele_ring (k:A ring)) (h:gpsd_ad^2^2)`]
    GPSD_PAIRING_DOUBLE_COSET) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GPSD_GL_INV]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `s:(A->bool)->bool`;
    `lev:gpsd_ad^2^2->bool`; `pr:A->bool`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`] GPSD_PAIRING_GENERATOR_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`;
    `ring_matrix_inv (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k) (h:gpsd_ad^2^2)
          (hecke_generator k pr)) (h':gpsd_ad^2^2))`]
    GPSD_PAIRING_ADJOINT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GPSD_GL_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GPSD_GL_INV_INV; GPSD_IDELE_NORM_DET_INV; REAL_INV_INV] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RPOW_NEG; CX_INV] THEN
  UNDISCH_TAC
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr) rpow md) =
      Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* GPS_HECKE_ADJOINT: the Hecke operator of a coset system of the level at   *)
(* a prime outside s keeps the invariant members, and its adjoint for the    *)
(* pairing of the weighted measure is itself up to the factor                *)
(* N(pr)^(-md) * inv(xc(det gen)).                                           *)
(* ------------------------------------------------------------------------- *)

let GPS_HECKE_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md s lev pr reps u v.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        ~(pr IN s) /\
        hecke_coset_system (general_linear_group(adele_ring k)) lev
          (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr)
          reps /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> u(ring_matrix_mul (adele_ring k) x y) = u x) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> v(ring_matrix_mul (adele_ring k) x y) = v x)
        ==> cbd_hecke_op k pr reps u IN cbd_cont_members k s0 xc /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN lev
                   ==> cbd_hecke_op k pr reps u
                         (ring_matrix_mul (adele_ring k) x y) =
                       cbd_hecke_op k pr reps u x) /\
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(cbd_hecke_op k pr reps u x) * v x) =
            Cx(&(ideal_norm (ring_of_integers k) pr) rpow (--md)) *
            inv(xc(ring_matrix_det (adele_ring k) (hecke_generator k pr))) *
            measure_integral (weighted_measure k s0 md)
             (\x. cnj(u x) * cbd_hecke_op k pr reps v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(lev:gpsd_ad^2^2->bool) subgroup_of
    general_linear_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_generator (k:A ring) pr IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `lev:gpsd_ad^2^2->bool`; `hecke_generator (k:A ring) pr`;
    `0..ideal_norm (ring_of_integers (k:A ring)) pr`;
    `reps:num->gpsd_ad^2^2`] HECKE_COSET_SYSTEM_REPS_IN_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPSD_HECKE_OP_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GPSD_HECKE_OP_INVARIANT THEN
    EXISTS_TAC `hecke_generator (k:A ring) pr` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `pr:A->bool`;
    `reps:num->gpsd_ad^2^2`; `u:gpsd_ad^2^2->complex`;
    `v:gpsd_ad^2^2->complex`] GPSD_HECKE_PAIRING_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?h h'. h IN lev /\ h' IN lev /\
           (reps:num->gpsd_ad^2^2) i =
           ring_matrix_mul (adele_ring (k:A ring))
            (ring_matrix_mul (adele_ring k) h (hecke_generator k pr)) h'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_coset_system (general_linear_group(adele_ring (k:A ring))) lev
        (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr)
        (reps:num->gpsd_ad^2^2)` THEN
    REWRITE_TAC[hecke_coset_system] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC GPSD_PAIRING_REPRESENTATIVE THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`]
  THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The Hecke eigenvalues of a nonzero class space.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What a form of a class space is, in the terms of this file: a member,     *)
(* invariant under the level, an eigenvector of the Hecke operator of some   *)
(* coset system at every prime outside s, with the central eigenvalue.       *)
(* ------------------------------------------------------------------------- *)

let GPSD_CLASS_FACTS = prove
 (`!(k:A ring) s0 xc U s chis N a b chw chf f.
        f IN cbd_class_space k s0 xc U s chis ((N,a,b),chw,chf)
        ==> f IN cbd_cont_members k s0 xc /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN U
                   ==> f(ring_matrix_mul (adele_ring k) x y) = f x) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(P IN s)
                 ==> ?reps. hecke_coset_system
                              (general_linear_group(adele_ring k)) U
                              (hecke_generator k P)
                              (0..ideal_norm (ring_of_integers k) P) reps /\
                            cbd_hecke_op k P reps f = (\x. a P * f x)) /\
            (!P y. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(P IN s) /\
                   y IN group_carrier(general_linear_group(adele_ring k))
                   ==> f(ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k)
                            (ring_matrix_det (adele_ring k)
                              (hecke_generator k P))) y) =
                       inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
                       b P * f y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[production_pins_of; isotypic_cusp_form_at; adelic_cusp_form;
              automorphic_function] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GPSD_CONT_MEMBERS; is_ls_xi_function] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
    try is_exists(rand(snd(dest_forall(concl th))))
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `reps:num->gpsd_ad^2^2` THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[hecke_coset_system] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_hecke_op; FUN_EQ_THM] THEN X_GEN_TAC `x:gpsd_ad^2^2` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The L2 norm of a member for the weighted measure: its square is the real  *)
(* part of the pairing of the member with itself, and it is positive for a   *)
(* nonzero member.                                                           *)
(* ------------------------------------------------------------------------- *)

let GPSD_MEMBER_NORM = prove
 (`!(k:A ring) alpha beta s0 xc md f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        f IN cbd_cont_members k s0 xc
        ==> f IN measure_lp (weighted_measure k s0 md) (&2) /\
            &0 <= measure_lnorm (weighted_measure k s0 md) (&2) f /\
            Re(measure_integral (weighted_measure k s0 md)
                 (\x. cnj(f x) * f x)) =
            measure_lnorm (weighted_measure k s0 md) (&2) f pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:gpsd_ad^2^2->complex) IN
    measure_lp (weighted_measure (k:A ring) s0 md) (&2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
      `xc:gpsd_ad->complex`; `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_LNORM_2_POS_LE] THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`; `f:gpsd_ad^2^2->complex`;
    `f:gpsd_ad^2^2->complex`] MEASURE_LP_2_CNJ_MUL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`; `f:gpsd_ad^2^2->complex`]
   MEASURE_LNORM_2_SQRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[SQRT_POW_2] THEN REWRITE_TAC[NORM_POW_2]);;

let GPSD_MEMBER_NORM_POS = prove
 (`!(k:A ring) alpha beta s0 xc md f.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\
        f IN cbd_cont_members k s0 xc /\ ~(f = (\x. Cx(&0)))
        ==> &0 < measure_lnorm (weighted_measure k s0 md) (&2) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`]
   GPSD_MEMBER_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_LT_LE] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`; `f:gpsd_ad^2^2->complex`]
   MEASURE_LNORM_2_EQ_0_AE) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`]
   GPSD_CXI_DEFINITE_AE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The L2 norm of a right translate of a member.                             *)
(* ------------------------------------------------------------------------- *)

let GPSD_GL_MUL_INV_CANCEL = prove
 (`!(k:A ring) (x:gpsd_ad^2^2) r.
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        r IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k) x
                (ring_matrix_inv (adele_ring k) r)) r = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(gpsd_ad^2^2)group`;
    `x:gpsd_ad^2^2`;
    `group_inv (general_linear_group(adele_ring (k:A ring)))
               (r:gpsd_ad^2^2)`;
    `r:gpsd_ad^2^2`] GROUP_MUL_ASSOC) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RID] THEN
  REWRITE_TAC[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP);
              el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let GPSD_TRANSLATE_LNORM = prove
 (`!(k:A ring) alpha beta s0 xc md f r.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        f IN cbd_cont_members k s0 xc /\
        r IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_lnorm (weighted_measure k s0 md) (&2)
              (right_translate k r f) =
            idele_norm k (ring_matrix_det (adele_ring k) r) rpow (md / &2) *
            measure_lnorm (weighted_measure k s0 md) (&2) f`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `fr = right_translate (k:A ring) r (f:gpsd_ad^2^2->complex)` THEN
  SUBGOAL_THEN `(fr:gpsd_ad^2^2->complex) IN cbd_cont_members (k:A ring) s0 xc`
  ASSUME_TAC THENL
   [EXPAND_TAC "fr" THEN MATCH_MP_TAC GPSD_RIGHT_TRANSLATE_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        ==> (fr:gpsd_ad^2^2->complex) x =
            (f:gpsd_ad^2^2->complex)
              (ring_matrix_mul (adele_ring k) x (r:gpsd_ad^2^2))`
  ASSUME_TAC THENL
   [EXPAND_TAC "fr" THEN SIMP_TAC[RIGHT_TRANSLATE_APPLY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (r:gpsd_ad^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(r:gpsd_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `fr:gpsd_ad^2^2->complex`;
    `f:gpsd_ad^2^2->complex`; `r:gpsd_ad^2^2`] GPSD_PAIRING_ADJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (weighted_measure (k:A ring) s0 md)
     (\x. cnj((fr:gpsd_ad^2^2->complex) x) *
          (f:gpsd_ad^2^2->complex)
            (ring_matrix_mul (adele_ring k) x (r:gpsd_ad^2^2))) =
    measure_integral (weighted_measure k s0 md) (\x. cnj(fr x) * fr x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (weighted_measure (k:A ring) s0 md)
     (\x. cnj((fr:gpsd_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) x
                 (ring_matrix_inv (adele_ring k) (r:gpsd_ad^2^2)))) *
          (f:gpsd_ad^2^2->complex) x) =
    measure_integral (weighted_measure k s0 md) (\x. cnj(f x) * f x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_SIMP_TAC[GPSD_GL_MUL; GPSD_GL_INV; GPSD_GL_MUL_INV_CANCEL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_MUL_CX] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`]
   GPSD_MEMBER_NORM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `fr:gpsd_ad^2^2->complex`]
   GPSD_MEMBER_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `2` THEN
  ASM_SIMP_TAC[ARITH_EQ; REAL_POW_MUL; REAL_LE_MUL; RPOW_POS_LE;
               REAL_LT_IMP_LE] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_HALF]);;

(* ------------------------------------------------------------------------- *)
(* The L2 norm of a Hecke sum over representatives whose determinants have   *)
(* the same norm c: at most (n + 1) * c^(md/2) times the norm of the member. *)
(* ------------------------------------------------------------------------- *)

let GPSD_HECKE_SUM_LNORM = prove
 (`!(k:A ring) alpha beta s0 xc md (reps:num->gpsd_ad^2^2) f c.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        f IN cbd_cont_members k s0 xc
        ==> !n. (!i. i <= n
                     ==> reps i IN
                         group_carrier(general_linear_group(adele_ring k)) /\
                         idele_norm k
                          (ring_matrix_det (adele_ring k) (reps i)) = c)
                ==> measure_lnorm (weighted_measure k s0 md) (&2)
                     (\x. if x IN
                             group_carrier(general_linear_group(adele_ring k))
                          then vsum (0..n)
                                (\i. f(ring_matrix_mul (adele_ring k) x
                                         (reps i)))
                          else Cx(&0)) <=
                    (&n + &1) * c rpow (md / &2) *
                    measure_lnorm (weighted_measure k s0 md) (&2) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE; VSUM_SING_NUMSEG; FORALL_UNWIND_THM2] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM right_translate] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
      `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`;
      `(reps:num->gpsd_ad^2^2) 0`] GPSD_TRANSLATE_LNORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  SUBGOAL_THEN
   `(\x. if x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then vsum (0..n)
               (\i. (f:gpsd_ad^2^2->complex)
                      (ring_matrix_mul (adele_ring k) x
                        ((reps:num->gpsd_ad^2^2) i))) +
              f(ring_matrix_mul (adele_ring k) x (reps(SUC n)))
         else Cx(&0)) =
    (\x. (if x IN group_carrier(general_linear_group(adele_ring k))
          then vsum (0..n)
                (\i. f(ring_matrix_mul (adele_ring k) x (reps i)))
          else Cx(&0)) +
         right_translate k (reps(SUC n)) f x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; right_translate] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(reps:num->gpsd_ad^2^2) (SUC n) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    idele_norm k (ring_matrix_det (adele_ring k) (reps(SUC n))) = c`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> (reps:num->gpsd_ad^2^2) i IN
            group_carrier(general_linear_group(adele_ring (k:A ring))) /\
            idele_norm k (ring_matrix_det (adele_ring k) (reps i)) = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(i:num) <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`;
    `\x. if x IN group_carrier(general_linear_group(adele_ring (k:A ring)))
         then vsum (0..n)
               (\i. (f:gpsd_ad^2^2->complex)
                      (ring_matrix_mul (adele_ring k) x
                        ((reps:num->gpsd_ad^2^2) i)))
         else Cx(&0)`;
    `right_translate (k:A ring) ((reps:num->gpsd_ad^2^2)(SUC n))
                     (f:gpsd_ad^2^2->complex)`]
    MEASURE_LNORM_2_TRIANGLE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
        `xc:gpsd_ad->complex`; `md:real`; `reps:num->gpsd_ad^2^2`;
        `f:gpsd_ad^2^2->complex`] GPSD_HECKE_SUM_MEMBER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC GPSD_RIGHT_TRANSLATE_MEMBER THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`;
    `(reps:num->gpsd_ad^2^2) (SUC n)`] GPSD_TRANSLATE_LNORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!b d. a <= b + d /\ b <= (n + &1) * x /\ d = x
          ==> a <= ((n + &1) + &1) * x`) THEN
  MAP_EVERY EXISTS_TAC
   [`measure_lnorm (weighted_measure (k:A ring) s0 md) (&2)
      (\x. if x IN group_carrier(general_linear_group(adele_ring k))
           then vsum (0..n)
                 (\i. (f:gpsd_ad^2^2->complex)
                        (ring_matrix_mul (adele_ring k) x
                          ((reps:num->gpsd_ad^2^2) i)))
           else Cx(&0))`;
    `measure_lnorm (weighted_measure (k:A ring) s0 md) (&2)
      (right_translate k ((reps:num->gpsd_ad^2^2)(SUC n))
                       (f:gpsd_ad^2^2->complex))`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The representatives of a coset system of the Hecke generator lie in the   *)
(* group and their determinants have norm inv(N(pr)); powers of N(pr).       *)
(* ------------------------------------------------------------------------- *)

let GPSD_REP_DET_NORM = prove
 (`!(k:A ring) s lev pr reps.
        number_field k /\ cbd_level k s lev /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        hecke_coset_system (general_linear_group(adele_ring k)) lev
          (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr)
          reps
        ==> !i. i <= ideal_norm (ring_of_integers k) pr
                ==> reps i IN
                    group_carrier(general_linear_group(adele_ring k)) /\
                    idele_norm k
                     (ring_matrix_det (adele_ring k) (reps i)) =
                    inv(&(ideal_norm (ring_of_integers k) pr))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(lev:gpsd_ad^2^2->bool) subgroup_of
    general_linear_group(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s lev` THEN SIMP_TAC[cbd_level];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_generator (k:A ring) pr IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?h h'. h IN lev /\ h' IN lev /\
           (reps:num->gpsd_ad^2^2) i =
           ring_matrix_mul (adele_ring (k:A ring))
            (ring_matrix_mul (adele_ring k) h (hecke_generator k pr)) h'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_coset_system (general_linear_group(adele_ring (k:A ring))) lev
        (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr)
        (reps:num->gpsd_ad^2^2)` THEN
    REWRITE_TAC[hecke_coset_system] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (h':gpsd_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GPSD_GL_MUL; IDELE_NORM_DET_RING_MATRIX_MUL;
               GPSD_HECKE_GENERATOR_DET_NORM] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
    `h:gpsd_ad^2^2`] GPSD_LEVEL_DET_NORM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `lev:gpsd_ad^2^2->bool`;
    `h':gpsd_ad^2^2`] GPSD_LEVEL_DET_NORM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REAL_ARITH_TAC);;

let GPSD_RPOW_FACTS = prove
 (`!n md. &0 < n
          ==> n rpow (--md) = inv(n rpow md) /\
              n rpow (md - &1) = n rpow md * inv n /\
              n rpow (&1 - md) = n * inv(n rpow md) /\
              inv n rpow md = inv(n rpow md) /\
              inv n rpow (md / &2) = n rpow (--md / &2) /\
              &0 < n rpow md`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RPOW_POS_LT; RPOW_INV; RPOW_NEG; real_sub; RPOW_ADD;
               RPOW_POW; REAL_POW_1] THEN
  REWRITE_TAC[REAL_ARITH `--md / &2 = --(md / &2)`; RPOW_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The central eigenvalue of a nonzero member: b = N(P) * xc(det gen), and   *)
(* the norm of xc(det gen).                                                  *)
(* ------------------------------------------------------------------------- *)

let GPSD_CLASS_CENTRAL = prove
 (`!(k:A ring) alpha beta s0 xc md f P b.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        has_modulus k xc md /\
        f IN cbd_cont_members k s0 xc /\ ~(f = (\x. Cx(&0))) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (!y. y IN group_carrier(general_linear_group(adele_ring k))
             ==> f(ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k)
                      (ring_matrix_det (adele_ring k) (hecke_generator k P)))
                    y) =
                 inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b * f y)
        ==> &0 < &(ideal_norm (ring_of_integers k) P) /\
            b = Cx(&(ideal_norm (ring_of_integers k) P)) *
                xc(ring_matrix_det (adele_ring k) (hecke_generator k P)) /\
            norm(xc(ring_matrix_det (adele_ring k) (hecke_generator k P))) =
            inv(&(ideal_norm (ring_of_integers k) P)) rpow md`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GPSD_CONT_MEMBERS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `hecke_generator (k:A ring) P IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_matrix_det (adele_ring k) (hecke_generator k P))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `hecke_generator (k:A ring) P IN
      group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(ideal_norm (ring_of_integers (k:A ring)) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`]
     IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[GPSD_HECKE_GENERATOR_DET_NORM; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `has_modulus (k:A ring) xc md` THEN
    REWRITE_TAC[has_modulus] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`) THEN
    ASM_SIMP_TAC[GPSD_HECKE_GENERATOR_DET_NORM]] THEN
  UNDISCH_TAC `~((f:gpsd_ad^2^2->complex) = (\x. Cx(&0)))` THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `y0:gpsd_ad^2^2`) THEN
  SUBGOAL_THEN
   `(y0:gpsd_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:gpsd_ad^2^2->complex) y0 = Cx(&0))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~((f:gpsd_ad^2^2->complex) y0 = Cx(&0))` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y0:gpsd_ad^2^2` o check (fun th ->
    free_in `ring_matrix_scalar (adele_ring (k:A ring))
              (ring_matrix_det (adele_ring k) (hecke_generator k P))
             :gpsd_ad^2^2` (concl th))) THEN
  UNDISCH_TAC
   `is_ls_xi_function (k:A ring) {x | ring_unit (adele_ring k) x} xc f` THEN
  REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`;
    `y0:gpsd_ad^2^2`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* GPS_HECKE_REAL: the Hecke eigenvalues of a nonzero class space at a       *)
(* prime outside s: the bound of a P (triangle inequality for the L2 norm    *)
(* of the weighted measure), the norm of b P (central character) and the     *)
(* relation between a P and its conjugate (GPS_HECKE_ADJOINT on an           *)
(* eigenvector).                                                             *)
(* ------------------------------------------------------------------------- *)

let GPS_HECKE_REAL = prove
 (`!(k:A ring) alpha beta s0 xc md U s N a b chw chf P.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s U /\
     ~(cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chw,chf) SUBSET
       {(\x. Cx(&0))}) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s)
     ==> norm(a P) <=
         (&(ideal_norm (ring_of_integers k) P) + &1) *
         &(ideal_norm (ring_of_integers k) P) rpow (--md / &2) /\
         norm(b P) = &(ideal_norm (ring_of_integers k) P) rpow (&1 - md) /\
         cnj(a P) =
         Cx(&(ideal_norm (ring_of_integers k) P) rpow (md - &1)) *
         cnj(b P) * a P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `f:gpsd_ad^2^2->complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:gpsd_ad^2^2->bool`; `xc:gpsd_ad->complex`;
    `U:gpsd_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `chw:(A->real)->complex^2^2->complex`;
    `chf:(((A->complex)->complex)^2^2->complex)->complex`;
    `f:gpsd_ad^2^2->complex`] GPSD_CLASS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o SPEC `P:A->bool`)
                    (MP_TAC o SPEC `P:A->bool`)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `reps:num->gpsd_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`;
    `P:A->bool`; `(b:(A->bool)->complex) P`] GPSD_CLASS_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&(ideal_norm (ring_of_integers (k:A ring)) P)`; `md:real`]
   GPSD_RPOW_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`]
   GPSD_MEMBER_NORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `f:gpsd_ad^2^2->complex`]
   GPSD_MEMBER_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `U:gpsd_ad^2^2->bool`; `P:A->bool`;
      `reps:num->gpsd_ad^2^2`] GPSD_REP_DET_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
      `xc:gpsd_ad->complex`; `md:real`; `reps:num->gpsd_ad^2^2`;
      `f:gpsd_ad^2^2->complex`;
      `inv(&(ideal_norm (ring_of_integers (k:A ring)) P))`]
     GPSD_HECKE_SUM_LNORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ideal_norm (ring_of_integers (k:A ring)) P`) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `cbd_hecke_op (k:A ring) P reps (f:gpsd_ad^2^2->complex) =
      (\x. a P * f x)` THEN
    REWRITE_TAC[cbd_hecke_op] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`weighted_measure (k:A ring) s0 md`; `f:gpsd_ad^2^2->complex`;
      `(a:(A->bool)->complex) P`] MEASURE_LP_2_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN ASM_SIMP_TAC[REAL_LE_RMUL_EQ];
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:gpsd_ad^2^2->bool`;
    `xc:gpsd_ad->complex`; `md:real`; `s:(A->bool)->bool`;
    `U:gpsd_ad^2^2->bool`; `P:A->bool`; `reps:num->gpsd_ad^2^2`;
    `f:gpsd_ad^2^2->complex`; `f:gpsd_ad^2^2->complex`]
   GPS_HECKE_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(\x. cnj((a:(A->bool)->complex) P * (f:gpsd_ad^2^2->complex) x) * f x) =
    (\x. cnj(a P) * (cnj(f x) * f x)) /\
    (\x. cnj(f x) * a P * f x) = (\x. a P * (cnj(f x) * f x))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; CNJ_MUL] THEN CONJ_TAC THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  SUBGOAL_THEN
   `~(measure_integral (weighted_measure (k:A ring) s0 md)
        (\x. cnj((f:gpsd_ad^2^2->complex) x) * f x) = Cx(&0))`
  MP_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_REWRITE_TAC[RE_CX; REAL_POW_EQ_0; ARITH_EQ] THEN
    UNDISCH_TAC
     `&0 < measure_lnorm (weighted_measure (k:A ring) s0 md) (&2)
             (f:gpsd_ad^2^2->complex)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `(xc:gpsd_ad->complex)
      (ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P))`
   COMPLEX_MUL_CNJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P) rpow md) = Cx(&0)) /\
    ~(Cx(&(ideal_norm (ring_of_integers k) P)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[CX_MUL; CX_INV; CNJ_MUL; CNJ_CX] THEN
  CONV_TAC COMPLEX_FIELD);;

remove_type_abbrev "gpsd_ad";;
remove_type_abbrev "gpsd_fa";;
remove_type_abbrev "gpsd_lf";;
the_interface := cbd_gps_domain_saved_interface;;
type_invention_error := cbd_gps_domain_saved_tie;;
