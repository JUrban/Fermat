(* ========================================================================= *)
(* Integrals over a fundamental domain of the principal ideles against the   *)
(* idele norm. Here k is a number field,                                     *)
(* d a fundamental domain of the principal ideles in the ideles, |x| =       *)
(* idele_norm k x:                                                           *)
(* - IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_MEASURE_LOG: for a Haar measure m    *)
(*   there is C > 0 with m(d INTER {x | a <= |x| <= b}) = C * log(b / a)     *)
(*   for every such d and 0 < a <= b;                                        *)
(* - IDELE_FUNDAMENTAL_DOMAIN_CHARACTER_INTEGRAL_ZERO: for a left invariant  *)
(*   m and a character chi of the ideles, trivial on the principal ideles    *)
(*   and not 1 at some idele of norm 1, the integral over d of               *)
(*   chi(x) * g(|x|) is 0.                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/idelefundomain.ml";;
needs "FLT/haarquotient.ml";;

(* ------------------------------------------------------------------------- *)
(* For a left invariant measure m on the ideles, a fundamental domain d of   *)
(* the principal ideles and a character chi of the ideles that is trivial    *)
(* on the principal ideles and not 1 at some idele of norm 1, the integral   *)
(* over d of chi(x) * g(|x|) is 0 (no integrability hypothesis:              *)
(* measure_integral is 0 off the integrable functions); a corollary of       *)
(* IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0.                   *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_CHARACTER_INTEGRAL_ZERO = prove
 (`!(k:A ring) m d chi (g:real->complex).
        number_field k /\
        left_invariant_measure (unit_group(adele_ring k)) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
        group_homomorphism (unit_group(adele_ring k),unit_group complex_ring)
                           chi /\
        (!y. ring_unit k y ==> chi(adele_map k y) = Cx(&1)) /\
        (?z. ring_unit (adele_ring k) z /\ idele_norm k z = &1 /\
             ~(chi z = Cx(&1)))
        ==> measure_integral (restrict_measure m d)
              (\a. chi a * g(idele_norm k a)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN principal_ideles (k:A ring)
        ==> ring_unit (adele_ring k) x /\ idele_norm k x = &1 /\
            chi x = Cx(&1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of; SUBSET; UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      UNDISCH_TAC `x IN principal_ideles (k:A ring)` THEN
      REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
      ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
          ==> chi(ring_mul (adele_ring k) x y) = (chi x:complex) * chi y`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (unit_group(adele_ring (k:A ring)),
                          unit_group complex_ring) chi` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES;
                IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0 THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring (k:A ring))`; `principal_ideles (k:A ring)`] THEN
  EXISTS_TAC (mk_var("z",type_of `ring_1(adele_ring (k:A ring))`)) THEN
  ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; PRINCIPAL_IDELES_SUBGROUP;
               COUNTABLE_PRINCIPAL_IDELES] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID; REAL_MUL_RID]);;
