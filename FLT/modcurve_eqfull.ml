(* ========================================================================= *)
(* The function field of X0(n) is the full field, over Q and over C.         *)
(*                                                                           *)
(* x0_function_field k n (FLT/modcurve_x0.ml) is generated over k by         *)
(* modular_jq k and its n-th q-expansion; x0_function_field_full k n by      *)
(* modular_jq k and its d-th q-expansions for all divisors d of n. Over C    *)
(* the two fields are equal: the full field has degree gamma0_index n over   *)
(* C(j)                                                                      *)
(* (X0_FULL_DEGREE_EQ) and the minimal polynomial of the n-th expansion has  *)
(* degree at least psi(n) = gamma0_index n (X0_JQN_MINPOLY_DEG_GE_PSI). The  *)
(* case of Q follows by base change along Q -> C                             *)
(* (X0_FUNCTION_FIELD_BASE_CHANGE of FLT/modcurve_heckefinite.ml), and then  *)
(* every field k receiving a ring                                            *)
(* homomorphism from Q follows by base change again.                         *)
(* The x0d chain of X0_FULL_DEGREE_GE (FLT/modcurve_curve.ml, local lets)    *)
(* is copied here as top-level theorems under new names.                     *)
(* No new constants.                                                         *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := true;;

let modcurve_eqfull_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The x0d chain of X0_FULL_DEGREE_GE (copied).                              *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_DEGREE_GE_PHIHOM = prove
 (`ring_homomorphism (poly_ring complex_ring (:1),laurent_field complex_ring)
     (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
       complex_ring)
                  (\v:1. modular_jq complex_ring))`,
  MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
  SIMP_TAC[LAURENT_CONST; MODULAR_JQ; FIELD_COMPLEX_RING]);;

let X0_FULL_DEGREE_GE_R0SUB = prove
 (`IMAGE (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
   complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) subring_of laurent_field
           complex_ring`,
  MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `poly_ring
    complex_ring (:1)` THEN
  REWRITE_TAC[X0_FULL_DEGREE_GE_PHIHOM; CARRIER_SUBRING_OF]);;

let x0_full_degree_ge_sgops = tl (CONJUNCTS SUBFIELD_GENERATED);;

let X0_FULL_DEGREE_GE_VAN = prove
 (`!n:num. ~(n = 0)
    ==> (minimal_polynomial ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring))) IN ring_carrier (poly_ring (subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))) (:1))
      /\ monic (subfield_generated (x0_function_field_full complex_ring n)
      (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
      (ring_carrier complex_ring))) (minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring))) /\
        ring_sum (laurent_field complex_ring) (0..poly_deg (subfield_generated
          (x0_function_field_full complex_ring n) (modular_jq complex_ring
          INSERT IMAGE (laurent_const complex_ring) (ring_carrier
          complex_ring))) (minimal_polynomial ((subfield_generated
          (x0_function_field_full complex_ring n) (modular_jq complex_ring
          INSERT IMAGE (laurent_const complex_ring) (ring_carrier
          complex_ring))),(x0_function_field_full complex_ring n)) I
          (laurent_qexpand complex_ring n (modular_jq complex_ring))))
          (\i:num. ring_mul (laurent_field complex_ring) (coeff i
          (minimal_polynomial ((subfield_generated (x0_function_field_full
          complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
          complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
          complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
          complex_ring)))) (ring_pow (laurent_field complex_ring)
          (laurent_qexpand complex_ring n (modular_jq complex_ring)) i)) =
        ring_0 (laurent_field complex_ring)`,
  GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING THEN
  SUBGOAL_THEN `field (x0_function_field_full complex_ring n)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field (laurent_field complex_ring)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(laurent_qexpand complex_ring n (modular_jq complex_ring)) IN
    ring_carrier (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
    complex_ring))` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)
      THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(minimal_polynomial ((subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))),(x0_function_field_full complex_ring n)) I
    (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
    ring_carrier (poly_ring (subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_MONIC] THEN
  SUBGOAL_THEN `ring_homomorphism ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I` ASSUME_TAC THENL [ASM_SIMP_TAC[X0F_HOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. coeff i (minimal_polynomial ((subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))),(x0_function_field_full complex_ring n)) I
    (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
    ring_carrier (subfield_generated (x0_function_field_full complex_ring n)
    (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
    (ring_carrier complex_ring)))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN MATCH_MP_TAC
     RING_POLYNOMIAL_IMP_POWERSERIES THEN
    UNDISCH_TAC `(minimal_polynomial ((subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier
      complex_ring))),(x0_function_field_full complex_ring n)) I
      (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
      ring_carrier (poly_ring (subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))) (:1))` THEN
    REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))) SUBSET ring_carrier
    (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism ((subfield_generated
     (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
     IMAGE (laurent_const complex_ring) (ring_carrier
     complex_ring))),(x0_function_field_full complex_ring n)) I` THEN
     SIMP_TAC[ring_homomorphism; IMAGE_I]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. ring_mul (x0_function_field_full complex_ring n)
    (coeff i (minimal_polynomial ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
    complex_ring)))) (ring_pow (x0_function_field_full complex_ring n)
    (laurent_qexpand complex_ring n (modular_jq complex_ring)) i) IN
    ring_carrier (x0_function_field_full complex_ring n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
    UNDISCH_TAC `ring_carrier (subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))) SUBSET ring_carrier
      (x0_function_field_full complex_ring n)` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I (\v:1. (laurent_qexpand complex_ring n (modular_jq
    complex_ring))) (minimal_polynomial ((subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))),(x0_function_field_full complex_ring n)) I
    (laurent_qexpand complex_ring n (modular_jq complex_ring))) = ring_0
    (x0_function_field_full complex_ring n)` MP_TAC THENL
   [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_VANISHES]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE; I_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE([x0_function_field_full;
    RING_POW_SUBFIELD_GENERATED] @ x0_full_degree_ge_sgops)) THEN
  REWRITE_TAC([x0_function_field_full; RING_POW_SUBFIELD_GENERATED] @
    x0_full_degree_ge_sgops) THEN
  ASM_SIMP_TAC[RING_SUM_SUBFIELD_GENERATED; FINITE_NUMSEG]);;

let X0_FULL_DEGREE_GE_CIN = prove
 (`!n:num. ~(n = 0) ==> (!i:num. coeff i (minimal_polynomial
   ((subfield_generated (x0_function_field_full complex_ring n) (modular_jq
   complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
   complex_ring))),(x0_function_field_full complex_ring n)) I (laurent_qexpand
   complex_ring n (modular_jq complex_ring))) IN ring_carrier (laurent_field
   complex_ring)) /\ (laurent_qexpand complex_ring n (modular_jq
   complex_ring)) IN ring_carrier (laurent_field complex_ring)`,
  GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING THEN
  SUBGOAL_THEN `field (x0_function_field_full complex_ring n) /\ ring_carrier
    (x0_function_field_full complex_ring n) subfield_of (laurent_field
    complex_ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[X0_FULL_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (x0_function_field_full complex_ring n) SUBSET
    ring_carrier (laurent_field complex_ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_carrier (x0_function_field_full complex_ring n)
     subfield_of (laurent_field complex_ring)` THEN SIMP_TAC[subfield_of;
     subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))) SUBSET ring_carrier
    (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(x0_function_field_full complex_ring n)`; `modular_jq
     complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
     complex_ring)`] X0F_HOM) THEN ASM_SIMP_TAC[ring_homomorphism; IMAGE_I];
     ALL_TAC] THEN
  SUBGOAL_THEN `(laurent_qexpand complex_ring n (modular_jq complex_ring)) IN
    ring_carrier (x0_function_field_full complex_ring n)` ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN X_GEN_TAC `i:num` THEN
  SUBGOAL_THEN `coeff i (minimal_polynomial ((subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))),(x0_function_field_full complex_ring n)) I
    (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
    ring_carrier (subfield_generated (x0_function_field_full complex_ring n)
    (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
    (ring_carrier complex_ring)))` MP_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER THEN MATCH_MP_TAC
     RING_POLYNOMIAL_IMP_POWERSERIES THEN
    MP_TAC(CONJUNCT1(UNDISCH(SPEC `n:num` X0_FULL_DEGREE_GE_VAN))) THEN
      REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
    ASM SET_TAC[]]);;

let X0_FULL_DEGREE_GE_SUBL = prove
 (`!n (h:(((1->num)->complex)#((1->num)->complex)->bool)->bool). h subfield_of
   x0_function_field_full complex_ring n <=>
      h subfield_of laurent_field complex_ring /\ h SUBSET
        ring_carrier(x0_function_field_full complex_ring n)`,
  REWRITE_TAC[x0_function_field_full; SUBFIELD_OF_SUBFIELD_GENERATED_EQ]);;

let X0_FULL_DEGREE_GE_Q0SUB = prove
 (`{ring_div (laurent_field complex_ring) x y |
    x,y | (x:((1->num)->complex)#((1->num)->complex)->bool) IN
          IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
            (laurent_const complex_ring)
                             (\v:1. modular_jq complex_ring))
                (ring_carrier (poly_ring complex_ring (:1))) /\
          (y:((1->num)->complex)#((1->num)->complex)->bool) IN
          IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
            (laurent_const complex_ring)
                             (\v:1. modular_jq complex_ring))
                (ring_carrier (poly_ring complex_ring (:1))) /\
          ~(y = ring_0 (laurent_field complex_ring))}
   subfield_of laurent_field complex_ring`,
  MATCH_MP_TAC SUBFIELD_OF_SUBRING_QUOTIENTS THEN
      REWRITE_TAC[X0_FULL_DEGREE_GE_R0SUB] THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN DISCH_TAC
    THEN
  ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_UNIT] THEN
  MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET X0_FULL_DEGREE_GE_R0SUB) THEN
      SET_TAC[]);;

let X0_FULL_DEGREE_GE_GENS = prove
 (`(modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
   (ring_carrier complex_ring)) SUBSET IMAGE (poly_extend
   (complex_ring,laurent_field complex_ring) (laurent_const complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1)))`,
  REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC
    THENL
   [EXISTS_TAC `poly_var complex_ring (one:1)` THEN
    SIMP_TAC[POLY_EXTEND_VAR; LAURENT_CONST; MODULAR_JQ; FIELD_COMPLEX_RING;
      POLY_VAR; IN_UNIV];
    X_GEN_TAC `c:complex` THEN DISCH_TAC THEN EXISTS_TAC `poly_const
      complex_ring (c:complex):(1->num)->complex` THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST; LAURENT_CONST; FIELD_COMPLEX_RING;
      POLY_CONST]]);;

let X0_FULL_DEGREE_GE_R0Q0 = prove
 (`IMAGE (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
   complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) SUBSET {ring_div
           (laurent_field complex_ring) x y |
    x,y | (x:((1->num)->complex)#((1->num)->complex)->bool) IN IMAGE
      (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
      complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) /\
          (y:((1->num)->complex)#((1->num)->complex)->bool) IN IMAGE
            (poly_extend (complex_ring,laurent_field complex_ring)
            (laurent_const complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) /\
          ~(y = ring_0 (laurent_field complex_ring))}`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC
    `z:((1->num)->complex)#((1->num)->complex)->bool` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`z:((1->num)->complex)#((1->num)->complex)->bool`;
    `ring_1 (laurent_field complex_ring)`] THEN
  MP_TAC X0_FULL_DEGREE_GE_R0SUB THEN REWRITE_TAC[subring_of] THEN STRIP_TAC
      THEN
    ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MESON_TAC[FIELD_NONTRIVIAL; LAURENT_FIELD; FIELD_COMPLEX_RING];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_DIV_1 THEN ASM SET_TAC[]]);;

let X0_FULL_DEGREE_GE_KFRAC = prove
 (`!n. ring_carrier (subfield_generated (x0_function_field_full complex_ring
   n)
              (modular_jq complex_ring INSERT
               IMAGE (laurent_const complex_ring) (ring_carrier
                 complex_ring))) SUBSET {ring_div (laurent_field complex_ring)
                 x y |
    x,y | (x:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
      (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
      complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) /\
          (y:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
            (poly_extend (complex_ring,laurent_field complex_ring)
            (laurent_const complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) /\
          ~(y = ring_0 (laurent_field complex_ring))}`,
  GEN_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `{ring_div (laurent_field complex_ring) x y |
    x,y | (x:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
      (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
      complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) /\
          (y:(((1->num)->complex)#((1->num)->complex)->bool)) IN IMAGE
            (poly_extend (complex_ring,laurent_field complex_ring)
            (laurent_const complex_ring)
                      (\v:1. modular_jq complex_ring))
         (ring_carrier (poly_ring complex_ring (:1))) /\
          ~(y = ring_0 (laurent_field complex_ring))} INTER
            ring_carrier(x0_function_field_full complex_ring (n:num))` THEN
  REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  REWRITE_TAC[X0_FULL_DEGREE_GE_SUBL; INTER_SUBSET; SUBSET_INTER; X0F_S0_SUB]
      THEN
  SIMP_TAC[SUBFIELD_OF_INTER; X0_FULL_DEGREE_GE_Q0SUB; X0_FULL_SUBFIELD;
      FIELD_COMPLEX_RING]
    THEN
  MESON_TAC[X0_FULL_DEGREE_GE_GENS; X0_FULL_DEGREE_GE_R0Q0; SUBSET_TRANS]);;

let X0_FULL_DEGREE_GE_CDEN = prove
 (`!(r:A ring) (s:A->bool) (f:num->A) (m:num).
     field r /\ s subring_of r /\ (!i. i <= m ==> f i IN ring_carrier r) /\
     (!i. i <= m ==> ?b. b IN s /\ ~(b = ring_0 r) /\ ring_mul r b (f i) IN s)
     ==> ?d. d IN s /\ ~(d = ring_0 r) /\ !i. i <= m ==> ring_mul r d (f i) IN
       s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE; FORALL_UNWIND_THM2] THEN MESON_TAC[];
    INTRO_TAC "fr sr a1 a2" THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `(i:num) <= m ==> i <= SUC m` (* i <= m ==> i
       <= m+1 *)];
      DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
    REMOVE_THEN "a2" (MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "sr" (STRIP_ASSUME_TAC o REWRITE_RULE[subring_of]) THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r /\ (d:A) IN ring_carrier r`
      STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul r (b:A) d` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[LE] THEN STRIP_TAC THENL
       [FIRST_X_ASSUM SUBST1_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `b:A`; `d:A`] RING_MUL_SYM) THEN
          ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; LE_REFL];
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC;
                     ARITH_RULE `(i:num) <= m ==> i <= SUC m` (* i <= m ==> i
                       <= m+1 *)]]]]);;

let X0_FULL_DEGREE_GE_DEN = prove
 (`!n:num. ~(n = 0)
    ==> ?d. d IN (IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
      (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
      (ring_carrier (poly_ring complex_ring (:1)))) /\ ~(d = ring_0
      (laurent_field complex_ring)) /\
            !i:num. i <= poly_deg (subfield_generated (x0_function_field_full
              complex_ring n) (modular_jq complex_ring INSERT IMAGE
              (laurent_const complex_ring) (ring_carrier complex_ring)))
              (minimal_polynomial ((subfield_generated (x0_function_field_full
              complex_ring n) (modular_jq complex_ring INSERT IMAGE
              (laurent_const complex_ring) (ring_carrier
              complex_ring))),(x0_function_field_full complex_ring n)) I
              (laurent_qexpand complex_ring n (modular_jq complex_ring))) ==>
              ring_mul (laurent_field complex_ring) d (coeff i
              (minimal_polynomial ((subfield_generated (x0_function_field_full
              complex_ring n) (modular_jq complex_ring INSERT IMAGE
              (laurent_const complex_ring) (ring_carrier
              complex_ring))),(x0_function_field_full complex_ring n)) I
              (laurent_qexpand complex_ring n (modular_jq complex_ring)))) IN
              (IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
              (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
              (ring_carrier (poly_ring complex_ring (:1))))`,
  GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING THEN
  SUBGOAL_THEN `field (laurent_field complex_ring)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
    (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
    (ring_carrier (poly_ring complex_ring (:1)))) SUBSET ring_carrier
    (laurent_field complex_ring)` ASSUME_TAC THENL
   [MP_TAC X0_FULL_DEGREE_GE_R0SUB THEN SIMP_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. coeff i (minimal_polynomial ((subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))),(x0_function_field_full complex_ring n)) I
    (laurent_qexpand complex_ring n (modular_jq complex_ring))) IN
    ring_carrier (subfield_generated (x0_function_field_full complex_ring n)
    (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
    (ring_carrier complex_ring)))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN MATCH_MP_TAC
     RING_POLYNOMIAL_IMP_POWERSERIES THEN
    MP_TAC(CONJUNCT1(UNDISCH(SPEC `n:num` X0_FULL_DEGREE_GE_VAN))) THEN
      REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` X0_FULL_DEGREE_GE_KFRAC) THEN REWRITE_TAC[SUBSET;
      IN_ELIM_THM] THEN
    DISCH_TAC THEN
  MATCH_MP_TAC X0_FULL_DEGREE_GE_CDEN THEN
      ASM_REWRITE_TAC[X0_FULL_DEGREE_GE_R0SUB; BETA_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  (FIRST_X_ASSUM(MP_TAC o SPEC `coeff i (minimal_polynomial
    ((subfield_generated (x0_function_field_full complex_ring n) (modular_jq
    complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))),(x0_function_field_full complex_ring n)) I
    (laurent_qexpand complex_ring n (modular_jq complex_ring)))`) THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((1->num)->complex)#((1->num)->complex)->bool)`
    (X_CHOOSE_THEN `w:(((1->num)->complex)#((1->num)->complex)->bool)`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:(((1->num)->complex)#((1->num)->complex)->bool)) IN
    ring_carrier (laurent_field complex_ring) /\
    (w:(((1->num)->complex)#((1->num)->complex)->bool)) IN ring_carrier
    (laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
     ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THENL [ASM_SIMP_TAC[RING_DIV]; EXISTS_TAC
    `w:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
    ASM_SIMP_TAC[FIELD_DIV_LMUL]]);;

let X0_FULL_DEGREE_GE_PHISUM = prove
 (`!(P:(1->num)->complex) (p:num).
     P IN ring_carrier(poly_ring complex_ring (:1)) /\ poly_deg complex_ring P
       <= p
     ==> (poly_extend (complex_ring,laurent_field complex_ring) (laurent_const
       complex_ring)
                      (\v:1. modular_jq complex_ring)) P =
         ring_sum (laurent_field complex_ring) (0..p)
          (\s. ring_mul (laurent_field complex_ring) (laurent_const
            complex_ring (coeff s P))
                 (ring_pow (laurent_field complex_ring) (modular_jq
                   complex_ring) s))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE; LAURENT_CONST; MODULAR_JQ;
    FIELD_COMPLEX_RING] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN BETA_TAC THEN CONJ_TAC THENL
   [ASM_ARITH_TAC (* x <= deg P /\ deg P <= p ==> x <= p *); ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `coeff i (P:(1->num)->complex) = ring_0 complex_ring`
    SUBST1_TAC THENL
   [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    ASM_ARITH_TAC (* ~(i <= deg P) ==> deg P < i *); ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN SIMP_TAC[RING_POW; MODULAR_JQ;
    FIELD_COMPLEX_RING]);;

let X0_JQN_MINPOLY_DEG_GE_PSI = prove
 (`!n:num. ~(n = 0) ==> ~(poly_deg (subfield_generated (x0_function_field_full
   complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
   complex_ring) (ring_carrier complex_ring))) (minimal_polynomial
   ((subfield_generated (x0_function_field_full complex_ring n) (modular_jq
   complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
   complex_ring))),(x0_function_field_full complex_ring n)) I (laurent_qexpand
   complex_ring n (modular_jq complex_ring))) < dedekind_psi n)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING
    THEN
  SUBGOAL_THEN `field (laurent_field complex_ring)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(IMAGE (poly_extend (complex_ring,laurent_field complex_ring)
    (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
    (ring_carrier (poly_ring complex_ring (:1)))) SUBSET ring_carrier
    (laurent_field complex_ring)` (LABEL_TAC "r0s") THENL
   [MP_TAC X0_FULL_DEGREE_GE_R0SUB THEN SIMP_TAC[subring_of]; ALL_TAC] THEN
  MP_TAC(UNDISCH(SPEC `n:num` X0_FULL_DEGREE_GE_VAN)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mon")
    (LABEL_TAC "van"))) THEN
  MP_TAC(UNDISCH(SPEC `n:num` X0_FULL_DEGREE_GE_CIN)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "xc")) THEN
  MP_TAC(UNDISCH(SPEC `n:num` X0_FULL_DEGREE_GE_DEN)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(((1->num)->complex)#((1->num)->complex)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dnz")
    (X_CHOOSE_THEN `Pf:num->(1->num)->complex` (LABEL_TAC "pf") o
     REWRITE_RULE[IN_IMAGE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])))) THEN
  SUBGOAL_THEN `(d:(((1->num)->complex)#((1->num)->complex)->bool)) IN
    ring_carrier (laurent_field complex_ring)` (LABEL_TAC "dc") THENL
   [USE_THEN "r0s" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?p:num. !i:num. i <= poly_deg (subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
    (minimal_polynomial ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
    complex_ring)))
                  ==> poly_deg complex_ring ((Pf:num->(1->num)->complex) i) <=
                    p`
   (X_CHOOSE_THEN `p:num` (LABEL_TAC "pb")) THENL
   [MP_TAC(ISPEC `IMAGE (\i:num. poly_deg complex_ring
     ((Pf:num->(1->num)->complex) i))
                        (0..poly_deg (subfield_generated
                          (x0_function_field_full complex_ring n) (modular_jq
                          complex_ring INSERT IMAGE (laurent_const
                          complex_ring) (ring_carrier complex_ring)))
                          (minimal_polynomial ((subfield_generated
                          (x0_function_field_full complex_ring n) (modular_jq
                          complex_ring INSERT IMAGE (laurent_const
                          complex_ring) (ring_carrier
                          complex_ring))),(x0_function_field_full complex_ring
                          n)) I (laurent_qexpand complex_ring n (modular_jq
                          complex_ring))))` num_FINITE) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG; LE_0]
      THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(r:num) (s:num). r <= poly_deg (subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
    (minimal_polynomial ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
    complex_ring))) /\ s <= p
                  ==> coeff s ((Pf:num->(1->num)->complex) r) = Cx(&0)`
                    (LABEL_TAC "cz") THENL
   [MP_TAC(BETA_RULE(ISPECL [`n:num`; `poly_deg (subfield_generated
     (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
     IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
     (minimal_polynomial ((subfield_generated (x0_function_field_full
     complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
     complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
     complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
     complex_ring)))`; `p:num`;
                    `\(r:num) (s:num). coeff s ((Pf:num->(1->num)->complex)
                      r)`] X0_QEXPAND_MODPOLY_MINIMAL)) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (laurent_field complex_ring) (0..poly_deg (subfield_generated
       (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
       (minimal_polynomial ((subfield_generated (x0_function_field_full
       complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
       complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
       complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
       complex_ring))))
        (\i:num. ring_mul (laurent_field complex_ring)
          (d:(((1->num)->complex)#((1->num)->complex)->bool)) (ring_mul
          (laurent_field complex_ring) (coeff i (minimal_polynomial
          ((subfield_generated (x0_function_field_full complex_ring n)
          (modular_jq complex_ring INSERT IMAGE (laurent_const complex_ring)
          (ring_carrier complex_ring))),(x0_function_field_full complex_ring
          n)) I (laurent_qexpand complex_ring n (modular_jq complex_ring))))
          (ring_pow (laurent_field complex_ring) (laurent_qexpand complex_ring
          n (modular_jq complex_ring)) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "il") THEN
      USE_THEN "il" (fun il -> USE_THEN "pf" (MP_TAC o C MATCH_MP il) THEN
                               USE_THEN "pb" (MP_TAC o C MATCH_MP il)) THEN
      DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") ASSUME_TAC)
        THEN
      MP_TAC(ISPECL [`(Pf:num->(1->num)->complex) i`; `p:num`]
          X0_FULL_DEGREE_GE_PHISUM)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "e1" (SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
        ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_POW;
        RING_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(poly_extend (complex_ring,laurent_field complex_ring)
    (laurent_const complex_ring) (\v:1. modular_jq complex_ring))
    ((Pf:num->(1->num)->complex) (poly_deg (subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
    (minimal_polynomial ((subfield_generated (x0_function_field_full
    complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
    complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
    complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
    complex_ring))))) = ring_0 (laurent_field complex_ring)` MP_TAC THENL
   [USE_THEN "pf" (MP_TAC o C MATCH_MP (SPEC `poly_deg (subfield_generated
     (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
     IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
     (minimal_polynomial ((subfield_generated (x0_function_field_full
     complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
     complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
     complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
     complex_ring)))` LE_REFL)) THEN
    USE_THEN "pb" (MP_TAC o C MATCH_MP (SPEC `poly_deg (subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
      (minimal_polynomial ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring)))` LE_REFL)) THEN
    DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    MP_TAC(ISPECL [`(Pf:num->(1->num)->complex) (poly_deg (subfield_generated
      (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
      IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
      (minimal_polynomial ((subfield_generated (x0_function_field_full
      complex_ring n) (modular_jq complex_ring INSERT IMAGE (laurent_const
      complex_ring) (ring_carrier complex_ring))),(x0_function_field_full
      complex_ring n)) I (laurent_qexpand complex_ring n (modular_jq
      complex_ring))))`; `p:num`] X0_FULL_DEGREE_GE_PHISUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `s:num` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[LE_REFL] THEN
    SUBGOAL_THEN `laurent_const complex_ring (Cx(&0)) = ring_0 (laurent_field
      complex_ring)` SUBST1_TAC THENL
     [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN SIMP_TAC[RING_POW; MODULAR_JQ;
      FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  USE_THEN "pf" (MP_TAC o CONJUNCT1 o C MATCH_MP (SPEC `poly_deg
    (subfield_generated (x0_function_field_full complex_ring n) (modular_jq
    complex_ring INSERT IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))) (minimal_polynomial ((subfield_generated
    (x0_function_field_full complex_ring n) (modular_jq complex_ring INSERT
    IMAGE (laurent_const complex_ring) (ring_carrier
    complex_ring))),(x0_function_field_full complex_ring n)) I
    (laurent_qexpand complex_ring n (modular_jq complex_ring)))` LE_REFL))
    THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "mon" (SUBST1_TAC o REWRITE_RULE[monic]) THEN
  REWRITE_TAC(x0_function_field_full::x0_full_degree_ge_sgops) THEN
  USE_THEN "dc" (fun dc -> REWRITE_TAC[MATCH_MP RING_MUL_RID dc]) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Equality over C.                                                          *)
(* ------------------------------------------------------------------------- *)

(* Over C the two function fields are equal for every n > 0.                 *)
let X0_FUNCTION_FIELD_EQ_FULL_COMPLEX = prove
 (`!n. ~(n = 0)
       ==> x0_function_field complex_ring n =
           x0_function_field_full complex_ring n`,
  GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_COMPLEX_RING THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` X0_FULL_DEGREE_EQ) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` X0_JQN_MINPOLY_DEG_GE_PSI) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` X0F_B_SUB) THEN
  ABBREV_TAC `Y = x0_function_field_full complex_ring n` THEN
  ABBREV_TAC `Fj = subfield_generated Y
    (modular_jq complex_ring INSERT
     IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))` THEN
  ABBREV_TAC `jn = laurent_qexpand complex_ring n (modular_jq complex_ring)`
      THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `jn IN ring_carrier(Y:(((1->num)->complex)#((1->num)->complex)
                                       ->bool)ring)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (Fj,Y) I
      (jn:((1->num)->complex)#((1->num)->complex)
                                          ->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
       [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
       complex)#((1->num)->complex)->bool)`;
                   `Fj:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
                       `Y:(((1->num)->complex)#((1->num)->complex)->bool)ring`]
      FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    ASM_SIMP_TAC[algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (Fj,Y)
      (I:(((1->num)->complex)#((1->num)->complex)
                                          ->bool)->(((1->num)->complex)#((1->
                                              num)->complex)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Fj" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
                    (((1->num)->complex)#((1->num)->complex)->bool)`;
                 `Fj:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
                 `Y:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
                 `jn:((1->num)->complex)#((1->num)->complex)->bool`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `E = subfield_generated Y
    (jn INSERT IMAGE I (ring_carrier
      (Fj:(((1->num)->complex)#((1->num)->complex)->bool)ring)))` THEN
  SUBGOAL_THEN `field_extension (E,Y)
      (I:(((1->num)->complex)#((1->num)->complex)
                                          ->bool)->(((1->num)->complex)#((1->
                                              num)->complex)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (Fj,E)
      (I:(((1->num)->complex)#((1->num)->complex)
                                          ->bool)->(((1->num)->complex)#((1->
                                              num)->complex)->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
                    (((1->num)->complex)#((1->num)->complex)->bool)`;
                 `I:(((1->num)->complex)#((1->num)->complex)->bool)->
                    (((1->num)->complex)#((1->num)->complex)->bool)`;
                 `Fj:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
                 `E:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
                 `Y:(((1->num)->complex)#((1->num)->complex)->bool)ring`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP DEDEKIND_PSI_GAMMA0_INDEX) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `extension_degree (E,Y)
      (I:(((1->num)->complex)#((1->num)->complex)
                  ->bool)->(((1->num)->complex)#((1->num)->complex)->bool)) = 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP DEDEKIND_PSI_POS) THEN
    ABBREV_TAC `d = poly_deg Fj (minimal_polynomial (Fj,Y) I
      (jn:((1->num)->complex)#((1->num)->complex)->bool))` THEN
    ABBREV_TAC `e = extension_degree (E,Y) (I:(((1->num)->complex)#
      ((1->num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
          bool))` THEN
    DISCH_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `e = 0 \/ e = 1 \/ 2 <= e`) THENL
     [UNDISCH_TAC `dedekind_psi n = d * e` THEN ASM_REWRITE_TAC[MULT_CLAUSES]
         THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`d:num`; `2`; `e:num`] LE_MULT_LCANCEL) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
                    (((1->num)->complex)#((1->num)->complex)->bool)`;
                 `E:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
                 `Y:(((1->num)->complex)#((1->num)->complex)->bool)ring`]
    EXTENSION_DEGREE_EQ_1) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(LABEL_TAC "EY") THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`]
      X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_GEN_TAC `dd:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
      `ring_carrier(Y:(((1->num)->complex)#((1->num)->complex)->bool)ring)
                SUBSET ring_carrier(x0_function_field complex_ring n)`
  MP_TAC THENL
   [REMOVE_THEN "EY" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
      {modular_jq complex_ring, jn} SUBSET ring_carrier(laurent_field
          complex_ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "jn" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                  NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
      {modular_jq complex_ring, jn} SUBSET
      ring_carrier(x0_function_field complex_ring n)` ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(x0_function_field complex_ring n) subfield_of
                  (Y:(((1->num)->complex)#((1->num)->complex)->bool)ring)`
                      ASSUME_TAC THENL
     [EXPAND_TAC "Y" THEN REWRITE_TAC[x0_function_field_full] THEN
      REWRITE_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN CONJ_TAC THENL
       [REWRITE_TAC[x0_function_field] THEN
        MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
            ASM_SIMP_TAC[LAURENT_FIELD];
        REWRITE_TAC[x0_function_field] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO
            THEN
        MATCH_MP_TAC(SET_RULE `(b:D->bool) SUBSET c ==> a UNION b SUBSET a UNION
            c`) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
        CONJ_TAC THENL
         [EXISTS_TAC `1` THEN ASM_SIMP_TAC[MODULAR_JQN_ONE; DIVIDES_1;
             ARITH_EQ];
          EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL]]];
      ALL_TAC] THEN
    EXPAND_TAC "E" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; IMAGE_I] THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[INSERT_SUBSET; UNION_SUBSET]) THEN
         ASM_REWRITE_TAC[];
      EXPAND_TAC "Fj" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INSERT_SUBSET; UNION_SUBSET]) THEN
      ASM_REWRITE_TAC[INSERT_SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `{x | ?d. ~(d = 0) /\ d divides n /\
                     x = laurent_qexpand complex_ring d (modular_jq
                         complex_ring)}
               SUBSET
                   ring_carrier(Y:(((1->num)->complex)#((1->num)->complex)->
                   bool)ring)` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `dd:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Descent from C to Q.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Equality over C implies equality over Q (base change along Q -> C).       *)
let X0_FUNCTION_FIELD_EQ_FULL_OF_COMPLEX = prove
 (`!n. ~(n = 0) /\
       x0_function_field complex_ring n = x0_function_field_full complex_ring n
       ==> x0_function_field rational_field n =
           x0_function_field_full rational_field n`,
  REPEAT STRIP_TAC THEN ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  ASSUME_TAC FIELD_COMPLEX_RING THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
    {modular_jq rational_field,
     laurent_qexpand rational_field n (modular_jq rational_field)} SUBSET
    ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field rational_field n) SUBSET
    ring_carrier(x0_function_field_full rational_field n)` ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; x0_function_field_full] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    MATCH_MP_TAC(SET_RULE `(b:D->bool) SUBSET c ==> a UNION b SUBSET a UNION c`)
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `1` THEN ASM_SIMP_TAC[MODULAR_JQN_ONE; DIVIDES_1; ARITH_EQ];
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`;
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
    {modular_jq rational_field,
     laurent_qexpand rational_field n (modular_jq rational_field)}`;
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
    {x | ?d. ~(d = 0) /\ d divides n /\
             x = laurent_qexpand rational_field d (modular_jq rational_field)}`]
   LAURENT_BASE_CHANGE_EXTENSION_DEGREE) THEN
  REWRITE_TAC[GSYM x0_function_field; GSYM x0_function_field_full] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; MC_X0_FULL_GENS;
      X0_FUNCTION_FIELD_BASE_CHANGE;
               X0_FUNCTION_FIELD_FULL_RATIONAL_BASE_CHANGE] THEN
  SUBGOAL_THEN `field(x0_function_field_full complex_ring n)` ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field_full] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_REFL] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `field_extension (x0_function_field rational_field n,
                                 x0_function_field_full rational_field n) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field; x0_function_field_full] THEN
    MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_SIMP_TAC[LAURENT_FIELD; GSYM x0_function_field;
                 GSYM x0_function_field_full];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:(((1->num)->real)#((1->num)->real)->bool)->
                    (((1->num)->real)#((1->num)->real)->bool)`;
                 `x0_function_field rational_field n`;
                 `x0_function_field_full rational_field n`]
    EXTENSION_DEGREE_EQ_1) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[GSYM X0_FUNCTION_FIELD_GENERATION_IFF_FULL_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
  ASM_SIMP_TAC[MC_X0_FULL_GENS] THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  DISJ2_TAC THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement over Q.                                                     *)
(* ------------------------------------------------------------------------- *)

(* The modular function field of level n                                     *)
(* over Q is generated by j and j_n.                                         *)
let X0_FUNCTION_FIELD_EQ_FULL = prove
 (`!n. ~(n = 0)
       ==> x0_function_field rational_field n =
           x0_function_field_full rational_field n`,
  MESON_TAC[X0_FUNCTION_FIELD_EQ_FULL_COMPLEX;
      X0_FUNCTION_FIELD_EQ_FULL_OF_COMPLEX]);;

(* ------------------------------------------------------------------------- *)
(* Every field receiving Q.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The equality over every field k with a ring homomorphism Q -> k.          *)
let X0_FUNCTION_FIELD_EQ_FULL_GEN = prove
 (`!(k:B ring) (h:real->B) n.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0)
        ==> x0_function_field k n = x0_function_field_full k n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`; `n:num`]
    X0_FUNCTION_FIELD_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `n:num`]
    X0_FUNCTION_FIELD_FULL_RATIONAL_BASE_CHANGE) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; X0_FUNCTION_FIELD_EQ_FULL] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The base-changed full field.                                              *)
(* ------------------------------------------------------------------------- *)

(* The base change of the full field of                                      *)
(* level n from Q to l is generated over l by j and j_n.                     *)
let LAURENT_BASE_CHANGE_X0_FULL_ADJOIN_JQ_PAIR = prove
 (`!(l:B ring) (h:real->B) n.
        field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0)
        ==> laurent_base_change (rational_field,l) h
              (x0_function_field_full rational_field n) =
            subfield_generated (laurent_field l)
             (IMAGE (laurent_const l) (ring_carrier l) UNION
              {laurent_coeffmap (rational_field,l) h
                 (modular_jq rational_field),
               laurent_coeffmap (rational_field,l) h
                 (laurent_qexpand rational_field n
                   (modular_jq rational_field))})`,
  REPEAT STRIP_TAC THEN ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  ASM_SIMP_TAC[GSYM X0_FUNCTION_FIELD_EQ_FULL] THEN
  REWRITE_TAC[x0_function_field] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field) UNION
    {modular_jq rational_field,
     laurent_qexpand rational_field n (modular_jq rational_field)} SUBSET
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_SUBFIELD_GENERATED] THEN
  AP_TERM_TAC THEN REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
  MATCH_MP_TAC(SET_RULE
   `(c:D->bool) SUBSET a ==> a UNION (c UNION e) = a UNION e`) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:real` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(h:real->B) c` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[]);;

the_interface := modcurve_eqfull_saved_interface;;
