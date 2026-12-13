(* ========================================================================= *)
(* THE JACOBIAN OF X_0(M) OVER AN ALGEBRAIC CLOSURE OF THE RATIONALS: THE    *)
(* CURVE HYPOTHESES OF THE WEIL PAIRING, THE GALOIS ACTION, AND AN INERTIA   *)
(* ELEMENT AT p THAT SQUARES THE ROOTS OF UNITY OF p-POWER ORDER.            *)
(*                                                                           *)
(* Let k be an algebraically closed field that is algebraic over the         *)
(* rational field through h, and M a nonzero number. The file collects what  *)
(* the theorems on orthogonal complements for the Weil pairing (FLT/         *)
(* mg_weil_orth.ml) ask of the function field modular_function_field_bar k h *)
(* M of X_0(M) over k and of the Galois group of k:                          *)
(*  - MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS: k has characteristic 0, the    *)
(*    field is a function field in one variable over k (it is finite over    *)
(*    k(z) for a transcendental z) and a curve over k.                       *)
(*  - MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS: it has a divisorial    *)
(*    Weil pairing of every nonzero level.                                   *)
(*  - MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR: an element sg of the     *)
(*    Galois group of k over the rational field acts on the field through    *)
(*    the coefficients, by an automorphism over sg.                          *)
(*  - QBAR_RATIONAL_INERTIA_SQUARE: for an odd prime p, a place (v,m) of k   *)
(*    over p and every j there is an element of the inertia group at (v,m)   *)
(*    that raises the roots of unity of order dividing p^j to the power 2    *)
(*    (the inertia group maps onto the units modulo p^j by the cyclotomic    *)
(*    character: QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER of FLT/             *)
(*    cycloinertia.ml; the groups over the rational field are those over the *)
(*    prime subfield: QBAR_RATIONAL_SETTING of FLT/mg_x0inst_base.ml).       *)
(*                                                                           *)
(* The file needs FLT/mg_x0inst_base.ml, FLT/cycloinertia.ml,                *)
(* FLT/curvetaterank.ml and FLT/modcurve_ffbar.ml; its text is               *)
(* read with num on top, then real, then int, and the interface and          *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_ip_dual_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_base.ml";;
type_invention_error := false;;
needs "FLT/cycloinertia.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := true;;

let mg_ip_dual_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The function field of X_0(M) over k is a curve over k.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS = prove
 (`!(k:A ring) (h:real->A) M.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0)
        ==> field k /\ ring_homomorphism (rational_field,k) h /\
            ring_char k = 0 /\
            field_extension (k,modular_function_field_bar k h M)
                            (laurent_const k) /\
            (?z. z IN ring_carrier(modular_function_field_bar k h M) /\
                 transcendental_over (k,modular_function_field_bar k h M)
                                     (laurent_const k) z /\
                 finite_extension
                  (subfield_generated (modular_function_field_bar k h M)
                     (z INSERT IMAGE (laurent_const k) (ring_carrier k)),
                   modular_function_field_bar k h M) I) /\
            curve_over (k,modular_function_field_bar k h M)
                       (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`]
    MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field_extension (k,modular_function_field_bar k h M)
                    (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[transcendental_over];
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* It has a divisorial Weil pairing of every nonzero level.                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_WEIL_PAIRING_EXISTS = prove
 (`!(k:A ring) (h:real->A) M n.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ ~(n = 0)
        ==> ?e. curve_divisorial_weil_pairing
                  (k,modular_function_field_bar k h M) (laurent_const k) n e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`]
    MODULAR_FUNCTION_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fk hh cz fx ex co" THEN
  MATCH_MP_TAC CURVE_DIVISORIAL_WEIL_PAIRING_EXISTS_CHAR_ZERO THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group of k over the rational field acts on the function field  *)
(* through the coefficients, semilinearly.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_GALOIS_SEMILINEAR = prove
 (`!(k:A ring) (h:real->A) M sg.
        field k /\ ring_homomorphism(rational_field,k) h /\
        sg IN group_carrier(galois_group (rational_field,k) h)
        ==> ring_automorphism (modular_function_field_bar k h M)
                              (laurent_coeffmap (k,k) sg) /\
            ring_automorphism k sg /\
            (!b. b IN ring_carrier k
                 ==> laurent_coeffmap (k,k) sg (laurent_const k b) =
                     laurent_const k (sg b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:A ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->A))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* An inertia element at a place over an odd prime p that squares the roots  *)
(* of unity of order dividing p^j.                                           *)
(* ------------------------------------------------------------------------- *)

let QBAR_RATIONAL_INERTIA_SQUARE = prove
 (`!(k:A ring) (h:real->A) p v m j.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        prime p /\ ~(p = 2) /\ valuation_lies_over k (v,m) p
        ==> ?sg. sg IN group_carrier
                        (inertia_group (rational_field,k) h
                           (subring_generated k v) m) /\
                 !z. z IN ring_carrier k /\
                     ring_pow k z (p EXP j) = ring_1 k
                     ==> sg z = ring_pow k z 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_RATIONAL_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting])
    (fun th -> REWRITE_TAC[th])) THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j = 0` THENL
   [EXISTS_TAC `I:A->A` THEN CONJ_TAC THENL
     [MP_TAC(ISPEC
       `inertia_group (subfield_generated (k:A ring) {},k) I
          (subring_generated k v) m` GROUP_ID) THEN
      REWRITE_TAC[INERTIA_GROUP];
      ASM_REWRITE_TAC[EXP; I_THM] THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `z:A = ring_1 k` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_POW_1]; REWRITE_TAC[RING_POW_ONE]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `j:num`;
                 `&2:int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_LE; INT_OF_NUM_LT;
                INT_OF_NUM_EQ; GSYM num_coprime] THEN
    CONJ_TAC THENL
     [DISJ2_TAC THEN REWRITE_TAC[LE_0] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p:num` THEN CONJ_TAC THENL
       [UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
        GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
        ASM_REWRITE_TAC[LE_EXP] THEN
        UNDISCH_TAC `~(j = 0)` THEN ARITH_TAC];
      MATCH_MP_TAC COPRIME_EXP THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `3 <= p` THEN ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN MESON_TAC[]);;

the_interface := mg_ip_dual_base_saved_interface;;
type_invention_error := mg_ip_dual_base_saved_tie;;
