(* ========================================================================= *)
(* THE UNIT CLASS AT THE PRIME 2 OF AN EXTENSION OF Z/2 BY Z/2 THAT IS A     *)
(* FLAT GALOIS MODULE.                                                       *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, M a group of order 4 with *)
(* a Galois-fixed element y of order two and an element x outside {1,y}, on  *)
(* which the Galois group acts through the quadratic character of u = b^2, u *)
(* a nonzero rational: t x = x if t b = b and t x = x y otherwise. If M is a *)
(* flat Galois module over the localization of the integers at 2, then u is  *)
(* a unit of that localization times the square of a rational                *)
(* (FLAT_GALOIS_MODULE_UNIT_CLASS_TWO). So the class 2 does not occur, and   *)
(* M may be cyclic of order 4 as well as of type (2,2).                      *)
(*                                                                           *)
(* The proof: at a place (v,m) of k over 2, FLAT_GALOIS_MODULE_UNIT_KUMMER_  *)
(* TWO (FLT/mg_flat_unit_two_a.ml) gives rt in k whose square is a unit      *)
(* of v and which the inertia group moves exactly as it moves x. So b rt is  *)
(* fixed by the inertia group, and its square is u times a unit of v: the    *)
(* valuation criterion QBAR_INERTIA_FIXED_ROOT_UNIT_CLASS (FLT/              *)
(* mg_kummer_rational_base.ml) gives the class of u.                         *)
(*                                                                           *)
(* The text is read with num on top, and the interface and                   *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_flat_unit_two_b_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_flat_unit_two_a.ml";;
type_invention_error := false;;
needs "FLT/mg_kummer_rational_base.ml";;
type_invention_error := true;;

let mg_flat_unit_two_b_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The unit class.                                                           *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_UNIT_CLASS_TWO = prove
 (`!(k:A ring) (M:V group) act x y u b.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\
        abelian_group M /\
        group_carrier M = {group_id M, y, x, group_mul M x y} /\
        ~(y = group_id M) /\ group_mul M y y = group_id M /\
        ~(x = group_id M) /\ ~(x = y) /\
        flat_galois_module
          (subring_generated k (rat_localized_at k 2),k) (\x. x) M act /\
        u IN ring_carrier(subfield_generated k {}) /\ ~(u = ring_0 k) /\
        b IN ring_carrier k /\ ring_mul k b b = u /\
        (!t. t IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> act t y = y /\
                 act t x = if t b = b then x else group_mul M x y)
        ==> ?w c. ring_unit (subring_generated k (rat_localized_at k 2)) w /\
                  c IN ring_carrier(subfield_generated k {}) /\
                  u = ring_mul k w (ring_mul k c c)`,
  INTRO_TAC ("!k M act x y u b; acf ch0 alg ab car yne yy xne xy flat " ^
             "uQ une bk bb actq") THEN
  SUBGOAL_THEN `field (k:A ring) /\ integral_domain k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated k {},k) (I:A->A)`
  (LABEL_TAC "gal") THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `2`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_2; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN
  INTRO_TAC "val mx mint" THEN
  SUBGOAL_THEN
   `(x:V) IN group_carrier M /\ y IN group_carrier M /\
    FINITE(group_carrier(M:V group))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "car" SUBST1_TAC THEN
    REWRITE_TAC[IN_INSERT; FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) (m:A->bool))
        ==> s IN group_carrier
                  (galois_group(subfield_generated k {},k) (I:A->A))`
  (LABEL_TAC "ig") THENL
   [REWRITE_TAC[GSYM SUBSET; inertia_group;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `2`; `v:A->bool`; `m:A->bool`; `M:V group`;
    `act:(A->A)->V->V`; `y:V`; `x:V`]
   FLAT_GALOIS_MODULE_UNIT_KUMMER_TWO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_2] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    USE_THEN "actq" (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL
     [USE_THEN "ig" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rt:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `2`; `2`; `v:A->bool`; `m:A->bool`; `ring_mul k b rt:A`;
    `u:A`; `ring_pow k rt 2:A`] QBAR_INERTIA_FIXED_ROOT_UNIT_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_2; ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW_2];
      ALL_TAC] THEN
    X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
        (galois_group(subfield_generated k {},k) (I:A->A))`
    ASSUME_TAC THENL
     [USE_THEN "ig" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (s:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->A) u = u` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`I:A->A`; `s:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
        `u:A`] GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->A) b IN ring_carrier k /\ s rt IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    USE_THEN "actq" (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "tw" (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `(s:A->A) b = b` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        SUBST1_TAC(MATCH_MP (CONJUNCT1 th1) (CONJUNCT2 th2)))) THEN
      REFL_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
      SUBST1_TAC(MATCH_MP (CONJUNCT2 th1) (CONJUNCT2 th2)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `(s:A->A) b`; `b:A`]
     (INTEGRAL_DOMAIN_RULE
       `!r a b. integral_domain r /\ a IN ring_carrier r /\
                b IN ring_carrier r /\ ring_mul r a a = ring_mul r b b
                ==> a = b \/ a = ring_neg r (b:A)`)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG; RING_NEG;
                 RING_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (X_CHOOSE_THEN `c:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`w:A`; `c:A`] THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_POW_2 THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:A->bool`]
    RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of the file.                                                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_flat_unit_two_b_saved_interface;;
type_invention_error := mg_flat_unit_two_b_saved_tie;;
