(* ========================================================================= *)
(* Statements that need no outside input.                                    *)
(*                                                                           *)
(*   the cyclotomic character, hence det rho_{E,p}, maps inertia at a        *)
(*   place over p onto (Z/p)^x (EC_INERTIA_CYCLOTOMIC_SURJECTIVE,            *)
(*   EC_GALOIS_REP_DET_INERTIA_SURJECTIVE)                                   *)
(*   the twist parameter is a unit (EC_TWIST_PARAM_UNIT); curves with the    *)
(*   same j <> 0, 1728 are explicit quadratic twists                         *)
(*   (EC_TWIST_OF_JINV_EQ); the Frey curve has no nonzero rational           *)
(*   p-torsion point (FREY_TORSION_RATIONAL_ZERO_Q)                          *)
(*   the slope lemmas at any singular centre and torsion levels near the     *)
(*   node for every odd n (EC_NODE_SLOPE_SHALLOW_GEN,                        *)
(*   EC_INERTIA_LEVEL_BRANCH_GEN, EC_MULT_TORSION_LEVEL_ODD)                 *)
(*   Delta' = 0 for Velu quotients of nodal cubics in every                  *)
(*   characteristic, any rescaling u with u^12 a power of p, and points      *)
(*   over finite rings (EC_VELU_NODAL_DISC,                                  *)
(*   EC_VELU_RESCALE_MULTIPLICATIVE_UNIT, EC_POINTS_CARD_POS)                *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultline.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecgalq3_iface = !the_interface;;
let ellport_ecgalq3_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic character and the determinant on inertia.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* For z of prime order p in a ring and j prime to p, 1 - z^j and 1 - z are  *)
(* associates.                                                               *)
(* ------------------------------------------------------------------------- *)

let DIN_ROOT_ASSOC = prove
 (`!(r:A ring) z p j.
        z IN ring_carrier r /\ ring_order r z = p /\ prime p /\ coprime(j,p)
        ==> ring_associates r (ring_sub r (ring_1 r) (ring_pow r z j))
                              (ring_sub r (ring_1 r) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(j = 0) /\ ~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `coprime(0,p)` THEN REWRITE_TAC[COPRIME_0] THEN
      ASM_MESON_TAC[PRIME_1];
      ASM_MESON_TAC[PRIME_0];
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_associates] THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`r:A ring`; `ring_1 r:A`; `z:A`; `j:num`]
      RING_DIVIDES_SUB_POW) THEN
    ASM_REWRITE_TAC[RING_1; RING_POW_ONE]] THEN
  MP_TAC(SPECL [`j:num`; `1`; `p:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES;
      NUMBER_RULE `(0 == 1) (mod n) <=> n = 1`]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_1 r:A`; `ring_pow r z j:A`; `i:num`]
    RING_DIVIDES_SUB_POW) THEN
  ASM_SIMP_TAC[RING_1; RING_POW_ONE; RING_POW; RING_POW_POW] THEN
  SUBGOAL_THEN `ring_pow r z (j * i) = ring_pow r (z:A) 1` MP_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_GEN]; ASM_SIMP_TAC[RING_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a nonzero nonunit x of an integral domain are associates only   *)
(* for equal exponents.                                                      *)
(* ------------------------------------------------------------------------- *)

let DIN_ASSOC_POW_EQ = prove
 (`!(r:A ring) x m n.
        integral_domain r /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\
        ~(ring_unit r x) /\
        ring_associates r (ring_pow r x m) (ring_pow r x n)
        ==> m = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a d. ring_associates r (ring_pow r x a) (ring_pow r (x:A) (a + d))
          ==> d = 0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    ASM_SIMP_TAC[RING_POW_ADD] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_ASSOCIATES_MUL_SELF; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0; RING_UNIT_POW_EQ];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `(m:num) <= n \/ n <= m`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    REWRITE_RULE[LE_EXISTS]) THENL
   [ALL_TAC; RULE_ASSUM_TAC(ONCE_REWRITE_RULE[RING_ASSOCIATES_SYM])] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
   `!a d. ring_associates r (ring_pow r x a) (ring_pow r (x:A) (a + d))
          ==> d = 0`)) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Left multiplication by an element of a subgroup permutes it.              *)
(* ------------------------------------------------------------------------- *)

let DIN_SUBGROUP_TRANSLATE = prove
 (`!G h (x:A). h subgroup_of G /\ x IN h ==> IMAGE (group_mul G x) h = h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LEFT_COSET_AS_IMAGE] THEN
  ASM_MESON_TAC[LEFT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A ring endomorphism g with g z = z^d, d in a subgroup H of the units mod  *)
(* p = ord z, fixes prod_{c in H} (1 - z^c).                                 *)
(* ------------------------------------------------------------------------- *)

let DIN_PRODUCT_FIXED = prove
 (`!(k:A ring) g z p H d.
        ring_homomorphism(k,k) g /\ z IN ring_carrier k /\
        ring_order k z = p /\ ~(p = 0) /\
        H subgroup_of unit_group(integer_mod_ring p) /\ FINITE H /\
        d IN H /\ g z = ring_pow k z (num_of_int d)
        ==> g(ring_product k H
               (\c. ring_sub k (ring_1 k) (ring_pow k z (num_of_int c)))) =
            ring_product k H
             (\c. ring_sub k (ring_1 k) (ring_pow k z (num_of_int c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN H ==> c IN group_carrier(unit_group(integer_mod_ring p)) /\
                   ?j. c = &j /\ j < p /\ coprime(j,p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `c IN group_carrier(unit_group(integer_mod_ring p))`
    MP_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET];
      ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\c. ring_sub k (ring_1 k) (ring_pow k z (num_of_int c)):A`;
    `H:int->bool`]
   (MATCH_MP RING_HOMOMORPHISM_PRODUCT
     (ASSUME `ring_homomorphism(k,k) (g:A->A)`))) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_POW] THEN DISCH_THEN(K ALL_TAC) THEN
  TRANS_TAC EQ_TRANS
   `ring_product k (IMAGE (group_mul (unit_group(integer_mod_ring p)) d) H)
     (\c. ring_sub k (ring_1 k) (ring_pow k z (num_of_int c)):A)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC DIN_SUBGROUP_TRANSLATE THEN
    ASM_REWRITE_TAC[]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(integer_mod_ring p)`; `d:int`; `x:int`;
                   `y:int`] GROUP_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `c:int` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `d:int` th) THEN
                          MP_TAC(SPEC `c:int` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_POW;
               MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism(k,k) (g:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_1
                (ASSUME `ring_homomorphism(k,k) (g:A->A)`);
               MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(k,k) (g:A->A)`)] THEN
  REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_OF_NUM_MUL; INT_OF_NUM_REM;
              NUM_OF_INT_OF_NUM] THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN
  UNDISCH_THEN `ring_order k (z:A) = p` (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW_MOD_ORDER]);;

(* ------------------------------------------------------------------------- *)
(* prod_{c in H} (1 - z^c) and (1 - z)^|H| are associates for any set H of   *)
(* units mod p = ord z; the same in a subring v containing z.                *)
(* ------------------------------------------------------------------------- *)

let DIN_PRODUCT_ASSOC = prove
 (`!(r:A ring) z p H.
        z IN ring_carrier r /\ ring_order r z = p /\ prime p /\ FINITE H /\
        H SUBSET group_carrier(unit_group(integer_mod_ring p))
        ==> ring_associates r
             (ring_product r H
               (\c. ring_sub r (ring_1 r) (ring_pow r z (num_of_int c))))
             (ring_pow r (ring_sub r (ring_1 r) z) (CARD H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_sub r (ring_1 r) (z:A)`; `H:int->bool`]
    RING_PRODUCT_CONST) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_ASSOCIATES_PRODUCT THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j. (c:int) = &j /\ j < p /\ coprime(j,p)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `H SUBSET group_carrier(unit_group(integer_mod_ring p))` THEN
    ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; SUBSET; IN_IMAGE;
                 IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:int`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC DIN_ROOT_ASSOC THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[]);;

let DIN_PRODUCT_ASSOC_SUBRING = prove
 (`!(k:A ring) v z p H.
        v subring_of k /\ z IN v /\ ring_order k z = p /\ prime p /\
        FINITE H /\ H SUBSET group_carrier(unit_group(integer_mod_ring p))
        ==> ring_associates (subring_generated k v)
             (ring_product k H
               (\c. ring_sub k (ring_1 k) (ring_pow k z (num_of_int c))))
             (ring_pow k (ring_sub k (ring_1 k) z) (CARD H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `z:A`; `p:num`;
                 `H:int->bool`] DIN_PRODUCT_ASSOC) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_ORDER_SUBRING_GENERATED] THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_SUBRING_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `c:int` THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_1; IN_SUBRING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The exponent count: if (x^(p-1)) ~ p in the valuation ring, p in m, and   *)
(* eta = p^s u ~ x^N with u a unit, then N = (p - 1) s.                      *)
(* ------------------------------------------------------------------------- *)

let DIN_CARD_EQ = prove
 (`!(k:A ring) v m x eta p u s N.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x = ring_0 k) /\ ring_of_num k p IN m /\
        ring_associates (subring_generated k v)
         (ring_pow k x (p - 1)) (ring_of_num k p) /\
        ring_associates (subring_generated k v) eta (ring_pow k x N) /\
        ring_unit (subring_generated k v) u /\
        eta = ring_mul k (ring_pow k (ring_of_num k p) s) u
        ==> N = (p - 1) * s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num k p IN (v:A->bool)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `x:A`; `N:num`;
                 `(p - 1) * s`] DIN_ASSOC_POW_EQ) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (subring_generated k v) (ring_of_num k p:A)`
    MP_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                     `ring_pow k x (p - 1):A`; `ring_of_num k p:A`]
        RING_ASSOCIATES_UNIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `x:A`; `p - 1`]
        RING_UNIT_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_ASSOCIATES_TRANS THEN EXISTS_TAC `eta:A` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[RING_ASSOCIATES_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RING_ASSOCIATES_TRANS THEN
  EXISTS_TAC `ring_pow k (ring_of_num k p) s:A` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                   `ring_pow k (ring_of_num k p) s:A`; `u:A`]
      RING_ASSOCIATES_RMUL) THEN
    ASM_SIMP_TAC[IN_SUBRING_POW; CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(ACCEPT_TAC o ONCE_REWRITE_RULE[RING_ASSOCIATES_SYM]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                 `ring_pow k x (p - 1):A`; `ring_of_num k p:A`; `s:num`]
    RING_ASSOCIATES_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN
  DISCH_THEN(ACCEPT_TAC o ONCE_REWRITE_RULE[RING_ASSOCIATES_SYM]));;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic character maps the inertia group at a place over p onto    *)
(* (Z/p)^x. For the image H of inertia, eta = prod_{c in H} (1 - z^c) is     *)
(* inertia-fixed, hence p^s u with u a unit of v, while eta ~ (1 - z)^|H|    *)
(* and (1 - z)^(p-1) ~ p; so                                                 *)
(* |H| = (p - 1) s, and H is everything.                                     *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_CYCLOTOMIC_SURJECTIVE = prove
 (`!(k:A ring) p v m a.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        a IN group_carrier(unit_group(integer_mod_ring p))
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
                cyclotomic_character k p g = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `ring_of_num k p IN (m:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_lies_over (k:A ring) (v,m) p` THEN
    SIMP_TAC[valuation_lies_over; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      VALUATION_SUBRING_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_1 (k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_ORDER_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `Ic = group_carrier(inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) (m:A->bool))` THEN
  ABBREV_TAC `H = IMAGE (cyclotomic_character (k:A ring) p) Ic` THEN
  SUBGOAL_THEN
   `Ic subgroup_of galois_group(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Ic" THEN
    REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `H subgroup_of unit_group(integer_mod_ring p)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_HOMOMORPHISM THEN EXISTS_TAC `z:A` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(unit_group(integer_mod_ring p))) /\
    CARD(group_carrier(unit_group(integer_mod_ring p))) = p - 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING] THEN
    SUBGOAL_THEN `FINITE {a:num | a < p /\ coprime(a,p)}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:num | a < p}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_INJ; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[GSYM PHI_PRIME; PHI_ALT] THEN AP_TERM_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `H SUBSET group_carrier(unit_group(integer_mod_ring p)) /\
    FINITE(H:int->bool)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[FINITE_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN Ic
        ==> ring_homomorphism(k,k) g /\
            cyclotomic_character k p g IN H /\
            g z = ring_pow k (z:A) (num_of_int(cyclotomic_character k p g))`
  (LABEL_TAC "act") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `g IN group_carrier
            (galois_group(subfield_generated k {},k) (I:A->A))`
    ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      EXPAND_TAC "H" THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`; `g:A->A`]
        CYCLOTOMIC_CHARACTER) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ANTS_TAC THENL
       [FIRST_ASSUM(MATCH_ACCEPT_TAC o
          MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product k H
     (\c. ring_sub k (ring_1 k) (ring_pow k (z:A) (num_of_int c))) IN v /\
    ~(ring_product k H
       (\c. ring_sub k (ring_1 k) (ring_pow k (z:A) (num_of_int c))) =
      ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
      ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_1; IN_SUBRING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `c:int` THEN
    ASM_CASES_TAC `(c:int) IN H` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?j. (c:int) = &j /\ j < p /\ coprime(j,p)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `H SUBSET group_carrier(unit_group(integer_mod_ring p))` THEN
      ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; SUBSET; IN_IMAGE;
                   IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `c:int`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; RING_SUB_EQ_0; RING_1; RING_POW] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[RING_POW_EQ_1] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `coprime(0,p)` THEN REWRITE_TAC[COPRIME_0] THEN
      ASM_SMT_TAC[PRIME_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `eta = ring_product k H
           (\c. ring_sub k (ring_1 k) (ring_pow k (z:A) (num_of_int c)))` THEN
  SUBGOAL_THEN `!g. g IN Ic ==> g eta = (eta:A)` (LABEL_TAC "fix") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REMOVE_THEN "act" (MP_TAC o SPEC `g:A->A`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXPAND_TAC "eta" THEN
    MATCH_MP_TAC DIN_PRODUCT_FIXED THEN
    EXISTS_TAC `p:num` THEN
    EXISTS_TAC `cyclotomic_character (k:A ring) p g` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `eta:A`]
    QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `u:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `z:A`; `p:num`] CYP_ASSOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `z:A`; `p:num`; `H:int->bool`]
    DIN_PRODUCT_ASSOC_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_num k p IN (v:A->bool) /\ ring_sub k (ring_1 k) z IN v /\
    ring_pow k (ring_sub k (ring_1 k) z) (p - 1) IN v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; IN_SUBRING_SUB; IN_SUBRING_1] THEN
    MP_TAC(ASSUME `m SUBSET (v:A->bool)`) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_associates (subring_generated k v)
     (ring_pow k (ring_sub k (ring_1 k) z) (p - 1)) (ring_of_num k p:A)`
  ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_pow k (ring_sub k (ring_1 k) z) (p - 1) =
       ring_mul k (ring_of_num k p) (a0:A)`;
      `ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) (p - 1)) b0 =
       ring_of_num k p:A`;
      `(a0:A) IN v`; `(b0:A) IN v`; `ring_of_num k p IN (v:A->bool)`;
      `ring_pow k (ring_sub k (ring_1 k) z) (p - 1) IN (v:A->bool)`] THEN
    UNDISCH_TAC `ring_carrier(subring_generated k v) = (v:A->bool)` THEN
    REWRITE_TAC[ring_associates; ring_divides;
                CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_sub k (ring_1 k) (z:A)`; `eta:A`; `p:num`; `u:A`;
                 `s:num`; `CARD(H:int->bool)`] DIN_CARD_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `CARD(H:int->bool) = p - 1` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(CARD(H:int->bool) = 0) /\ CARD H <= p - 1` MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `cyclotomic_character (k:A ring) p I` THEN
        EXPAND_TAC "H" THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `I:A->A` THEN REWRITE_TAC[] THEN EXPAND_TAC "Ic" THEN
        MP_TAC(ISPEC
         `inertia_group(subfield_generated k {},k) I
            (subring_generated k v) (m:A->bool)` GROUP_ID) THEN
        REWRITE_TAC[CONJUNCT1(CONJUNCT2 INERTIA_GROUP)];
        UNDISCH_TAC
         `CARD(group_carrier(unit_group(integer_mod_ring p))) = p - 1` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_SUBSET THEN
        ASM_REWRITE_TAC[]];
      UNDISCH_TAC `CARD(H:int->bool) = (p - 1) * s` THEN
      DISCH_THEN SUBST1_TAC THEN
      STRUCT_CASES_TAC(SPEC `s:num` num_CASES) THEN
      REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC];
    UNDISCH_TAC `CARD(H:int->bool) = (p - 1) * s` THEN DISCH_THEN(K ALL_TAC)]
  THEN
  SUBGOAL_THEN `H = group_carrier(unit_group(integer_mod_ring p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `a IN group_carrier(unit_group(integer_mod_ring p))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN EXPAND_TAC "H" THEN
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* With EC_GALOIS_REP_DET (det rho = chi) the determinant of rho_{E,p} maps  *)
(* the inertia group at a place over p onto (Z/p)^x.                         *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_DET_INERTIA_SURJECTIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q v m a.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) p /\
        a IN group_carrier(unit_group(integer_mod_ring p))
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
                ring_matrix_det (integer_mod_ring p)
                  (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p (P,Q) g) = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `a:int`]
    EC_INERTIA_CYCLOTOMIC_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM))) THEN
  EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `g:A->A`] EC_GALOIS_REP_DET) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `{f | f IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
          IMAGE f m = m /\
          !x. x IN ring_carrier (subring_generated k v)
              ==> ring_sub k (f x) x IN (m:A->bool)}`]
   GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
  REWRITE_TAC[GSYM inertia_group; SUBSET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Twists, and the rational p-torsion of the Frey curve.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The twist parameter is a unit.                                            *)
(* ------------------------------------------------------------------------- *)

(* The units of a valuation ring are its elements outside m.                 *)

let TWS_VAL_UNIT_EQ = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (ring_unit (subring_generated k v) x <=> x IN v /\ ~(x IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:A) IN v` THENL
   [ASM_SIMP_TAC[RING_UNIT_SUBRING_OF_FIELD] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM];
    ASM_REWRITE_TAC[ring_unit]]);;

(* Quotients of elements of v outside m.                                     *)

let TWS_VAL_DIV_UNIT = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x IN m) /\ y IN v /\ ~(y IN m)
        ==> ring_div k x y IN v /\ ~(ring_div k x y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `y:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_inv k y IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k = ring_mul k y (ring_inv k y):A` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM SET_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL];
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* If c4 is in v outside m and Delta is in m, then c6 is in v outside m,     *)
(* since c6^2 = c4^3 - 1728 Delta.                                           *)

let TWS_C6_CORE = prove
 (`!(k:A ring) v m c4 c6 d.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        c4 IN v /\ ~(c4 IN m) /\ d IN m /\ c6 IN ring_carrier k /\
        ring_mul k (ring_of_num k 1728) d =
        ring_sub k (ring_pow k c4 3) (ring_pow k c6 2)
        ==> c6 IN v /\ ~(c6 IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN `(c4:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k c6 2 =
    ring_sub k (ring_pow k c4 3) (ring_mul k (ring_of_num k 1728) d):A`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul k (ring_of_num k 1728) d =
      ring_sub k (ring_pow k c4 3) (ring_pow k c6 2):A` THEN
    DISCH_THEN SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    UNDISCH_THEN
     `ring_mul k (ring_of_num k 1728) d =
      ring_sub k (ring_pow k c4 3) (ring_pow k c6 2):A` (K ALL_TAC)] THEN
  SUBGOAL_THEN `ring_pow k c4 3 IN v /\ ~(ring_pow k c4 3 IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW] THEN
    SUBGOAL_THEN `ring_pow k c4 3 = ring_mul k c4 (ring_mul k c4 c4):A`
    SUBST1_TAC THENL
     [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_of_num k 1728) d IN (m:A->bool)`
  ASSUME_TAC THENL
   [USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k c6 2 IN v /\ ~(ring_pow k c6 2 IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM SET_TAC[];
      DISCH_TAC THEN
      UNDISCH_TAC `~(ring_pow k c4 3 IN (m:A->bool))` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_pow k c4 3 =
        ring_add k (ring_sub k (ring_pow k c4 3)
                     (ring_mul k (ring_of_num k 1728) d))
                   (ring_mul k (ring_of_num k 1728) d):A`
      SUBST1_TAC THENL
       [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        RING_TAC;
        USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c6:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_0 k:A`;
                   `ring_neg k (ring_pow k c6 2):A`; `c6:A`]
      ZCC_VAL_MONIC) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_NEG] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ring_pow k c6 2 IN (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_pow k c6 2 = ring_mul k c6 c6:A` SUBST1_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[]]);;

let TWS_C6_UNIT = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_c4(k,a1,a2,a3,a4,a6) IN v /\ ~(ec_c4(k,a1,a2,a3,a4,a6) IN m) /\
        ec_disc(k,a1,a2,a3,a4,a6) IN m
        ==> ec_c6(k,a1,a2,a3,a4,a6) IN v /\ ~(ec_c6(k,a1,a2,a3,a4,a6) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                       `ec_c4(k,a1,a2,a3,a4,a6):A`;
                       `ec_c6(k,a1,a2,a3,a4,a6):A`;
                       `ec_disc(k,a1,a2,a3,a4,a6):A`] TWS_C6_CORE) THEN
  ASM_SIMP_TAC[EC_C_RELATION] THEN
  REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6] THEN RING_CARRIER_TAC);;

let EC_TWIST_PARAM_UNIT = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ring_unit (subring_generated k v) (ec_c4(k,a1,a2,a3,a4,a6)) /\
        ec_disc(k,a1,a2,a3,a4,a6) IN m /\
        ring_unit (subring_generated k v) (ec_c4(k,b1,b2,b3,b4,b6)) /\
        ec_disc(k,b1,b2,b3,b4,b6) IN m
        ==> ring_unit (subring_generated k v)
             (ring_div k
               (ring_mul k (ec_c6(k,a1,a2,a3,a4,a6)) (ec_c4(k,b1,b2,b3,b4,b6)))
               (ring_mul k (ec_c6(k,b1,b2,b3,b4,b6))
                           (ec_c4(k,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] TWS_VAL_UNIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] TWS_C6_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] TWS_C6_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TWS_VAL_DIV_UNIT THEN ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  CONJ_TAC THEN MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN
  EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Curves with the same j (not 0, 1728) are quadratic twists.                *)
(* ------------------------------------------------------------------------- *)

(* Equal j, not 0 or 1728: c4, c6 are nonzero and c4^3 c6'^2 = c4'^3 c6^2.   *)

let TWS_JINV_CORE = prove
 (`!(f:A ring) c4 c6 d c4' c6' d'.
        field f /\
        c4 IN ring_carrier f /\ c6 IN ring_carrier f /\ d IN ring_carrier f /\
        c4' IN ring_carrier f /\ c6' IN ring_carrier f /\
        d' IN ring_carrier f /\ ~(d = ring_0 f) /\ ~(d' = ring_0 f) /\
        ring_mul f (ring_of_num f 1728) d =
        ring_sub f (ring_pow f c4 3) (ring_pow f c6 2) /\
        ring_mul f (ring_of_num f 1728) d' =
        ring_sub f (ring_pow f c4' 3) (ring_pow f c6' 2) /\
        ring_div f (ring_pow f c4 3) d = ring_div f (ring_pow f c4' 3) d' /\
        ~(ring_div f (ring_pow f c4 3) d = ring_0 f) /\
        ~(ring_div f (ring_pow f c4 3) d = ring_of_num f 1728)
        ==> ~(c4 = ring_0 f) /\ ~(c6 = ring_0 f) /\
            ~(c4' = ring_0 f) /\ ~(c6' = ring_0 f) /\
            ring_mul f (ring_pow f c4 3) (ring_pow f c6' 2) =
            ring_mul f (ring_pow f c4' 3) (ring_pow f c6 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f c4 3) d' = ring_mul f (ring_pow f c4' 3) (d:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_pow f c4 3:A`; `d:A`;
                   `ring_pow f c4' 3:A`; `d':A`] FIELD_DIV_EQ_DIV) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c4 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_div f (ring_pow f (ring_0 f) 3) d = ring_0 (f:A ring))` THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c4' = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul f (ring_pow f c4 3) d' =
      ring_mul f (ring_pow f (ring_0 f) 3) (d:A)` THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; FIELD_POW_EQ_0;
                 ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c6 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_div f (ring_pow f c4 3) d = ring_of_num f 1728:A)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_pow f c4 3:A`; `d:A`;
                   `ring_of_num f 1728:A`] FIELD_DIV_EQ_RMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_mul f (ring_of_num f 1728) d =
      ring_sub f (ring_pow f c4 3) (ring_pow f (ring_0 f) 2):A` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c6' = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_div f (ring_pow f c4 3) d = ring_of_num f 1728:A)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_pow f c4' 3:A`; `d':A`;
                   `ring_of_num f 1728:A`] FIELD_DIV_EQ_RMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_mul f (ring_of_num f 1728) d' =
      ring_sub f (ring_pow f c4' 3) (ring_pow f (ring_0 f) 2):A` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul f (ring_of_num f 1728) d =
     ring_sub f (ring_pow f c4 3) (ring_pow f c6 2):A`;
    `ring_mul f (ring_of_num f 1728) d' =
     ring_sub f (ring_pow f c4' 3) (ring_pow f c6' 2):A`;
    `ring_mul f (ring_pow f c4 3) d' = ring_mul f (ring_pow f c4' 3) (d:A)`]
  THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT DISCH_TAC THEN RING_TAC);;

let TWS_JINV_FACTS = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        ec_jinv(f,a1,a2,a3,a4,a6) = ec_jinv(f,b1,b2,b3,b4,b6) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728)
        ==> ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ~(ec_c6(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ~(ec_c4(f,b1,b2,b3,b4,b6) = ring_0 f) /\
            ~(ec_c6(f,b1,b2,b3,b4,b6) = ring_0 f) /\
            ring_mul f (ring_pow f (ec_c4(f,a1,a2,a3,a4,a6)) 3)
                       (ring_pow f (ec_c6(f,b1,b2,b3,b4,b6)) 2) =
            ring_mul f (ring_pow f (ec_c4(f,b1,b2,b3,b4,b6)) 3)
                       (ring_pow f (ec_c6(f,a1,a2,a3,a4,a6)) 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_jinv] THEN STRIP_TAC THEN
  MATCH_MP_TAC TWS_JINV_CORE THEN
  MAP_EVERY EXISTS_TAC [`ec_disc(f,a1,a2,a3,a4,a6):A`;
                        `ec_disc(f,b1,b2,b3,b4,b6):A`] THEN
  ASM_SIMP_TAC[EC_C_RELATION] THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* The twist parameter q = c6 c4' / (c6' c4): c4 = q^2 c4', c6 = q^3 c6'.    *)

let TWS_PARAM_EQS = prove
 (`!(f:A ring) c4 c6 c4' c6'.
        field f /\
        c4 IN ring_carrier f /\ c6 IN ring_carrier f /\
        c4' IN ring_carrier f /\ c6' IN ring_carrier f /\
        ~(c4 = ring_0 f) /\ ~(c6 = ring_0 f) /\
        ~(c4' = ring_0 f) /\ ~(c6' = ring_0 f) /\
        ring_mul f (ring_pow f c4 3) (ring_pow f c6' 2) =
        ring_mul f (ring_pow f c4' 3) (ring_pow f c6 2)
        ==> ring_mul f
              (ring_pow f
                (ring_div f (ring_mul f c6 c4') (ring_mul f c6' c4)) 2)
              c4' = c4 /\
            ring_mul f
              (ring_pow f
                (ring_div f (ring_mul f c6 c4') (ring_mul f c6' c4)) 3)
              c6' = c6`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The twist as a composite of changes of variables.                         *)
(* ------------------------------------------------------------------------- *)

(* The short form (0,0,0,-27 c4,-54 c6), with an admissible change.          *)

let TWS_SHORT_COV = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ?u r s t.
              (u,r,s,t) IN ec_covs f /\
              ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) =
              (f,ring_0 f,ring_0 f,ring_0 f,
               ring_neg f
                (ring_mul f (ring_of_num f 27) (ec_c4(f,a1,a2,a3,a4,a6))),
               ring_neg f
                (ring_mul f (ring_of_num f 54) (ec_c6(f,a1,a2,a3,a4,a6))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
   (SPECL [`f:A ring`; `1:num`; `1:num`] FIELD_OF_NUM_NZ23)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `v = ring_inv f (ring_of_num f 6):A` THEN
  SUBGOAL_THEN
   `v IN ring_carrier f /\ ~(v = ring_0 f) /\
    ring_mul f (ring_of_num f 6) v = ring_1 (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_INV_EQ_0; FIELD_MUL_RINV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`v:A`;
    `ring_neg f (ring_mul f (ring_of_num f 3)
      (ring_mul f (ring_pow f v 2) (ec_b2(f,a1,a2,a3,a4,a6)))):A`;
    `ring_neg f (ring_mul f (ring_of_num f 3) (ring_mul f v a1)):A`;
    `ring_mul f (ring_of_num f 9)
      (ring_mul f (ring_pow f v 3)
        (ring_sub f
          (ring_add f (ring_pow f a1 3)
            (ring_mul f (ring_of_num f 4) (ring_mul f a1 a2)))
          (ring_mul f (ring_of_num f 12) a3))):A`] THEN
  ASM_SIMP_TAC[EC_SHORT_FORM_COV; IN_EC_COVS] THEN
  REWRITE_TAC[ec_b2] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* The scaling (u,0,0,0) on a short form, with u^2 = z.                      *)

let TWS_COV_SCALE_SHORT = prove
 (`!f A B A' B' u z:A.
        field f /\ A' IN ring_carrier f /\ B' IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\
        ring_pow f u 2 = z /\
        ring_mul f (ring_pow f z 2) A' = A /\
        ring_mul f (ring_pow f z 3) B' = B
        ==> ec_cov(f,ring_0 f,ring_0 f,ring_0 f,A,B)
                  (u,ring_0 f,ring_0 f,ring_0 f) =
            (f,ring_0 f,ring_0 f,ring_0 f,A',B')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && is_var(rhs(concl th))))) THEN
  REWRITE_TAC[ec_cov; PAIR_EQ] THEN REPEAT CONJ_TAC THEN COV_RING_TAC);;

(* The composite: the change (u',r',t',w') to the short form of E, the       *)
(* scaling by s with s^2 = h q and the change (u,r,t,w) from the short       *)
(* form of E' to E', the latter two pushed to l.                             *)

let TWS_TWIST_CORE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 A' B' q s
    u r t w u' r' t' w'.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        A' IN ring_carrier k /\ B' IN ring_carrier k /\ q IN ring_carrier k /\
        (u,r,t,w) IN ec_covs k /\ (u',r',t',w') IN ec_covs k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u',r',t',w') =
        (k,ring_0 k,ring_0 k,ring_0 k,ring_mul k (ring_pow k q 2) A',
         ring_mul k (ring_pow k q 3) B') /\
        ec_cov(k,ring_0 k,ring_0 k,ring_0 k,A',B') (u,r,t,w) =
        (k,b1,b2,b3,b4,b6) /\
        s IN ring_carrier l /\ ~(s = ring_0 l) /\ ring_pow l s 2 = h q
        ==> ec_cov(ec_cov(ec_cov(l,h a1,h a2,h a3,h a4,h a6)
                                (h u',h r',h t',h w'))
                         (s,ring_0 l,ring_0 l,ring_0 l))
                  (h u,h r,h t,h w) =
            (l,h b1,h b2,h b3,h b4,h b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_0 k:A) IN ring_carrier k` ASSUME_TAC THENL
   [REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_mul k (ring_pow k q 2) A':A`;
                 `ring_mul k (ring_pow k q 3) B':A`;
                 `u':A`; `r':A`; `t':A`; `w':A`] QGB_COV_SETTING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_0 k:A`;
                 `ring_0 k:A`; `ring_0 k:A`; `A':A`; `B':A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `t:A`; `w:A`] QGB_COV_SETTING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_0 k) = ring_0 l /\
    h (ring_mul k (ring_pow k q 2) A') =
    ring_mul l (ring_pow l (h q) 2) (h A') /\
    h (ring_mul k (ring_pow k q 3) B') =
    ring_mul l (ring_pow l (h q) 3) (h B') /\
    h A' IN ring_carrier l /\ h B' IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM((fun hth ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 hth;
                   MATCH_MP RING_HOMOMORPHISM_MUL hth;
                   MATCH_MP RING_HOMOMORPHISM_POW hth; RING_POW]) o
      check (fun th -> concl th = `ring_homomorphism(k:A ring,l:B ring) h`))
    THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TWS_COV_SCALE_SHORT THEN
  EXISTS_TAC `(h:A->B) q` THEN ASM_REWRITE_TAC[]);;

let EC_TWIST_OF_JINV_EQ = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 s.
        field k /\ field l /\ ring_homomorphism(k,l) h /\
        ~(ring_char k = 2) /\ ~(ring_char k = 3) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        ec_jinv(k,a1,a2,a3,a4,a6) = ec_jinv(k,b1,b2,b3,b4,b6) /\
        ~(ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_jinv(k,a1,a2,a3,a4,a6) = ring_of_num k 1728) /\
        s IN ring_carrier l /\
        ring_pow l s 2 =
        h(ring_div k
           (ring_mul k (ec_c6(k,a1,a2,a3,a4,a6)) (ec_c4(k,b1,b2,b3,b4,b6)))
           (ring_mul k (ec_c6(k,b1,b2,b3,b4,b6)) (ec_c4(k,a1,a2,a3,a4,a6))))
        ==> ~(s = ring_0 l) /\
            ?u r t w u' r' t' w'.
              (u,r,t,w) IN ec_covs k /\ (u',r',t',w') IN ec_covs k /\
              ec_cov(ec_cov(ec_cov(l,h a1,h a2,h a3,h a4,h a6)
                                  (h u',h r',h t',h w'))
                           (s,ring_0 l,ring_0 l,ring_0 l))
                    (h u,h r,h t,h w) =
              (l,h b1,h b2,h b3,h b4,h b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] TWS_JINV_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ABBREV_TAC `c4 = ec_c4(k,a1,a2,a3,a4,a6):A` THEN
  ABBREV_TAC `c6 = ec_c6(k,a1,a2,a3,a4,a6):A` THEN
  ABBREV_TAC `c4' = ec_c4(k,b1,b2,b3,b4,b6):A` THEN
  ABBREV_TAC `c6' = ec_c6(k,b1,b2,b3,b4,b6):A` THEN
  SUBGOAL_THEN
   `(c4:A) IN ring_carrier k /\ c6 IN ring_carrier k /\
    c4' IN ring_carrier k /\ c6' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c4"; "c6"; "c4'"; "c6'"] THEN
    REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c4:A`; `c6:A`; `c4':A`; `c6':A`]
    TWS_PARAM_EQS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = ring_div k (ring_mul k c6 c4') (ring_mul k c6' c4):A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_pow k (ring_0 k) 2) c4' = (c4:A)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) q = ring_0 l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = ring_0 (l:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow l (ring_0 l) 2 = (h:A->B) q` THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    TWS_SHORT_COV) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u':A`; `r':A`; `t':A`; `w':A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    TWS_SHORT_COV) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `r0:A`; `t0:A`; `w0:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?u r t w. ec_cov_inv k (u0,r0,t0,w0) = (u:A,r,t,w)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_cov_inv; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `(u0,r0,t0,w0):A#A#A#A`] EC_COV_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `t:A`; `w:A`;
                        `u':A`; `r':A`; `t':A`; `w':A`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `ring_neg k (ring_mul k (ring_of_num k 27) c4'):A`;
    `ring_neg k (ring_mul k (ring_of_num k 54) c6'):A`;
    `q:A`; `s:B`; `u:A`; `r:A`; `t:A`; `w:A`;
    `u':A`; `r':A`; `t':A`; `w':A`] TWS_TWIST_CORE) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul k (ring_pow k q 2) c4' = (c4:A)`;
    `ring_mul k (ring_pow k q 3) c6' = (c6:A)`] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve has no nonzero rational p-torsion point.                   *)
(* The image of a rational point in an algebraic closure of Q is             *)
(* Galois-fixed.                                                             *)
(* ------------------------------------------------------------------------- *)

(* An algebraic closure of Q in the Q-bar setting.                           *)

let TWS_QBAR_EXISTS = prove
 (`?(l:(real#num)ring) h.
        algebraically_closed_field l /\ ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\
        ring_monomorphism(rational_field,l) h /\
        (!m. h(real_of_int m) = ring_of_int l m) /\
        (!g x. g IN group_carrier
                     (galois_group(subfield_generated l {},l) I) /\
               rational x
               ==> g(h x) = h x)`,
  MP_TAC(ISPEC `rational_field` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:(real#num)ring` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:real->real#num` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`l:(real#num)ring`; `h:real->real#num`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(real#num)ring`; `h:real->real#num`]
    GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `galois_extension(rational_field,l) (h:real->real#num)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_ALGEBRAIC_CLOSURE_GALOIS THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated l {},l)
                    (I:real#num->real#num)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real->real#num`; `rational_field`; `l:(real#num)ring`;
                   `ring_carrier(subfield_generated l {}):
                    real#num->bool`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; SUBSET_REFL];
    ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`g:real#num->real#num`; `x:real`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->real#num`; `g:real#num->real#num`;
                 `rational_field`; `l:(real#num)ring`; `x:real`]
    GALOIS_GROUP_FIXES) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD]);;

let FREY_TORSION_RATIONAL_ZERO_Q = prove
 (`!a b c p a1 a2 a3 a4 a6 R.
        frey_package (a,b,c,p) /\ frey_curve (a,b,c,p) = (a1,a2,a3,a4,a6) /\
        R IN ec_tors (rational_field,a1,a2,a3,a4,a6) p
        ==> R = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?A1 A2 A3 A4 A6. frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[frey_curve_int; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> is_eq(concl th) && is_var(lhs(concl th))))) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `R:(real#real)option = NONE` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?x y. R = SOME(x:real,y:real)`
  (CHOOSE_THEN (CHOOSE_THEN SUBST_ALL_TAC)) THENL
   [MP_TAC(ISPEC `R:(real#real)option` (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) = ring_0 rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RATIONAL_FIELD_OF_INT] THEN
    MATCH_MP_TAC GXA_EC_DISC_INT THEN
    ASM_REWRITE_TAC[RING_CHAR_RATIONAL_FIELD];
    ALL_TAC] THEN
  X_CHOOSE_THEN `l:(real#num)ring` (X_CHOOSE_THEN `h:real->real#num`
    STRIP_ASSUME_TAC) TWS_QBAR_EXISTS THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`l:(real#num)ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                 `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `SOME((h:real->real#num) x,h y)`]
    FREY_TORSION_RATIONAL_ZERO) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:(real#num)ring`; `h:real->real#num`;
                   `real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                   `real_of_int A4`; `real_of_int A6`; `p:num`]
      EC_TORSION_MAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_REAL_OF_INT] THEN
    DISCH_THEN(MP_TAC o SPEC `SOME(x:real,y:real)` o
      REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1) THEN
    REWRITE_TAC[ec_tors; ec_map] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `SOME(x:real,y:real) IN
      ec_tors (rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
               real_of_int A4,real_of_int A6) p` THEN
    REWRITE_TAC[ec_tors];
    X_GEN_TAC `g:real#num->real#num` THEN DISCH_TAC THEN
    REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
    UNDISCH_TAC
     `SOME(x:real,y:real) IN
      ec_tors (rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
               real_of_int A4,real_of_int A6) p` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve; IN_RATIONAL_FIELD] THEN
    STRIP_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Slopes and torsion levels near the node.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Shallow points at any singular centre (x0,y0) in v (F_x = F_y = 0 there): *)
(* s = Y / X satisfies s^2 + a1 s - (a2 + 3 x0) = X - F0 / X^2, so s is      *)
(* integral and close to a tangent slope (the proof of EC_NODE_SLOPE_SHALLOW *)
(* uses neither b2 + 12 x0 a unit nor F0 in m).                              *)
(* ------------------------------------------------------------------------- *)

let EC_NODE_SLOPE_SHALLOW_GEN = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        x0 IN v /\ y0 IN v /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x x0) 2) IN m
        ==> ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
            ring_sub k y y0 IN m /\
            ring_sub k
             (ring_add k
               (ring_pow k (ring_div k (ring_sub k y y0) (ring_sub k x x0)) 2)
               (ring_mul k (ring_of_int k A1)
                  (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
             (ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0))
            IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x:A`; `y:A`]
    MRA_CENTRED) THEN
  ASM_REWRITE_TAC[RING_OF_INT; GSYM ec_centre_value] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_centre_value] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC `F0 = ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)` THEN
  SUBGOAL_THEN `~(ring_sub k x x0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN ring_carrier k /\
                ring_sub k y y0 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP RING_INV_POW (ASSUME
   `ring_sub k x x0 IN ring_carrier (k:A ring)`)]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x x0:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x x0:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `X = ring_sub k x (x0:A)` THEN
  ABBREV_TAC `Y = ring_sub k y (y0:A)` THEN
  ABBREV_TAC `w = ring_inv k (X:A)` THEN
  ABBREV_TAC `a1 = ring_of_int k A1:A` THEN
  ABBREV_TAC
   `c = ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0):A` THEN
  SUBGOAL_THEN `(a1:A) IN v /\ (c:A) IN v /\ (X:A) IN v`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN EXPAND_TAC "c" THEN REPEAT CONJ_TAC THEN
    MRA_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a1:A) IN ring_carrier k /\ (c:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k (ring_mul k Y w) 2)
                           (ring_mul k a1 (ring_mul k Y w))) c =
    ring_sub k X (ring_mul k F0 (ring_pow k w 2)):A`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul k X w = ring_1 k:A` THEN
    UNDISCH_TAC
     `ring_add k
       (ring_sub k
         (ring_sub k (ring_add k (ring_pow k Y 2)
                                 (ring_mul k a1 (ring_mul k X Y)))
                     (ring_mul k c (ring_pow k X 2)))
         (ring_pow k X 3)) F0 = ring_0 k:A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k Y w IN (v:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_MONIC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`; `a1:A`;
      `ring_neg k (ring_add k c (ring_sub k X
                    (ring_mul k F0 (ring_pow k w 2)))):A`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sub k (ring_add k (ring_pow k (ring_mul k Y w) 2)
                             (ring_mul k a1 (ring_mul k Y w))) c =
      ring_sub k X (ring_mul k F0 (ring_pow k w 2)):A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `Y = ring_mul k (ring_mul k Y w) X:A` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul k X w = ring_1 k:A` THEN ZCC_PURE_RING_TAC;
      MRA_MEM_TAC];
    MRA_MEM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Inertia elements fixing such a centre keep the level and the branch of a  *)
(* shallow point (the proof of EC_INERTIA_LEVEL_BRANCH).                     *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_LEVEL_BRANCH_GEN = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 g x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        x0 IN v /\ y0 IN v /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        g IN
        group_carrier (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v)
                        m) /\
        g x0 = x0 /\ g y0 = y0 /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
         (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x x0) 2) IN m
        ==> ring_div k (ring_sub k (g x) x0) (ring_sub k x x0) IN v /\
            ~(ring_div k (ring_sub k (g x) x0) (ring_sub k x x0) IN m) /\
            ring_sub k (ring_div k (ring_sub k (g y) y0) (ring_sub k (g x) x0))
                       (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x0 = g(ring_sub k x x0) /\
    ring_sub k ((g:A->A) y) y0 = g(ring_sub k y y0)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\ ~(ring_sub k x x0 = ring_0 k:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                 `ring_sub k x x0:A`] EC_DECOMPOSITION_RATIO_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_sub k y y0:A`; `ring_sub k x x0:A`]) THEN
  ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Torsion of odd order near the node. A point R of E[n] near the node has   *)
(* an order d modulo E_0: d R is in E_0, the multiples t R, 0 < t < d, are   *)
(* not, and d divides n. The level calculus of EC_MULT_TORSION_LEVEL then    *)
(* runs with d in place of the prime l (PMF_TORSION_W, which only uses       *)
(* l R in E_0 at the end).                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Arithmetic: odd numbers, and scaling a level relation.                    *)
(* ------------------------------------------------------------------------- *)

let MLV_ODD_GE3 = prove
 (`!l. ODD l /\ ~(l = 1) ==> 3 <= l`,
  GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(l = 1)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    UNDISCH_TAC `~(m = 0)` THEN ARITH_TAC]);;

let MLV_ODD_NDIV = prove
 (`!l t. ODD l /\ 0 < t /\ t < l ==> ~(l divides t) /\ ~(l divides t * 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `~p /\ (q ==> p) ==> ~p /\ ~q`) THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `0 < t` THEN UNDISCH_TAC `(t:num) < l` THEN ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `2` THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[COPRIME_2]]);;

let MLV_LEVEL_SCALE = prove
 (`!a b d j c. &d * a = &j * b ==> &(d * c) * a = &(c * j) * b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `( * ) (&c:real)`) THEN REAL_ARITH_TAC);;

let MLV_ODD_BOUND = prove
 (`!c d j. 1 <= j /\ 2 * j < d /\ ~(c = 0)
           ==> 1 <= c * j /\ 2 * (c * j) < d * c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; MULT_EQ_0] THEN
    UNDISCH_TAC `1 <= j` THEN UNDISCH_TAC `~(c = 0)` THEN ARITH_TAC;
    SUBGOAL_THEN `2 * (c * j) = c * (2 * j) /\ (d:num) * c = c * d`
     (fun th -> REWRITE_TAC[th]) THENL
     [ARITH_TAC; ASM_REWRITE_TAC[LT_MULT_LCANCEL]]]);;

(* ------------------------------------------------------------------------- *)
(* The exponents n with x^n in a normal subgroup h are the multiples of the  *)
(* order of the coset of x.                                                  *)
(* ------------------------------------------------------------------------- *)

let MLV_POW_IN_SUBGROUP = prove
 (`!G h (x:A).
        h normal_subgroup_of G /\ x IN group_carrier G
        ==> ?d. !n. group_pow G x n IN h <=> d divides n`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `group_element_order (quotient_group G h) (right_coset G h (x:A))` THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `x:A`; `n:num`]
    QUOTIENT_GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_POW_EQ_ID THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For R in E[n], the multiples of R in E_0 are the s R with d | s, for some *)
(* d (E_0[n] is a subgroup, ORF_ZERO_TORS_SUBGROUP).                         *)
(* ------------------------------------------------------------------------- *)

let MLV_ZC_ORDER = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m n R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n
        ==> ?d. !s. ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                     (group_pow
                       (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) R s) <=>
                    d divides s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `n:num`]
    ORF_ZERO_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(R:(A#A)option) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(R:(A#A)option) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[IN] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int (k:A ring) A6) n /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`;
    `R:(A#A)option`] MLV_POW_IN_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_EC_GROUP;
                 RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)) R s IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) n`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* PMF_TORSION_SHALLOW for any odd l in place of an odd prime: if the       *)
(* multiples of R in E_0 are the s R with l | s, the t R with 0 < t < l are  *)
(* shallow points near the node (t R and 2 t R are outside E_0).             *)
(* ------------------------------------------------------------------------- *)

let MLV_TORSION_SHALLOW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l R t.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ODD l /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        (!s. ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
              (group_pow
                (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
                R s) <=>
             l divides s) /\
        0 < t /\ t < l
        ==> ?x y. group_pow
                   (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) R t = SOME(x,y) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (SOME(x,y)) /\
                  ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) /\
                  ring_sub k x x0 IN m /\ ~(x = x0) /\
                  &0 < w(ring_sub k x x0) /\
                  &2 * w(ring_sub k x x0) <
                  w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "zc") STRIP_ASSUME_TAC))))))))))))) THEN
  MP_TAC(ISPECL [`l:num`; `t:num`] MLV_ODD_NDIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
      (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)) R t) /\
    ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
      (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)) R (t * 2))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "zc" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "zc" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = group_pow
         (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                   ring_of_int k A3,ring_of_int k A4,
                   ring_of_int (k:A ring) A6)) R t` THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) P`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(P:(A#A)option) IN
      group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6))`
    MP_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN];
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P:(A#A)option)` THEN
  UNDISCH_TAC
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) P` THEN
  UNDISCH_TAC
   `group_pow
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,
               ring_of_int k A3,ring_of_int k A4,
               ring_of_int (k:A ring) A6)) R t = P` THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_div k (ring_pow k (ring_sub k x x0) 2)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
        (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) R (t * 2))` THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; IN] THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`] GROUP_POW_2) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_ZERO_COMPONENT_ADD_ANTIPODAL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = x0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_div k (ring_pow k (ring_sub k x0 x0) 2)
         (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (K ALL_TAC)))) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "m" (MP_TAC o SPEC `ring_sub k x x0:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_div k (ring_pow k (ring_sub k x x0) 2)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN (v:A->bool))` THEN
  REMOVE_THEN "divv" (MP_TAC o SPECL
   [`ring_pow k (ring_sub k x x0) 2:A`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PMF_TORSION_W for any odd l <> 1 in place of an odd prime: a point T     *)
(* near the node whose multiples in E_0 are the s T with l | s is shallow    *)
(* and l w(X) = j w(F0) with 1 <= j, 2 j < l.                                *)
(* ------------------------------------------------------------------------- *)

let MLV_TORSION_W = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ODD l /\ ~(l = 1) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        (!s. ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
              (group_pow
                (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6))
                (SOME(x,y)) s) <=>
             l divides s) /\
        ring_sub k x x0 IN m
        ==> ~(x = x0) /\ &0 < w(ring_sub k x x0) /\
            &2 * w(ring_sub k x x0) <
            w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
            ?j. 1 <= j /\ 2 * j < l /\
                &l * w(ring_sub k x x0) =
                &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zc")
    ASSUME_TAC)))))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `3 <= l` ASSUME_TAC THENL
   [MATCH_MP_TAC MLV_ODD_GE3 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. 0 < t /\ t < l
        ==> ?x' y'. group_pow
                     (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) (SOME(x,y)) t =
                    SOME(x',y') /\
                    ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) (SOME(x',y')) /\
                    ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                      (SOME(x',y')) /\
                    ring_sub k x' x0 IN m /\ ~(x' = x0) /\
                    &0 < w(ring_sub k x' x0) /\
                    &2 * w(ring_sub k x' x0) <
                    (w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  (LABEL_TAC "sh") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLV_TORSION_SHALLOW THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `l:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) (SOME(x:A,y:A)) l)`
  ASSUME_TAC THENL
   [REMOVE_THEN "zc" (fun th -> REWRITE_TAC[th; DIVIDES_REFL]);
    REMOVE_THEN "zc" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x,y)) /\
    SOME(x,y) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
  USE_THEN "sh" (MP_TAC o SPEC `1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)`;
                 `SOME(x:A,y:A)`] GROUP_POW_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t. 1 <= t /\ t < l
        ==> ?x' y' e.
              group_pow
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)) (SOME(x,y)) t = SOME(x',y') /\
              (if ring_sub k
                   (ring_div k (ring_sub k y' y0) (ring_sub k x' x0))
                   (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN m
               then w(ring_sub k x' x0)
               else w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) -
                    w(ring_sub k x' x0)) =
              &t * (w:A->real)(ring_sub k x x0) -
              &e * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  (LABEL_TAC "ind") THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ARITH_RULE `~(1 <= 0)`]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    ASM_CASES_TAC `t = 0` THENL
     [MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `0`] THEN
      ASM_REWRITE_TAC[group_pow; ec_add] THEN
      SUBGOAL_THEN
       `ring_div k (ring_sub k y y0) (ring_sub k x x0) IN
        ring_carrier (k:A ring)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; ARITH_RULE `SUC 0 = 1`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      can (term_match [] `1 <= t /\ t < l`) (lhand(concl th)))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN UNDISCH_TAC `~(t = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
      (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "ih"))))) THEN
    USE_THEN "sh" (MP_TAC o SPEC `t:num`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN UNDISCH_TAC `~(t = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]) THEN
    USE_THEN "sh" (MP_TAC o SPEC `SUC t`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SUC t < l` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
       (SOME(x,y)) (SOME(x2,y2)) = SOME(x3,y3)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (term_match [] `group_pow G P (SUC t) = SOME(x3:A,y3:A)`)
        (concl th))) THEN
      ASM_REWRITE_TAC[group_pow];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `w:A->real`; `x:A`; `y:A`; `x2:A`; `y2:A`;
                   `x3:A`; `y3:A`] MRE_STEP) THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "ih" MP_TAC THEN
    ASM_CASES_TAC
     `ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                 (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN
      (m:A->bool)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `SUC e`];
      MAP_EVERY EXISTS_TAC [`x3:A`; `y3:A`; `e:num`]] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ind" (MP_TAC o SPEC `l - 1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A`
    (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "lev"))))) THEN
  USE_THEN "sh" (MP_TAC o SPEC `l - 1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `3 <= l` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
   (fun th -> rand(concl th) = `SOME(x2:A,y2:A)`)) THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring)) /\
    ring_sub k x2 x0 IN ring_carrier k /\
    ~(ring_sub k x2 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (LABEL_TAC "divm")))) THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [USE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `x:A`; `y:A`] MRE_NEG_BRANCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) (SOME(x,y)) l) /\
    ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6)
     (SOME(x,ring_neg k (ring_add k y (ring_add k
        (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)) (SOME(x:A,y:A)) l IN
        group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6))`
      MP_TAC THENL
       [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN]];
      MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                     `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                     `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
      ASM_REWRITE_TAC[ec_neg]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6)
     (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int (k:A ring) A6)) (SOME(x,y)) l)
     (SOME(x,ring_neg k (ring_add k y (ring_add k
        (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3))))) =
    SOME(x2,y2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`; `l:num`] PMF_GROUP_POW_PRED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `3 <= l` THEN ARITH_TAC;
      ASM_REWRITE_TAC[ec_neg]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`;
                 `group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) (SOME(x:A,y:A)) l`;
                 `x:A`;
                 `ring_neg k (ring_add k y (ring_add k
                    (ring_mul k (ring_of_int k A1) x)
                    (ring_of_int k A3))):A`]
    EC_LEVEL_ADD_ZERO_COMPONENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1]) THEN
  SUBGOAL_THEN `(w:A->real)(ring_sub k x2 x0) = w(ring_sub k x x0)`
  ASSUME_TAC THENL
   [MAP_EVERY (fun lab -> REMOVE_THEN lab (MP_TAC o SPECL
      [`ring_sub k x2 x0:A`; `ring_sub k x x0:A`])) ["divv"; "divm"] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))
                 (ring_div k (ring_sub k y y0) (ring_sub k x x0)) IN
      (m:A->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_div k (ring_sub k (ring_neg k (ring_add k y (ring_add k
         (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3)))) y0)
         (ring_sub k x x0):A`;
      `ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0):A`;
      `ring_div k (ring_sub k y y0) (ring_sub k x x0):A`] MRE_M_TRANS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_DIV THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "lev" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `3 <= l ==> 1 <= l`] THEN
  DISCH_TAC THEN EXISTS_TAC `e + 1` THEN
  SUBGOAL_THEN
   `&l * (w:A->real)(ring_sub k x x0) =
    &(e + 1) * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[ARITH_RULE `1 <= e + 1`]] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC MRE_LEVEL_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`(w:A->real)(ring_sub k x x0)`;
    `(w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`] THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH_RULE `1 <= e + 1`]);;

(* ------------------------------------------------------------------------- *)
(* The target: for odd n > 1, an n-torsion point near the node has X^n ~     *)
(* Delta^j with 1 <= j, 2 j < n. With d the order of R modulo E_0 (d | n, d  *)
(* odd, d <> 1 as R is outside E_0), MLV_TORSION_W gives d w(X) = j w(F0),   *)
(* so n w(X) = (n / d) j w(F0), and w(Delta) = w(F0).                        *)
(* ------------------------------------------------------------------------- *)

let EC_MULT_TORSION_LEVEL_ODD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 n x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ODD n /\ 1 < n /\ ~(q divides n) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                      n /\ ring_sub k x x0 IN m
        ==> ~(x = x0) /\
            ring_div k (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
             (ring_pow k (ring_sub k x x0) 2)
            IN m /\
            ?j. 1 <= j /\ 2 * j < n /\
                ring_div k (ring_pow k (ring_sub k x x0) n)
                           (ring_pow k
                             (ring_of_int k
                               (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                             j) IN v /\
                ~(ring_div k (ring_pow k (ring_sub k x x0) n)
                             (ring_pow k
                               (ring_of_int k
                                 (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                               j) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM] o
    check (fun th -> can (term_match []
      `SOME(x:A,y:A) IN ec_tors (E:A ring#A#A#A#A#A) (n:num)`)
      (concl th))) THEN
  SUBGOAL_THEN
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `n:num`;
                 `SOME(x:A,y:A)`] MLV_ZC_ORDER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d:num` (LABEL_TAC "zc"))] THEN
  SUBGOAL_THEN `(d:num) divides n /\ ~(d divides 1)` MP_TAC THENL
   [REMOVE_THEN "zc" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x:A,y:A)`] GROUP_POW_1) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_zero_component];
    REWRITE_TAC[DIVIDES_ONE] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides] o
    check (fun th -> concl th = `(d:num) divides n`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ODD_MULT] o
    check (fun th -> concl th = `ODD(d * c)`)) THEN
  SUBGOAL_THEN `~(c = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ODD c` THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `d:num`; `x:A`; `y:A`] MLV_TORSION_W) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)))) THEN
  REMOVE_THEN "zc" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D"))) o last o CONJUNCTS) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) u = &0` ASSUME_TAC THENL
   [USE_THEN "v" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "m" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN ring_carrier k /\
    ~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) = ring_0 k) /\
    (w:A->real)(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
    w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
    USE_THEN "D" SUBST1_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`; `u:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REMOVE_THEN "D" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (LABEL_TAC "divm")))) THEN
  REMOVE_THEN "v" (K ALL_TAC) THEN REMOVE_THEN "m" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER o check
     (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `d:num`; `j:num`] MLV_ODD_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`(w:A->real)(ring_sub k x x0)`;
    `(w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`;
    `d:num`; `j:num`; `c:num`] MLV_LEVEL_SCALE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `~((d:num) * c = 0) /\ ~((c:num) * j = 0)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `1 <= c * j` THEN UNDISCH_TAC `1 < d * c` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; EXISTS_TAC `(c:num) * j` THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Velu quotients of nodal cubics, rescalings, finite rings.                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: a curve over a finite ring has finitely many points, and at       *)
(* least one (the point at infinity).                                        *)
(* ------------------------------------------------------------------------- *)

let EC_POINTS_CARD_POS = prove
 (`!(r:A ring) a1 a2 a3 a4 a6.
        FINITE(ring_carrier r)
        ==> FINITE(ec_points(r,a1,a2,a3,a4,a6)) /\
            1 <= CARD(ec_points(r,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(ec_points(r:A ring,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(NONE:(A#A)option) INSERT
                IMAGE SOME (ring_carrier r CROSS ring_carrier (r:A ring))` THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
                IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; option_INJ; PAIR_EQ;
                option_DISTINCT] THEN
    REWRITE_TAC[ISPEC `ec_points(r:A ring,a1,a2,a3,a4,a6)` IN] THEN
    REWRITE_TAC[ec_points; ec_curve] THEN MESON_TAC[];
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[ISPEC `ec_points(r:A ring,a1,a2,a3,a4,a6)` IN] THEN
    REWRITE_TAC[ec_points]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: the rescaled Velu quotient stays multiplicative at q for any      *)
(* scaling u with u^12 = p^e or u^12 p^e = 1; only v_q(u) = 0 matters.       *)
(* ------------------------------------------------------------------------- *)

(* The inverse of a unit of v is a unit of v.                                *)

let NDL_VAL_INV_UNIT = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x IN m)
        ==> ring_inv k x IN v /\ ~(ring_inv k x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_1 k = ring_mul k x (ring_inv k x:A)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    MRA_MEM_TAC]);;

(* If some power u^n (n > 0) is a unit of v, so is u.                        *)

let NDL_VAL_POW_UNIT = prove
 (`!(k:A ring) v m u n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        u IN ring_carrier k /\ ~(n = 0) /\
        ring_pow k u n IN v /\ ~(ring_pow k u n IN m)
        ==> u IN v /\ ~(u IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN v` ASSUME_TAC THENL
   [ASM_CASES_TAC `(u:A) IN v` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`]
      MRA_VAL_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 k = ring_mul k (ring_pow k (ring_inv k u) n) (ring_pow k u n:A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_INV_POW] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC FIELD_MUL_LINV THEN
      ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      MRA_MEM_TAC];
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_pow k u n IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    MRA_MEM_TAC]);;

let EC_VELU_RESCALE_MULTIPLICATIVE_UNIT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q B1 B2 B3 B4 B6 u e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        (ring_pow k u 12 = ring_pow k (ring_of_num k p) e \/
         ring_mul k (ring_pow k u 12) (ring_pow k (ring_of_num k p) e) =
         ring_1 k) /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q
             ((p - 1) DIV 2)))
          (u,ring_0 k,ring_0 k,ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,ring_of_int k B4,
         ring_of_int k B6)
        ==> (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
            ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] EC_VELU_C4_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] VMU_DISC_M) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(VMU_LABEL_TAC [""; ""; "intm"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `p:num`]
    VMU_NUM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (ring_of_num k p) e IN v /\
    ~(ring_pow k (ring_of_num k p) e IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k p IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `e:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (u:A) 12 IN v /\ ~(ring_pow k u 12 IN m)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k (ring_of_num k p) e) (ring_pow k u 12) =
      ring_1 (k:A ring)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ZCC_VAL_DIV THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `m:A->bool`; `ring_pow k (ring_of_num k p) e:A`] THEN
      ASM_SIMP_TAC[RING_POW] THEN MRA_MEM_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rhs(concl th) = `ring_1 (k:A ring)`)) THEN
      REWRITE_TAC[] THEN MRA_MEM_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`; `12`]
    NDL_VAL_POW_UNIT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`;
                 `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int (k:A ring) A6)
                   Q ((p - 1) DIV 2)`]
    (ISPEC `k:A ring` VMU_QUOTIENT_TUPLE)) THEN
  REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:A` (X_CHOOSE_THEN `b6:A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ec_c4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
    IN ring_carrier k /\
    ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
    IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN
      UNDISCH_TAC
       `ec_c4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
        IN (v:A->bool)` THEN SET_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`v SUBSET ring_carrier (k:A ring)`; `m SUBSET (v:A->bool)`;
        `ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
         IN (m:A->bool)`] THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `b4:A`; `b6:A`;
                 `u:A`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_0 k:A`] EC_COV_INVARIANTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_INT; RING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ZCC_INT_INVARIANTS; GXA_EC_DISC_INT_EQ] THEN STRIP_TAC THEN
  REMOVE_THEN "intm" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_pow k (u:A) 12`] NDL_VAL_INV_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_pow k (u:A) 4`] NDL_VAL_INV_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_pow k (u:A) 4 IN v /\ ~(ring_pow k u 4 IN m)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((u:A) IN m)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `4`] THEN
    ASM_REWRITE_TAC[];
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN CONJ_TAC] THENL
   [MRA_MEM_TAC;
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the integer identity behind Delta' = 0. With c_i the binomial     *)
(* coefficients of N, A = N^2 R1 + 6 N R2 + 6 R3 and B = N^3 R2 + 6 N^2 R3   *)
(* + 10 N R4 + 5 R5 for the integer moments R_r = N^(r+1) Q_r of the roots   *)
(* of unity (R_r = N^r c_(r+2) - sum_i N^(i-2) c_i R_(r+1-i)), we have       *)
(* 120 A = N^4 (N^4 - 1) and 60480 B = -N^6 (N^2 - 1) (10 N^4 + 31 N^2 + 31) *)
(* (by the falling factorials), so P(N,A,B) = 8 N^12 Phi = 0, where         *)
(* Phi(t,w) = t + 7 w - 47 t^2 + 8000 t^3 - 3528 t w - 21168 w^2. Over any   *)
(* ring through ring_of_int (NDL_PHI_INT).                                   *)
(* ------------------------------------------------------------------------- *)

let NDL_BINOM_REAL = prove
 (`!N. &(binom(N,2)) = (&N - &1) / (&1 + &1) * &(binom(N,1)) /\
       &(binom(N,3)) = (&N - &2) / (&2 + &1) * &(binom(N,2)) /\
       &(binom(N,4)) = (&N - &3) / (&3 + &1) * &(binom(N,3)) /\
       &(binom(N,5)) = (&N - &4) / (&4 + &1) * &(binom(N,4)) /\
       &(binom(N,6)) = (&N - &5) / (&5 + &1) * &(binom(N,5)) /\
       &(binom(N,7)) = (&N - &6) / (&6 + &1) * &(binom(N,6))`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM BINOM_BOTTOM_STEP_REAL] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[]);;

let NDL_AB_REAL = prove
 (`!N. &120 * ((((&N pow 3 * &(binom(N,3)) + &6 * &N pow 3 * &(binom(N,4))) +
      &6 * &N pow 3 * &(binom(N,5))) + &6 * &N * &(binom(N,2)) pow 3 + &18 * &N
      * &(binom(N,2)) pow 2 * &(binom(N,3))) - (((&N pow 2 * &(binom(N,2)) pow
      2 + &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,3))) + &12 * &N pow 2 *
      &(binom(N,2)) * &(binom(N,4))) + &6 * &N pow 2 * &(binom(N,3)) pow 2 + &6
      * &(binom(N,2)) pow 4)) = &N pow 8 - &N pow 4 /\
      &60480 * (((((&N pow 5 * &(binom(N,4)) + &6 * &N pow 5 * &(binom(N,5))) +
      &10 * &N pow 5 * &(binom(N,6)) + &5 * &N pow 5 * &(binom(N,7))) + (&N pow
      3 * &(binom(N,2)) pow 3 + &18 * &N pow 3 * &(binom(N,2)) pow 2 *
      &(binom(N,3))) + &30 * &N pow 3 * &(binom(N,2)) pow 2 * &(binom(N,4))) +
      ((&15 * &N pow 3 * &(binom(N,2)) pow 2 * &(binom(N,5)) + &30 * &N pow 3 *
      &(binom(N,2)) * &(binom(N,3)) pow 2) + &30 * &N pow 3 * &(binom(N,2)) *
      &(binom(N,3)) * &(binom(N,4))) + (&5 * &N pow 3 * &(binom(N,3)) pow 3 +
      &10 * &N * &(binom(N,2)) pow 5) + &25 * &N * &(binom(N,2)) pow 4 *
      &(binom(N,3))) - ((((&2 * &N pow 4 * &(binom(N,2)) * &(binom(N,3)) + &12
      * &N pow 4 * &(binom(N,2)) * &(binom(N,4))) + &20 * &N pow 4 *
      &(binom(N,2)) * &(binom(N,5)) + &10 * &N pow 4 * &(binom(N,2)) *
      &(binom(N,6))) + (&6 * &N pow 4 * &(binom(N,3)) pow 2 + &20 * &N pow 4 *
      &(binom(N,3)) * &(binom(N,4))) + &10 * &N pow 4 * &(binom(N,3)) *
      &(binom(N,5))) + ((&5 * &N pow 4 * &(binom(N,4)) pow 2 + &6 * &N pow 2 *
      &(binom(N,2)) pow 4) + &40 * &N pow 2 * &(binom(N,2)) pow 3 *
      &(binom(N,3))) + (&20 * &N pow 2 * &(binom(N,2)) pow 3 * &(binom(N,4)) +
      &30 * &N pow 2 * &(binom(N,2)) pow 2 * &(binom(N,3)) pow 2) + &5 *
      &(binom(N,2)) pow 6)) = &31 * &N pow 6 - (&10 * &N pow 12 + &21 * &N pow
      10)`,
  GEN_TAC THEN REWRITE_TAC[NDL_BINOM_REAL; BINOM_1] THEN CONJ_TAC THEN
  CONV_TAC REAL_RING);;

let NDL_P_REAL = prove
 (`!N. ((&4 * &N pow 8 * ((((&N pow 3 * &(binom(N,3)) + &6 * &N pow 3 *
      &(binom(N,4))) + &6 * &N pow 3 * &(binom(N,5))) + &6 * &N * &(binom(N,2))
      pow 3 + &18 * &N * &(binom(N,2)) pow 2 * &(binom(N,3))) - (((&N pow 2 *
      &(binom(N,2)) pow 2 + &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,3))) +
      &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,4))) + &6 * &N pow 2 *
      &(binom(N,3)) pow 2 + &6 * &(binom(N,2)) pow 4)) + &56 * &N pow 6 *
      (((((&N pow 5 * &(binom(N,4)) + &6 * &N pow 5 * &(binom(N,5))) + &10 * &N
      pow 5 * &(binom(N,6)) + &5 * &N pow 5 * &(binom(N,7))) + (&N pow 3 *
      &(binom(N,2)) pow 3 + &18 * &N pow 3 * &(binom(N,2)) pow 2 *
      &(binom(N,3))) + &30 * &N pow 3 * &(binom(N,2)) pow 2 * &(binom(N,4))) +
      ((&15 * &N pow 3 * &(binom(N,2)) pow 2 * &(binom(N,5)) + &30 * &N pow 3 *
      &(binom(N,2)) * &(binom(N,3)) pow 2) + &30 * &N pow 3 * &(binom(N,2)) *
      &(binom(N,3)) * &(binom(N,4))) + (&5 * &N pow 3 * &(binom(N,3)) pow 3 +
      &10 * &N * &(binom(N,2)) pow 5) + &25 * &N * &(binom(N,2)) pow 4 *
      &(binom(N,3))) - ((((&2 * &N pow 4 * &(binom(N,2)) * &(binom(N,3)) + &12
      * &N pow 4 * &(binom(N,2)) * &(binom(N,4))) + &20 * &N pow 4 *
      &(binom(N,2)) * &(binom(N,5)) + &10 * &N pow 4 * &(binom(N,2)) *
      &(binom(N,6))) + (&6 * &N pow 4 * &(binom(N,3)) pow 2 + &20 * &N pow 4 *
      &(binom(N,3)) * &(binom(N,4))) + &10 * &N pow 4 * &(binom(N,3)) *
      &(binom(N,5))) + ((&5 * &N pow 4 * &(binom(N,4)) pow 2 + &6 * &N pow 2 *
      &(binom(N,2)) pow 4) + &40 * &N pow 2 * &(binom(N,2)) pow 3 *
      &(binom(N,3))) + (&20 * &N pow 2 * &(binom(N,2)) pow 3 * &(binom(N,4)) +
      &30 * &N pow 2 * &(binom(N,2)) pow 2 * &(binom(N,3)) pow 2) + &5 *
      &(binom(N,2)) pow 6))) + &8000 * ((((&N pow 3 * &(binom(N,3)) + &6 * &N
      pow 3 * &(binom(N,4))) + &6 * &N pow 3 * &(binom(N,5))) + &6 * &N *
      &(binom(N,2)) pow 3 + &18 * &N * &(binom(N,2)) pow 2 * &(binom(N,3))) -
      (((&N pow 2 * &(binom(N,2)) pow 2 + &12 * &N pow 2 * &(binom(N,2)) *
      &(binom(N,3))) + &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,4))) + &6 *
      &N pow 2 * &(binom(N,3)) pow 2 + &6 * &(binom(N,2)) pow 4)) pow 3) -
      ((&94 * &N pow 4 * ((((&N pow 3 * &(binom(N,3)) + &6 * &N pow 3 *
      &(binom(N,4))) + &6 * &N pow 3 * &(binom(N,5))) + &6 * &N * &(binom(N,2))
      pow 3 + &18 * &N * &(binom(N,2)) pow 2 * &(binom(N,3))) - (((&N pow 2 *
      &(binom(N,2)) pow 2 + &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,3))) +
      &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,4))) + &6 * &N pow 2 *
      &(binom(N,3)) pow 2 + &6 * &(binom(N,2)) pow 4)) pow 2 + &14112 * &N pow
      2 * ((((&N pow 3 * &(binom(N,3)) + &6 * &N pow 3 * &(binom(N,4))) + &6 *
      &N pow 3 * &(binom(N,5))) + &6 * &N * &(binom(N,2)) pow 3 + &18 * &N *
      &(binom(N,2)) pow 2 * &(binom(N,3))) - (((&N pow 2 * &(binom(N,2)) pow 2
      + &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,3))) + &12 * &N pow 2 *
      &(binom(N,2)) * &(binom(N,4))) + &6 * &N pow 2 * &(binom(N,3)) pow 2 + &6
      * &(binom(N,2)) pow 4)) * (((((&N pow 5 * &(binom(N,4)) + &6 * &N pow 5 *
      &(binom(N,5))) + &10 * &N pow 5 * &(binom(N,6)) + &5 * &N pow 5 *
      &(binom(N,7))) + (&N pow 3 * &(binom(N,2)) pow 3 + &18 * &N pow 3 *
      &(binom(N,2)) pow 2 * &(binom(N,3))) + &30 * &N pow 3 * &(binom(N,2)) pow
      2 * &(binom(N,4))) + ((&15 * &N pow 3 * &(binom(N,2)) pow 2 *
      &(binom(N,5)) + &30 * &N pow 3 * &(binom(N,2)) * &(binom(N,3)) pow 2) +
      &30 * &N pow 3 * &(binom(N,2)) * &(binom(N,3)) * &(binom(N,4))) + (&5 *
      &N pow 3 * &(binom(N,3)) pow 3 + &10 * &N * &(binom(N,2)) pow 5) + &25 *
      &N * &(binom(N,2)) pow 4 * &(binom(N,3))) - ((((&2 * &N pow 4 *
      &(binom(N,2)) * &(binom(N,3)) + &12 * &N pow 4 * &(binom(N,2)) *
      &(binom(N,4))) + &20 * &N pow 4 * &(binom(N,2)) * &(binom(N,5)) + &10 *
      &N pow 4 * &(binom(N,2)) * &(binom(N,6))) + (&6 * &N pow 4 *
      &(binom(N,3)) pow 2 + &20 * &N pow 4 * &(binom(N,3)) * &(binom(N,4))) +
      &10 * &N pow 4 * &(binom(N,3)) * &(binom(N,5))) + ((&5 * &N pow 4 *
      &(binom(N,4)) pow 2 + &6 * &N pow 2 * &(binom(N,2)) pow 4) + &40 * &N pow
      2 * &(binom(N,2)) pow 3 * &(binom(N,3))) + (&20 * &N pow 2 *
      &(binom(N,2)) pow 3 * &(binom(N,4)) + &30 * &N pow 2 * &(binom(N,2)) pow
      2 * &(binom(N,3)) pow 2) + &5 * &(binom(N,2)) pow 6))) + &169344 *
      (((((&N pow 5 * &(binom(N,4)) + &6 * &N pow 5 * &(binom(N,5))) + &10 * &N
      pow 5 * &(binom(N,6)) + &5 * &N pow 5 * &(binom(N,7))) + (&N pow 3 *
      &(binom(N,2)) pow 3 + &18 * &N pow 3 * &(binom(N,2)) pow 2 *
      &(binom(N,3))) + &30 * &N pow 3 * &(binom(N,2)) pow 2 * &(binom(N,4))) +
      ((&15 * &N pow 3 * &(binom(N,2)) pow 2 * &(binom(N,5)) + &30 * &N pow 3 *
      &(binom(N,2)) * &(binom(N,3)) pow 2) + &30 * &N pow 3 * &(binom(N,2)) *
      &(binom(N,3)) * &(binom(N,4))) + (&5 * &N pow 3 * &(binom(N,3)) pow 3 +
      &10 * &N * &(binom(N,2)) pow 5) + &25 * &N * &(binom(N,2)) pow 4 *
      &(binom(N,3))) - ((((&2 * &N pow 4 * &(binom(N,2)) * &(binom(N,3)) + &12
      * &N pow 4 * &(binom(N,2)) * &(binom(N,4))) + &20 * &N pow 4 *
      &(binom(N,2)) * &(binom(N,5)) + &10 * &N pow 4 * &(binom(N,2)) *
      &(binom(N,6))) + (&6 * &N pow 4 * &(binom(N,3)) pow 2 + &20 * &N pow 4 *
      &(binom(N,3)) * &(binom(N,4))) + &10 * &N pow 4 * &(binom(N,3)) *
      &(binom(N,5))) + ((&5 * &N pow 4 * &(binom(N,4)) pow 2 + &6 * &N pow 2 *
      &(binom(N,2)) pow 4) + &40 * &N pow 2 * &(binom(N,2)) pow 3 *
      &(binom(N,3))) + (&20 * &N pow 2 * &(binom(N,2)) pow 3 * &(binom(N,4)) +
      &30 * &N pow 2 * &(binom(N,2)) pow 2 * &(binom(N,3)) pow 2) + &5 *
      &(binom(N,2)) pow 6)) pow 2) = &0`,
  GEN_TAC THEN MP_TAC(SPEC `N:num` NDL_AB_REAL) THEN
  SPEC_TAC(` (((&N pow 3 * &(binom(N,3)) + &6 * &N pow 3 * &(binom(N,4))) + &6
           * &N pow 3 * &(binom(N,5))) + &6 * &N * &(binom(N,2)) pow 3 + &18 *
           &N * &(binom(N,2)) pow 2 * &(binom(N,3))) - (((&N pow 2 *
           &(binom(N,2)) pow 2 + &12 * &N pow 2 * &(binom(N,2)) *
           &(binom(N,3))) + &12 * &N pow 2 * &(binom(N,2)) * &(binom(N,4))) +
           &6 * &N pow 2 * &(binom(N,3)) pow 2 + &6 * &(binom(N,2)) pow 4)`,
           `a:real`) THEN
  SPEC_TAC(` ((((&N pow 5 * &(binom(N,4)) + &6 * &N pow 5 * &(binom(N,5))) +
           &10 * &N pow 5 * &(binom(N,6)) + &5 * &N pow 5 * &(binom(N,7))) +
           (&N pow 3 * &(binom(N,2)) pow 3 + &18 * &N pow 3 * &(binom(N,2)) pow
           2 * &(binom(N,3))) + &30 * &N pow 3 * &(binom(N,2)) pow 2 *
           &(binom(N,4))) + ((&15 * &N pow 3 * &(binom(N,2)) pow 2 *
           &(binom(N,5)) + &30 * &N pow 3 * &(binom(N,2)) * &(binom(N,3)) pow
           2) + &30 * &N pow 3 * &(binom(N,2)) * &(binom(N,3)) * &(binom(N,4)))
           + (&5 * &N pow 3 * &(binom(N,3)) pow 3 + &10 * &N * &(binom(N,2))
           pow 5) + &25 * &N * &(binom(N,2)) pow 4 * &(binom(N,3))) - ((((&2 *
           &N pow 4 * &(binom(N,2)) * &(binom(N,3)) + &12 * &N pow 4 *
           &(binom(N,2)) * &(binom(N,4))) + &20 * &N pow 4 * &(binom(N,2)) *
           &(binom(N,5)) + &10 * &N pow 4 * &(binom(N,2)) * &(binom(N,6))) +
           (&6 * &N pow 4 * &(binom(N,3)) pow 2 + &20 * &N pow 4 *
           &(binom(N,3)) * &(binom(N,4))) + &10 * &N pow 4 * &(binom(N,3)) *
           &(binom(N,5))) + ((&5 * &N pow 4 * &(binom(N,4)) pow 2 + &6 * &N pow
           2 * &(binom(N,2)) pow 4) + &40 * &N pow 2 * &(binom(N,2)) pow 3 *
           &(binom(N,3))) + (&20 * &N pow 2 * &(binom(N,2)) pow 3 *
           &(binom(N,4)) + &30 * &N pow 2 * &(binom(N,2)) pow 2 * &(binom(N,3))
           pow 2) + &5 * &(binom(N,2)) pow 6)`,
           `b:real`) THEN
  CONV_TAC REAL_RING);;

let NDL_PHI_INT = prove
 (`!(f:A ring) N a b.
        a = ring_sub f
             (ring_add f
               (ring_add f
                 (ring_add f
                   (ring_mul f (ring_pow f (ring_of_num f N) 3)
                      (ring_of_num f (binom(N,3))))
                   (ring_mul f (ring_of_num f 6)
                      (ring_mul f (ring_pow f (ring_of_num f N) 3)
                         (ring_of_num f (binom(N,4))))))
                 (ring_mul f (ring_of_num f 6)
                    (ring_mul f (ring_pow f (ring_of_num f N) 3)
                       (ring_of_num f (binom(N,5))))))
               (ring_add f
                 (ring_mul f (ring_of_num f 6)
                    (ring_mul f (ring_of_num f N)
                       (ring_pow f (ring_of_num f (binom(N,2))) 3)))
                 (ring_mul f (ring_of_num f 18)
                    (ring_mul f (ring_of_num f N)
                       (ring_mul f (ring_pow f (ring_of_num f (binom(N,2))) 2)
                          (ring_of_num f (binom(N,3))))))))
             (ring_add f
               (ring_add f
                 (ring_add f
                   (ring_mul f (ring_pow f (ring_of_num f N) 2)
                      (ring_pow f (ring_of_num f (binom(N,2))) 2))
                   (ring_mul f (ring_of_num f 12)
                      (ring_mul f (ring_pow f (ring_of_num f N) 2)
                         (ring_mul f (ring_of_num f (binom(N,2)))
                            (ring_of_num f (binom(N,3)))))))
                 (ring_mul f (ring_of_num f 12)
                    (ring_mul f (ring_pow f (ring_of_num f N) 2)
                       (ring_mul f (ring_of_num f (binom(N,2)))
                          (ring_of_num f (binom(N,4)))))))
               (ring_add f
                 (ring_mul f (ring_of_num f 6)
                    (ring_mul f (ring_pow f (ring_of_num f N) 2)
                       (ring_pow f (ring_of_num f (binom(N,3))) 2)))
                 (ring_mul f (ring_of_num f 6)
                    (ring_pow f (ring_of_num f (binom(N,2))) 4)))) /\
        b = ring_sub f
             (ring_add f
               (ring_add f
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_pow f (ring_of_num f N) 5)
                        (ring_of_num f (binom(N,4))))
                     (ring_mul f (ring_of_num f 6)
                        (ring_mul f (ring_pow f (ring_of_num f N) 5)
                           (ring_of_num f (binom(N,5))))))
                   (ring_add f
                     (ring_mul f (ring_of_num f 10)
                        (ring_mul f (ring_pow f (ring_of_num f N) 5)
                           (ring_of_num f (binom(N,6)))))
                     (ring_mul f (ring_of_num f 5)
                        (ring_mul f (ring_pow f (ring_of_num f N) 5)
                           (ring_of_num f (binom(N,7)))))))
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_pow f (ring_of_num f N) 3)
                        (ring_pow f (ring_of_num f (binom(N,2))) 3))
                     (ring_mul f (ring_of_num f 18)
                        (ring_mul f (ring_pow f (ring_of_num f N) 3)
                           (ring_mul f
                             (ring_pow f (ring_of_num f (binom(N,2))) 2)
                             (ring_of_num f (binom(N,3)))))))
                   (ring_mul f (ring_of_num f 30)
                      (ring_mul f (ring_pow f (ring_of_num f N) 3)
                         (ring_mul f
                           (ring_pow f (ring_of_num f (binom(N,2))) 2)
                           (ring_of_num f (binom(N,4))))))))
               (ring_add f
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_of_num f 15)
                        (ring_mul f (ring_pow f (ring_of_num f N) 3)
                           (ring_mul f
                             (ring_pow f (ring_of_num f (binom(N,2))) 2)
                             (ring_of_num f (binom(N,5))))))
                     (ring_mul f (ring_of_num f 30)
                        (ring_mul f (ring_pow f (ring_of_num f N) 3)
                           (ring_mul f (ring_of_num f (binom(N,2)))
                              (ring_pow f (ring_of_num f (binom(N,3))) 2)))))
                   (ring_mul f (ring_of_num f 30)
                      (ring_mul f (ring_pow f (ring_of_num f N) 3)
                         (ring_mul f (ring_of_num f (binom(N,2)))
                            (ring_mul f (ring_of_num f (binom(N,3)))
                               (ring_of_num f (binom(N,4))))))))
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_of_num f 5)
                        (ring_mul f (ring_pow f (ring_of_num f N) 3)
                           (ring_pow f (ring_of_num f (binom(N,3))) 3)))
                     (ring_mul f (ring_of_num f 10)
                        (ring_mul f (ring_of_num f N)
                           (ring_pow f (ring_of_num f (binom(N,2))) 5))))
                   (ring_mul f (ring_of_num f 25)
                      (ring_mul f (ring_of_num f N)
                         (ring_mul f
                           (ring_pow f (ring_of_num f (binom(N,2))) 4)
                           (ring_of_num f (binom(N,3)))))))))
             (ring_add f
               (ring_add f
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_of_num f 2)
                        (ring_mul f (ring_pow f (ring_of_num f N) 4)
                           (ring_mul f (ring_of_num f (binom(N,2)))
                              (ring_of_num f (binom(N,3))))))
                     (ring_mul f (ring_of_num f 12)
                        (ring_mul f (ring_pow f (ring_of_num f N) 4)
                           (ring_mul f (ring_of_num f (binom(N,2)))
                              (ring_of_num f (binom(N,4)))))))
                   (ring_add f
                     (ring_mul f (ring_of_num f 20)
                        (ring_mul f (ring_pow f (ring_of_num f N) 4)
                           (ring_mul f (ring_of_num f (binom(N,2)))
                              (ring_of_num f (binom(N,5))))))
                     (ring_mul f (ring_of_num f 10)
                        (ring_mul f (ring_pow f (ring_of_num f N) 4)
                           (ring_mul f (ring_of_num f (binom(N,2)))
                              (ring_of_num f (binom(N,6))))))))
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_of_num f 6)
                        (ring_mul f (ring_pow f (ring_of_num f N) 4)
                           (ring_pow f (ring_of_num f (binom(N,3))) 2)))
                     (ring_mul f (ring_of_num f 20)
                        (ring_mul f (ring_pow f (ring_of_num f N) 4)
                           (ring_mul f (ring_of_num f (binom(N,3)))
                              (ring_of_num f (binom(N,4)))))))
                   (ring_mul f (ring_of_num f 10)
                      (ring_mul f (ring_pow f (ring_of_num f N) 4)
                         (ring_mul f (ring_of_num f (binom(N,3)))
                            (ring_of_num f (binom(N,5))))))))
               (ring_add f
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_of_num f 5)
                        (ring_mul f (ring_pow f (ring_of_num f N) 4)
                           (ring_pow f (ring_of_num f (binom(N,4))) 2)))
                     (ring_mul f (ring_of_num f 6)
                        (ring_mul f (ring_pow f (ring_of_num f N) 2)
                           (ring_pow f (ring_of_num f (binom(N,2))) 4))))
                   (ring_mul f (ring_of_num f 40)
                      (ring_mul f (ring_pow f (ring_of_num f N) 2)
                         (ring_mul f
                           (ring_pow f (ring_of_num f (binom(N,2))) 3)
                           (ring_of_num f (binom(N,3)))))))
                 (ring_add f
                   (ring_add f
                     (ring_mul f (ring_of_num f 20)
                        (ring_mul f (ring_pow f (ring_of_num f N) 2)
                           (ring_mul f
                             (ring_pow f (ring_of_num f (binom(N,2))) 3)
                             (ring_of_num f (binom(N,4))))))
                     (ring_mul f (ring_of_num f 30)
                        (ring_mul f (ring_pow f (ring_of_num f N) 2)
                           (ring_mul f
                             (ring_pow f (ring_of_num f (binom(N,2))) 2)
                             (ring_pow f (ring_of_num f (binom(N,3))) 2)))))
                   (ring_mul f (ring_of_num f 5)
                      (ring_pow f (ring_of_num f (binom(N,2))) 6)))))
        ==> ring_sub f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 4)
                    (ring_mul f (ring_pow f (ring_of_num f N) 8) a))
                 (ring_mul f (ring_of_num f 56)
                    (ring_mul f (ring_pow f (ring_of_num f N) 6) b)))
               (ring_mul f (ring_of_num f 8000) (ring_pow f a 3)))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 94)
                    (ring_mul f (ring_pow f (ring_of_num f N) 4)
                       (ring_pow f a 2)))
                 (ring_mul f (ring_of_num f 14112)
                    (ring_mul f (ring_pow f (ring_of_num f N) 2)
                       (ring_mul f a b))))
               (ring_mul f (ring_of_num f 169344) (ring_pow f b 2))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
  REWRITE_TAC[RING_OF_INT_CLAUSES] THEN AP_TERM_TAC THEN
  REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_mul_th; int_pow_th;
              int_neg_th; int_of_num_th] THEN
  REWRITE_TAC[NDL_P_REAL]);;

(* ------------------------------------------------------------------------- *)
(* Part 4: the moments of 1 / (1 - v) over the roots of unity v <> 1,        *)
(* exactly (with binomial coefficients, in every characteristic).            *)
(* ------------------------------------------------------------------------- *)

(* The hockey-stick identity in a ring.                                      *)

let NDL_HOCKEY = prove
 (`!(f:A ring) j m.
        ring_sum f (0..m) (\k. ring_of_num f (binom(k,j))) =
        ring_of_num f (binom(m + 1,j + 1))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; RING_OF_NUM] THEN
    REWRITE_TAC[ARITH_RULE `0 + 1 = SUC 0`; GSYM ADD1; binom; ADD_CLAUSES];
    ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; RING_OF_NUM; LE_0] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `SUC m + 1 = SUC(SUC m)`; GSYM ADD1; binom] THEN
    ARITH_TAC]);;

(* One step of the generating functions: shifting the exponents of a sum     *)
(* over 1..SUC j by one.                                                     *)

let NDL_FB_STEP = prove
 (`!(f:A ring) w (c:num->A) j.
        w IN ring_carrier f /\ (!i. c i IN ring_carrier f)
        ==> ring_sum f (1..SUC j)
             (\i. ring_mul f (c i)
                   (ring_mul f w
                     (ring_pow f (ring_sub f w (ring_1 f)) (SUC j - i)))) =
            ring_add f
             (ring_mul f (ring_sub f w (ring_1 f))
               (ring_sum f (1..j)
                 (\i. ring_mul f (c i)
                       (ring_mul f w
                         (ring_pow f (ring_sub f w (ring_1 f)) (j - i))))))
             (ring_mul f (c(SUC j)) w)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC j`] THEN
  SUBGOAL_THEN
   `ring_mul f (c(SUC j))
      (ring_mul f w (ring_pow f (ring_sub f w (ring_1 f)) (SUC j - SUC j)))
    IN ring_carrier (f:A ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUB_REFL; ring_pow] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o
    lhand o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= j ==> SUC j - i = SUC(j - i)`] THEN
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN
     `(c:num->A) i IN ring_carrier f /\
      ring_pow f (ring_sub f w (ring_1 f)) (j - i) IN ring_carrier f`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC `(w:A) IN ring_carrier f` THEN
    SPEC_TAC(`ring_pow f (ring_sub f w (ring_1 f)) (j - i):A`,`p:A`) THEN
    SPEC_TAC(`(c:num->A) i`,`a:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ASM_SIMP_TAC[RING_MUL_RID]]);;

(* F_j(v) = sum_{k=0}^M binom(k,j) v^k for a root of unity v <> 1 with       *)
(* v^(M+1) = 1 and w = 1 / (1 - v):                                          *)
(* F_j = - sum_{i=1}^j binom(M+1,i) w (w - 1)^(j-i).                         *)

let NDL_FB = prove
 (`!(f:A ring) v w M j.
        field f /\ v IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 f /\
        ring_pow f v (M + 1) = ring_1 f /\ ~(v = ring_1 f)
        ==> ring_sum f (0..M)
             (\k. ring_mul f (ring_of_num f (binom(k,j))) (ring_pow f v k)) =
            ring_neg f
             (ring_sum f (1..j)
               (\i. ring_mul f (ring_of_num f (binom(M + 1,i)))
                     (ring_mul f w
                       (ring_pow f (ring_sub f w (ring_1 f)) (j - i)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[binom; RING_OF_NUM_1; RING_SUM_CLAUSES_NUMSEG; ARITH_EQ;
                RING_NEG_0] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_POW] THEN
    MATCH_MP_TAC NDV_GEOM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k. ring_of_num (f:A ring) (binom(k,SUC j))`;
    `\k. ring_of_num (f:A ring) (binom(k,j))`; `M:num`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN GEN_TAC THEN
    REWRITE_TAC[GSYM ADD1; binom; RING_OF_NUM_ADD] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_of_num f (binom(k,SUC j)):A`;
                   `ring_of_num f (binom(k,j)):A`] MRC_SUB_IDS) THEN
    REWRITE_TAC[RING_OF_NUM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `w:A`;
                 `\i. ring_of_num (f:A ring) (binom(M + 1,i))`; `j:num`]
    NDL_FB_STEP) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[binom; RING_OF_NUM_0] THEN
  SUBGOAL_THEN
   `ring_sum f (1..j)
     (\i. ring_mul f (ring_of_num f (binom(M + 1,i)))
           (ring_mul f w (ring_pow f (ring_sub f w (ring_1 f)) (j - i))))
    IN ring_carrier (f:A ring) /\
    ring_of_num f (binom(M + 1,SUC j)) IN ring_carrier f`
  MP_TAC THENL [REWRITE_TAC[RING_SUM; RING_OF_NUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (1..j)
     (\i. ring_mul f (ring_of_num f (binom(M + 1,i)))
           (ring_mul f w (ring_pow f (ring_sub f w (ring_1 f)) (j - i))))
    :A`,`s:A`) THEN
  SPEC_TAC(`ring_of_num f (binom(M + 1,SUC j)):A`,`c:A`) THEN
  UNDISCH_TAC `(w:A) IN ring_carrier f` THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* The moments Q_r = sum_{l=1}^{2n} w_l (w_l - 1)^r, w_l = 1 / (1 - u^l),    *)
(* for u of order N = 2n + 1: sum_{i=1}^j binom(N,i) Q_(j-i) =               *)
(* binom(N,j+1) for j >= 1 (orthogonality against F_j).                      *)

let NDL_MOMENTS = prove
 (`!(f:A ring) u n j.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        1 <= j
        ==> ring_sum f (1..j)
             (\i. ring_mul f (ring_of_num f (binom(2 * n + 1,i)))
                   (ring_sum f (1..2 * n)
                     (\l. ring_mul f
                           (ring_inv f (ring_sub f (ring_1 f)
                                                   (ring_pow f u l)))
                           (ring_pow f
                             (ring_sub f
                               (ring_inv f (ring_sub f (ring_1 f)
                                                       (ring_pow f u l)))
                               (ring_1 f))
                             (j - i))))) =
            ring_of_num f (binom(2 * n + 1,j + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `u:A`; `n:num`; `\k. ring_of_num (f:A ring) (binom(k,j))`]
   NDV_ORTHO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN
    SUBGOAL_THEN `binom(0,j) = 0` (fun th -> REWRITE_TAC[th; RING_OF_NUM_0])
    THEN REWRITE_TAC[BINOM_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NDL_HOCKEY] THEN
  ABBREV_TAC
   `w = \l. ring_inv f (ring_sub f (ring_1 f) (ring_pow f (u:A) l))` THEN
  SUBGOAL_THEN
   `!l. 1 <= l /\ l <= 2 * n
        ==> (w:num->A) l IN ring_carrier f /\
            ring_mul f (w l) (ring_sub f (ring_1 f) (ring_pow f u l)) =
            ring_1 f /\
            ring_pow f (ring_pow f u l) (2 * n + 1) = ring_1 f /\
            ~(ring_pow f u l = ring_1 f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_pow f u l = ring_1 (f:A ring))` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_pow f (u:A) l`] NDV_W_XI) THEN
    ASM_SIMP_TAC[RING_POW] THEN STRIP_TAC THEN EXPAND_TAC "w" THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum f (1..2 * n)
     (\k. ring_sum f (0..2 * n)
           (\j'. ring_mul f (ring_of_num f (binom(j',j)))
                  (ring_pow f (ring_pow f u k) j'))) =
    ring_neg f
     (ring_sum f (1..j)
       (\i. ring_mul f (ring_of_num f (binom(2 * n + 1,i)))
             (ring_sum f (1..2 * n)
               (\l. ring_mul f ((w:num->A) l)
                     (ring_pow f (ring_sub f (w l) (ring_1 f)) (j - i))))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum f (1..2 * n)
       (\l. ring_neg f
             (ring_sum f (1..j)
               (\i. ring_mul f (ring_of_num f (binom(2 * n + 1,i)))
                     (ring_mul f ((w:num->A) l)
                       (ring_pow f (ring_sub f (w l) (ring_1 f))
                                   (j - i))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN BETA_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC NDL_FB THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_NEG o lhand o snd) THEN
    ANTS_TAC THENL [REWRITE_TAC[FINITE_NUMSEG; RING_SUM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN
    REWRITE_TAC[FINITE_NUMSEG; RING_OF_NUM; IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_sum f (1..j)
      (\i. ring_mul f (ring_of_num f (binom(2 * n + 1,i)))
            (ring_sum f (1..2 * n)
              (\l. ring_mul f ((w:num->A) l)
                    (ring_pow f (ring_sub f (w l) (ring_1 f)) (j - i)))))`;
    `ring_of_num f (binom(2 * n + 1,j + 1)):A`] RING_NEG_EQ) THEN
  REWRITE_TAC[RING_SUM; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "w" THEN REWRITE_TAC[]);;

(* Folding: 2 sum_{k=1}^n xi(u^k)^j = sum_{l=1}^{2n} (w_l (w_l - 1))^j.      *)

let NDL_FOLD = prove
 (`!(f:A ring) u n j.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f))
        ==> ring_mul f (ring_of_num f 2)
             (ring_sum f (1..n)
               (\k. ring_pow f
                     (ring_div f (ring_pow f u k)
                       (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                   2)) j)) =
            ring_sum f (1..2 * n)
             (\l. ring_pow f
                   (ring_mul f
                     (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                     (ring_sub f
                       (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                       (ring_1 f))) j)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (1..2 * n)
     (\k. ring_pow f
           (ring_div f (ring_pow f u k)
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k)) 2))
           j)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NDV_SYM_SUM THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN BETA_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `k <= 2 * n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow f u k = ring_1 (f:A ring))` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NDV_XI_SYM THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD;
                 ARITH_RULE `k <= n ==> k + (2 * n + 1) - k = 2 * n + 1`];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(ring_pow f u l = ring_1 (f:A ring))` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_pow f (u:A) l`] NDV_W_XI) THEN
    ASM_SIMP_TAC[RING_POW]]);;

(* The power sums of w (w - 1) through the moments sum w (w - 1)^r.          *)

let NDL_QSUMS = prove
 (`!(f:A ring) (w:num->A) s.
        FINITE s /\ (!l. l IN s ==> w l IN ring_carrier f)
        ==> ring_sum f s
             (\l. ring_pow f (ring_mul f (w l) (ring_sub f (w l) (ring_1 f)))
                             1) =
            ring_sum f s
             (\l. ring_mul f (w l) (ring_pow f (ring_sub f (w l) (ring_1 f))
                                               1)) /\
            ring_sum f s
             (\l. ring_pow f (ring_mul f (w l) (ring_sub f (w l) (ring_1 f)))
                             2) =
            ring_add f
             (ring_sum f s
               (\l. ring_mul f (w l)
                     (ring_pow f (ring_sub f (w l) (ring_1 f)) 2)))
             (ring_sum f s
               (\l. ring_mul f (w l)
                     (ring_pow f (ring_sub f (w l) (ring_1 f)) 3))) /\
            ring_sum f s
             (\l. ring_pow f (ring_mul f (w l) (ring_sub f (w l) (ring_1 f)))
                             3) =
            ring_add f
             (ring_sum f s
               (\l. ring_mul f (w l)
                     (ring_pow f (ring_sub f (w l) (ring_1 f)) 3)))
             (ring_add f
               (ring_mul f (ring_of_num f 2)
                 (ring_sum f s
                   (\l. ring_mul f (w l)
                         (ring_pow f (ring_sub f (w l) (ring_1 f)) 4))))
               (ring_sum f s
                 (\l. ring_mul f (w l)
                       (ring_pow f (ring_sub f (w l) (ring_1 f)) 5))))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`(w:num->A) l`,`x:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      RING_CARRIER_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`(w:num->A) l`,`x:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o
      lhand o rand o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      RING_CARRIER_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o rand o snd)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      RING_CARRIER_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      RING_CARRIER_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`(w:num->A) l`,`x:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: the final algebra. From the six moment relations                  *)
(* sum_{i=1}^j c_i q(j-i) = c_(j+1) (c_1 = N), the folds 2 s1 = q 1,         *)
(* 2 s2 = q 2 + q 3, 2 s3 = q 3 + 2 q 4 + q 5 and the integer identity       *)
(* P(N,A,B) = 0: Phi(s1 + 6 s2, 2 s2 + 10 s3) = 0 when 2 and N are nonzero.  *)
(* The moments enter through N^(r+1) q r = R_r, each step a pure identity    *)
(* or one with one or two linear hypotheses.                                 *)
(* ------------------------------------------------------------------------- *)

let NDL_CANCEL8 = prove
 (`!(f:A ring) nn x.
        field f /\ nn IN ring_carrier f /\ x IN ring_carrier f /\
        ~(nn = ring_0 f) /\ ~(ring_of_num f 2 = ring_0 f) /\
        ring_mul f (ring_of_num f 8) (ring_mul f (ring_pow f nn 12) x) =
        ring_0 f
        ==> x = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[ARITH_RULE `8 = 2 EXP 3`; RING_OF_NUM_EXP] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW; RING_MUL; RING_OF_NUM;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]);;

let NDL_PHI_ALG = prove
 (`!(f:A ring) nn c2 c3 c4 c5 c6 c7 (q:num->A) s1 s2 s3.
        field f /\
        nn IN ring_carrier f /\ c2 IN ring_carrier f /\
        c3 IN ring_carrier f /\ c4 IN ring_carrier f /\
        c5 IN ring_carrier f /\ c6 IN ring_carrier f /\
        c7 IN ring_carrier f /\ (!r. q r IN ring_carrier f) /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        s3 IN ring_carrier f /\
        ~(nn = ring_0 f) /\ ~(ring_of_num f 2 = ring_0 f) /\
        ring_mul f nn (q 0) = c2 /\
        ring_add f (ring_mul f nn (q 1)) (ring_mul f c2 (q 0)) = c3 /\
        ring_add f (ring_mul f nn (q 2))
          (ring_add f (ring_mul f c2 (q 1)) (ring_mul f c3 (q 0))) = c4 /\
        ring_add f (ring_mul f nn (q 3))
          (ring_add f (ring_mul f c2 (q 2))
             (ring_add f (ring_mul f c3 (q 1)) (ring_mul f c4 (q 0)))) = c5 /\
        ring_add f (ring_mul f nn (q 4))
          (ring_add f (ring_mul f c2 (q 3))
             (ring_add f (ring_mul f c3 (q 2))
                (ring_add f (ring_mul f c4 (q 1))
                   (ring_mul f c5 (q 0))))) = c6 /\
        ring_add f (ring_mul f nn (q 5))
          (ring_add f (ring_mul f c2 (q 4))
             (ring_add f (ring_mul f c3 (q 3))
                (ring_add f (ring_mul f c4 (q 2))
                   (ring_add f (ring_mul f c5 (q 1))
                      (ring_mul f c6 (q 0)))))) = c7 /\
        ring_mul f (ring_of_num f 2) s1 = q 1 /\
        ring_mul f (ring_of_num f 2) s2 = ring_add f (q 2) (q 3) /\
        ring_mul f (ring_of_num f 2) s3 =
        ring_add f (q 3)
         (ring_add f (ring_mul f (ring_of_num f 2) (q 4)) (q 5)) /\
        (!a b. a = ring_sub f
                    (ring_add f
                      (ring_add f
                        (ring_add f (ring_mul f (ring_pow f nn 3) c3)
                           (ring_mul f (ring_of_num f 6)
                              (ring_mul f (ring_pow f nn 3) c4)))
                        (ring_mul f (ring_of_num f 6)
                           (ring_mul f (ring_pow f nn 3) c5)))
                      (ring_add f
                        (ring_mul f (ring_of_num f 6)
                           (ring_mul f nn (ring_pow f c2 3)))
                        (ring_mul f (ring_of_num f 18)
                           (ring_mul f nn (ring_mul f (ring_pow f c2 2) c3)))))
                    (ring_add f
                      (ring_add f
                        (ring_add f
                          (ring_mul f (ring_pow f nn 2) (ring_pow f c2 2))
                          (ring_mul f (ring_of_num f 12)
                             (ring_mul f (ring_pow f nn 2)
                                (ring_mul f c2 c3))))
                        (ring_mul f (ring_of_num f 12)
                           (ring_mul f (ring_pow f nn 2) (ring_mul f c2 c4))))
                      (ring_add f
                        (ring_mul f (ring_of_num f 6)
                           (ring_mul f (ring_pow f nn 2) (ring_pow f c3 2)))
                        (ring_mul f (ring_of_num f 6) (ring_pow f c2 4)))) /\
               b = ring_sub f
                    (ring_add f
                      (ring_add f
                        (ring_add f
                          (ring_add f (ring_mul f (ring_pow f nn 5) c4)
                             (ring_mul f (ring_of_num f 6)
                                (ring_mul f (ring_pow f nn 5) c5)))
                          (ring_add f
                            (ring_mul f (ring_of_num f 10)
                               (ring_mul f (ring_pow f nn 5) c6))
                            (ring_mul f (ring_of_num f 5)
                               (ring_mul f (ring_pow f nn 5) c7))))
                        (ring_add f
                          (ring_add f
                            (ring_mul f (ring_pow f nn 3) (ring_pow f c2 3))
                            (ring_mul f (ring_of_num f 18)
                               (ring_mul f (ring_pow f nn 3)
                                  (ring_mul f (ring_pow f c2 2) c3))))
                          (ring_mul f (ring_of_num f 30)
                             (ring_mul f (ring_pow f nn 3)
                                (ring_mul f (ring_pow f c2 2) c4)))))
                      (ring_add f
                        (ring_add f
                          (ring_add f
                            (ring_mul f (ring_of_num f 15)
                               (ring_mul f (ring_pow f nn 3)
                                  (ring_mul f (ring_pow f c2 2) c5)))
                            (ring_mul f (ring_of_num f 30)
                               (ring_mul f (ring_pow f nn 3)
                                  (ring_mul f c2 (ring_pow f c3 2)))))
                          (ring_mul f (ring_of_num f 30)
                             (ring_mul f (ring_pow f nn 3)
                                (ring_mul f c2 (ring_mul f c3 c4)))))
                        (ring_add f
                          (ring_add f
                            (ring_mul f (ring_of_num f 5)
                               (ring_mul f (ring_pow f nn 3)
                                  (ring_pow f c3 3)))
                            (ring_mul f (ring_of_num f 10)
                               (ring_mul f nn (ring_pow f c2 5))))
                          (ring_mul f (ring_of_num f 25)
                             (ring_mul f nn
                                (ring_mul f (ring_pow f c2 4) c3))))))
                    (ring_add f
                      (ring_add f
                        (ring_add f
                          (ring_add f
                            (ring_mul f (ring_of_num f 2)
                               (ring_mul f (ring_pow f nn 4)
                                  (ring_mul f c2 c3)))
                            (ring_mul f (ring_of_num f 12)
                               (ring_mul f (ring_pow f nn 4)
                                  (ring_mul f c2 c4))))
                          (ring_add f
                            (ring_mul f (ring_of_num f 20)
                               (ring_mul f (ring_pow f nn 4)
                                  (ring_mul f c2 c5)))
                            (ring_mul f (ring_of_num f 10)
                               (ring_mul f (ring_pow f nn 4)
                                  (ring_mul f c2 c6)))))
                        (ring_add f
                          (ring_add f
                            (ring_mul f (ring_of_num f 6)
                               (ring_mul f (ring_pow f nn 4)
                                  (ring_pow f c3 2)))
                            (ring_mul f (ring_of_num f 20)
                               (ring_mul f (ring_pow f nn 4)
                                  (ring_mul f c3 c4))))
                          (ring_mul f (ring_of_num f 10)
                             (ring_mul f (ring_pow f nn 4)
                                (ring_mul f c3 c5)))))
                      (ring_add f
                        (ring_add f
                          (ring_add f
                            (ring_mul f (ring_of_num f 5)
                               (ring_mul f (ring_pow f nn 4)
                                  (ring_pow f c4 2)))
                            (ring_mul f (ring_of_num f 6)
                               (ring_mul f (ring_pow f nn 2)
                                  (ring_pow f c2 4))))
                          (ring_mul f (ring_of_num f 40)
                             (ring_mul f (ring_pow f nn 2)
                                (ring_mul f (ring_pow f c2 3) c3))))
                        (ring_add f
                          (ring_add f
                            (ring_mul f (ring_of_num f 20)
                               (ring_mul f (ring_pow f nn 2)
                                  (ring_mul f (ring_pow f c2 3) c4)))
                            (ring_mul f (ring_of_num f 30)
                               (ring_mul f (ring_pow f nn 2)
                                  (ring_mul f (ring_pow f c2 2)
                                     (ring_pow f c3 2)))))
                          (ring_mul f (ring_of_num f 5) (ring_pow f c2 6)))))
               ==> ring_sub f
                    (ring_add f
                      (ring_add f
                        (ring_mul f (ring_of_num f 4)
                           (ring_mul f (ring_pow f nn 8) a))
                        (ring_mul f (ring_of_num f 56)
                           (ring_mul f (ring_pow f nn 6) b)))
                      (ring_mul f (ring_of_num f 8000) (ring_pow f a 3)))
                    (ring_add f
                      (ring_add f
                        (ring_mul f (ring_of_num f 94)
                           (ring_mul f (ring_pow f nn 4) (ring_pow f a 2)))
                        (ring_mul f (ring_of_num f 14112)
                           (ring_mul f (ring_pow f nn 2) (ring_mul f a b))))
                      (ring_mul f (ring_of_num f 169344) (ring_pow f b 2))) =
                   ring_0 f)
        ==> ring_sub f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 8000)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      3))
                 (ring_add f s1 (ring_mul f (ring_of_num f 6) s2)))
               (ring_mul f (ring_of_num f 7)
                  (ring_add f (ring_mul f (ring_of_num f 2) s2)
                     (ring_mul f (ring_of_num f 10) s3))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 47)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      2))
                 (ring_mul f (ring_of_num f 3528)
                    (ring_mul f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      (ring_add f (ring_mul f (ring_of_num f 2) s2)
                         (ring_mul f (ring_of_num f 10) s3)))))
               (ring_mul f (ring_of_num f 21168)
                  (ring_pow f
                    (ring_add f (ring_mul f (ring_of_num f 2) s2)
                       (ring_mul f (ring_of_num f 10) s3))
                    2))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC
   [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "";
    ""; ""; "j1"; "j2"; "j3"; "j4"; "j5"; "j6"; "f1"; "f2"; "f3"; "p"]) THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_pow f nn 2) (q 1) =
    ring_sub f (ring_mul f nn c3) (ring_pow f c2 2)`
  (LABEL_TAC "r1") THENL
   [TRANS_TAC EQ_TRANS
     `ring_sub (f:A ring) (ring_mul f nn c3)
        (ring_mul f c2 (ring_mul f nn (q 0)))` THEN
    CONJ_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["j2"] THEN
      ZCC_PURE_RING_TAC;
      MAP_EVERY (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th]))
       ["j1"] THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_pow f nn 3) (q 2) =
    ring_sub f (ring_add f (ring_mul f (ring_pow f nn 2) c4) (ring_pow f c2 3))
      (ring_mul f (ring_of_num f 2) (ring_mul f nn (ring_mul f c2 c3)))`
  (LABEL_TAC "r2") THENL
   [TRANS_TAC EQ_TRANS
     `ring_sub (f:A ring) (ring_mul f (ring_pow f nn 2) c4)
        (ring_add f (ring_mul f c2 (ring_mul f (ring_pow f nn 2) (q 1)))
           (ring_mul f c3 (ring_mul f nn (ring_mul f nn (q 0)))))` THEN
    CONJ_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["j3"] THEN
      ZCC_PURE_RING_TAC;
      MAP_EVERY (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th]))
       ["j1"; "r1"] THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_pow f nn 4) (q 3) =
    ring_sub f
     (ring_add f (ring_mul f (ring_pow f nn 3) c5)
        (ring_mul f (ring_of_num f 3)
           (ring_mul f nn (ring_mul f (ring_pow f c2 2) c3))))
     (ring_add f
       (ring_add f
         (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_pow f nn 2) (ring_mul f c2 c4)))
         (ring_mul f (ring_pow f nn 2) (ring_pow f c3 2)))
       (ring_pow f c2 4))`
  (LABEL_TAC "r3") THENL
   [TRANS_TAC EQ_TRANS
     `ring_sub (f:A ring) (ring_mul f (ring_pow f nn 3) c5)
        (ring_add f (ring_mul f c2 (ring_mul f (ring_pow f nn 3) (q 2)))
           (ring_add f
             (ring_mul f c3
                (ring_mul f nn (ring_mul f (ring_pow f nn 2) (q 1))))
             (ring_mul f c4
                (ring_mul f (ring_pow f nn 2) (ring_mul f nn (q 0))))))` THEN
    CONJ_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["j4"] THEN
      ZCC_PURE_RING_TAC;
      MAP_EVERY (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th]))
       ["j1"; "r1"; "r2"] THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_pow f nn 5) (q 4) =
    ring_sub f
     (ring_add f
       (ring_add f (ring_mul f (ring_pow f nn 4) c6)
          (ring_mul f (ring_of_num f 3)
             (ring_mul f (ring_pow f nn 2) (ring_mul f (ring_pow f c2 2) c4))))
       (ring_add f
         (ring_mul f (ring_of_num f 3)
            (ring_mul f (ring_pow f nn 2) (ring_mul f c2 (ring_pow f c3 2))))
         (ring_pow f c2 5)))
     (ring_add f
       (ring_add f
         (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_pow f nn 3) (ring_mul f c2 c5)))
         (ring_mul f (ring_of_num f 2)
            (ring_mul f (ring_pow f nn 3) (ring_mul f c3 c4))))
       (ring_mul f (ring_of_num f 4)
          (ring_mul f nn (ring_mul f (ring_pow f c2 3) c3))))`
  (LABEL_TAC "r4") THENL
   [TRANS_TAC EQ_TRANS
     `ring_sub (f:A ring) (ring_mul f (ring_pow f nn 4) c6)
        (ring_add f (ring_mul f c2 (ring_mul f (ring_pow f nn 4) (q 3)))
           (ring_add f
             (ring_mul f c3
                (ring_mul f nn (ring_mul f (ring_pow f nn 3) (q 2))))
             (ring_add f
               (ring_mul f c4
                  (ring_mul f (ring_pow f nn 2)
                     (ring_mul f (ring_pow f nn 2) (q 1))))
               (ring_mul f c5
                  (ring_mul f (ring_pow f nn 3)
                     (ring_mul f nn (q 0)))))))` THEN
    CONJ_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["j5"] THEN
      ZCC_PURE_RING_TAC;
      MAP_EVERY (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th]))
       ["j1"; "r1"; "r2"; "r3"] THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_pow f nn 6) (q 5) =
    ring_sub f
     (ring_add f
       (ring_add f
         (ring_add f (ring_mul f (ring_pow f nn 5) c7)
            (ring_mul f (ring_of_num f 3)
               (ring_mul f (ring_pow f nn 3)
                  (ring_mul f (ring_pow f c2 2) c5))))
         (ring_mul f (ring_of_num f 6)
            (ring_mul f (ring_pow f nn 3) (ring_mul f c2 (ring_mul f c3 c4)))))
       (ring_add f (ring_mul f (ring_pow f nn 3) (ring_pow f c3 3))
          (ring_mul f (ring_of_num f 5)
             (ring_mul f nn (ring_mul f (ring_pow f c2 4) c3)))))
     (ring_add f
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_pow f nn 4) (ring_mul f c2 c6)))
           (ring_mul f (ring_of_num f 2)
              (ring_mul f (ring_pow f nn 4) (ring_mul f c3 c5))))
         (ring_mul f (ring_pow f nn 4) (ring_pow f c4 2)))
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 4)
              (ring_mul f (ring_pow f nn 2) (ring_mul f (ring_pow f c2 3) c4)))
           (ring_mul f (ring_of_num f 6)
              (ring_mul f (ring_pow f nn 2)
                 (ring_mul f (ring_pow f c2 2) (ring_pow f c3 2)))))
         (ring_pow f c2 6)))`
  (LABEL_TAC "r5") THENL
   [TRANS_TAC EQ_TRANS
     `ring_sub (f:A ring) (ring_mul f (ring_pow f nn 5) c7)
        (ring_add f (ring_mul f c2 (ring_mul f (ring_pow f nn 5) (q 4)))
           (ring_add f
             (ring_mul f c3
                (ring_mul f nn (ring_mul f (ring_pow f nn 4) (q 3))))
             (ring_add f
               (ring_mul f c4
                  (ring_mul f (ring_pow f nn 2)
                     (ring_mul f (ring_pow f nn 3) (q 2))))
               (ring_add f
                 (ring_mul f c5
                    (ring_mul f (ring_pow f nn 3)
                       (ring_mul f (ring_pow f nn 2) (q 1))))
                 (ring_mul f c6
                    (ring_mul f (ring_pow f nn 4)
                       (ring_mul f nn (q 0))))))))` THEN
    CONJ_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["j6"] THEN
      ZCC_PURE_RING_TAC;
      MAP_EVERY (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th]))
       ["j1"; "r1"; "r2"; "r3"; "r4"] THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_of_num f 2)
      (ring_mul f (ring_pow f nn 4)
         (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))) =
    ring_sub f
     (ring_add f
       (ring_add f
         (ring_add f (ring_mul f (ring_pow f nn 3) c3)
            (ring_mul f (ring_of_num f 6) (ring_mul f (ring_pow f nn 3) c4)))
         (ring_mul f (ring_of_num f 6) (ring_mul f (ring_pow f nn 3) c5)))
       (ring_add f
         (ring_mul f (ring_of_num f 6) (ring_mul f nn (ring_pow f c2 3)))
         (ring_mul f (ring_of_num f 18)
            (ring_mul f nn (ring_mul f (ring_pow f c2 2) c3)))))
     (ring_add f
       (ring_add f
         (ring_add f (ring_mul f (ring_pow f nn 2) (ring_pow f c2 2))
            (ring_mul f (ring_of_num f 12)
               (ring_mul f (ring_pow f nn 2) (ring_mul f c2 c3))))
         (ring_mul f (ring_of_num f 12)
            (ring_mul f (ring_pow f nn 2) (ring_mul f c2 c4))))
       (ring_add f
         (ring_mul f (ring_of_num f 6)
            (ring_mul f (ring_pow f nn 2) (ring_pow f c3 2)))
         (ring_mul f (ring_of_num f 6) (ring_pow f c2 4))))`
  (LABEL_TAC "ta") THENL
   [TRANS_TAC EQ_TRANS
     `ring_add (f:A ring)
       (ring_mul f (ring_pow f nn 2) (ring_mul f (ring_pow f nn 2) (q 1)))
       (ring_add f
         (ring_mul f (ring_of_num f 6)
            (ring_mul f nn (ring_mul f (ring_pow f nn 3) (q 2))))
         (ring_mul f (ring_of_num f 6)
            (ring_mul f (ring_pow f nn 4) (q 3))))` THEN
    CONJ_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["f1"; "f2"] THEN
      ZCC_PURE_RING_TAC;
      MAP_EVERY (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th]))
       ["r1"; "r2"; "r3"] THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (f:A ring) (ring_pow f nn 6)
      (ring_add f (ring_mul f (ring_of_num f 2) s2)
         (ring_mul f (ring_of_num f 10) s3)) =
    ring_sub f
     (ring_add f
       (ring_add f
         (ring_add f
           (ring_add f (ring_mul f (ring_pow f nn 5) c4)
              (ring_mul f (ring_of_num f 6) (ring_mul f (ring_pow f nn 5) c5)))
           (ring_add f
             (ring_mul f (ring_of_num f 10) (ring_mul f (ring_pow f nn 5) c6))
             (ring_mul f (ring_of_num f 5) (ring_mul f (ring_pow f nn 5) c7))))
         (ring_add f
           (ring_add f (ring_mul f (ring_pow f nn 3) (ring_pow f c2 3))
              (ring_mul f (ring_of_num f 18)
                 (ring_mul f (ring_pow f nn 3)
                    (ring_mul f (ring_pow f c2 2) c3))))
           (ring_mul f (ring_of_num f 30)
              (ring_mul f (ring_pow f nn 3)
                 (ring_mul f (ring_pow f c2 2) c4)))))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 15)
                (ring_mul f (ring_pow f nn 3)
                   (ring_mul f (ring_pow f c2 2) c5)))
             (ring_mul f (ring_of_num f 30)
                (ring_mul f (ring_pow f nn 3)
                   (ring_mul f c2 (ring_pow f c3 2)))))
           (ring_mul f (ring_of_num f 30)
              (ring_mul f (ring_pow f nn 3)
                 (ring_mul f c2 (ring_mul f c3 c4)))))
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 5)
                (ring_mul f (ring_pow f nn 3) (ring_pow f c3 3)))
             (ring_mul f (ring_of_num f 10) (ring_mul f nn (ring_pow f c2 5))))
           (ring_mul f (ring_of_num f 25)
              (ring_mul f nn (ring_mul f (ring_pow f c2 4) c3))))))
     (ring_add f
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 2)
                (ring_mul f (ring_pow f nn 4) (ring_mul f c2 c3)))
             (ring_mul f (ring_of_num f 12)
                (ring_mul f (ring_pow f nn 4) (ring_mul f c2 c4))))
           (ring_add f
             (ring_mul f (ring_of_num f 20)
                (ring_mul f (ring_pow f nn 4) (ring_mul f c2 c5)))
             (ring_mul f (ring_of_num f 10)
                (ring_mul f (ring_pow f nn 4) (ring_mul f c2 c6)))))
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 6)
                (ring_mul f (ring_pow f nn 4) (ring_pow f c3 2)))
             (ring_mul f (ring_of_num f 20)
                (ring_mul f (ring_pow f nn 4) (ring_mul f c3 c4))))
           (ring_mul f (ring_of_num f 10)
              (ring_mul f (ring_pow f nn 4) (ring_mul f c3 c5)))))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 5)
                (ring_mul f (ring_pow f nn 4) (ring_pow f c4 2)))
             (ring_mul f (ring_of_num f 6)
                (ring_mul f (ring_pow f nn 2) (ring_pow f c2 4))))
           (ring_mul f (ring_of_num f 40)
              (ring_mul f (ring_pow f nn 2)
                 (ring_mul f (ring_pow f c2 3) c3))))
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 20)
                (ring_mul f (ring_pow f nn 2)
                   (ring_mul f (ring_pow f c2 3) c4)))
             (ring_mul f (ring_of_num f 30)
                (ring_mul f (ring_pow f nn 2)
                   (ring_mul f (ring_pow f c2 2) (ring_pow f c3 2)))))
           (ring_mul f (ring_of_num f 5) (ring_pow f c2 6)))))`
  (LABEL_TAC "wb") THENL
   [TRANS_TAC EQ_TRANS
     `ring_add (f:A ring)
       (ring_mul f (ring_pow f nn 3) (ring_mul f (ring_pow f nn 3) (q 2)))
       (ring_add f
         (ring_mul f (ring_of_num f 6)
            (ring_mul f (ring_pow f nn 2)
               (ring_mul f (ring_pow f nn 4) (q 3))))
         (ring_add f
           (ring_mul f (ring_of_num f 10)
              (ring_mul f nn (ring_mul f (ring_pow f nn 5) (q 4))))
           (ring_mul f (ring_of_num f 5)
              (ring_mul f (ring_pow f nn 6) (q 5)))))` THEN
    CONJ_TAC THENL
     [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["f2"; "f3"] THEN
      ZCC_PURE_RING_TAC;
      MAP_EVERY (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th]))
       ["r2"; "r3"; "r4"; "r5"] THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  USE_THEN "p" (MP_TAC o SPECL
   [`ring_mul (f:A ring) (ring_of_num f 2)
       (ring_mul f (ring_pow f nn 4)
          (ring_add f s1 (ring_mul f (ring_of_num f 6) s2)))`;
    `ring_mul (f:A ring) (ring_pow f nn 6)
       (ring_add f (ring_mul f (ring_of_num f 2) s2)
          (ring_mul f (ring_of_num f 10) s3))`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC NDL_CANCEL8 THEN EXISTS_TAC `nn:A` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [RING_CARRIER_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      rhs(concl th) = `ring_0 (f:A ring)`)) THEN
    ZCC_PURE_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: the moment relations and the folds in the form of                 *)
(* NDL_PHI_ALG, and Phi(S1 + 6 S2, 2 S2 + 10 S3) = 0 for the power sums      *)
(* S_j = sum_{k=1}^n xi(u^k)^j outside characteristic 2.                     *)
(* ------------------------------------------------------------------------- *)

let NDL_RSUM_EMPTY = prove
 (`!(r:A ring) (g:num->A) m n. n < m ==> ring_sum r (m..n) g = ring_0 r`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `m..n = {}` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[NUMSEG_EMPTY]; REWRITE_TAC[RING_SUM_CLAUSES]]);;

let NDL_MOMENTS6 = prove
 (`!(f:A ring) u n (q:num->A).
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!r. q r =
             ring_sum f (1..2 * n)
              (\l. ring_mul f
                    (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                    (ring_pow f
                      (ring_sub f
                        (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                        (ring_1 f)) r)))
        ==> ring_mul f (ring_of_num f (2 * n + 1)) (q 0) =
            ring_of_num f (binom(2 * n + 1,2)) /\
            ring_add f (ring_mul f (ring_of_num f (2 * n + 1)) (q 1))
              (ring_mul f (ring_of_num f (binom(2 * n + 1,2))) (q 0)) =
            ring_of_num f (binom(2 * n + 1,3)) /\
            ring_add f (ring_mul f (ring_of_num f (2 * n + 1)) (q 2))
              (ring_add f
                (ring_mul f (ring_of_num f (binom(2 * n + 1,2))) (q 1))
                (ring_mul f (ring_of_num f (binom(2 * n + 1,3))) (q 0))) =
            ring_of_num f (binom(2 * n + 1,4)) /\
            ring_add f (ring_mul f (ring_of_num f (2 * n + 1)) (q 3))
              (ring_add f
                (ring_mul f (ring_of_num f (binom(2 * n + 1,2))) (q 2))
                (ring_add f
                  (ring_mul f (ring_of_num f (binom(2 * n + 1,3))) (q 1))
                  (ring_mul f (ring_of_num f (binom(2 * n + 1,4))) (q 0)))) =
            ring_of_num f (binom(2 * n + 1,5)) /\
            ring_add f (ring_mul f (ring_of_num f (2 * n + 1)) (q 4))
              (ring_add f
                (ring_mul f (ring_of_num f (binom(2 * n + 1,2))) (q 3))
                (ring_add f
                  (ring_mul f (ring_of_num f (binom(2 * n + 1,3))) (q 2))
                  (ring_add f
                    (ring_mul f (ring_of_num f (binom(2 * n + 1,4))) (q 1))
                    (ring_mul f (ring_of_num f (binom(2 * n + 1,5)))
                       (q 0))))) =
            ring_of_num f (binom(2 * n + 1,6)) /\
            ring_add f (ring_mul f (ring_of_num f (2 * n + 1)) (q 5))
              (ring_add f
                (ring_mul f (ring_of_num f (binom(2 * n + 1,2))) (q 4))
                (ring_add f
                  (ring_mul f (ring_of_num f (binom(2 * n + 1,3))) (q 3))
                  (ring_add f
                    (ring_mul f (ring_of_num f (binom(2 * n + 1,4))) (q 2))
                    (ring_add f
                      (ring_mul f (ring_of_num f (binom(2 * n + 1,5))) (q 1))
                      (ring_mul f (ring_of_num f (binom(2 * n + 1,6)))
                         (q 0)))))) =
            ring_of_num f (binom(2 * n + 1,7))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "q"))))) THEN
  SUBGOAL_THEN `!r. (q:num->A) r IN ring_carrier f` (LABEL_TAC "qc") THENL
   [USE_THEN "q" (fun th -> REWRITE_TAC[th; RING_SUM]); ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`] NDL_MOMENTS) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "q" (fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_TAC THEN
  USE_THEN "qc" (fun qc -> REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN
     REWRITE_TAC[ARITH_RULE `1 <= 1`] THEN
     SIMP_TAC[RING_SUM_CLAUSES_LEFT; NDL_RSUM_EMPTY; ARITH; RING_MUL;
              RING_OF_NUM; qc; RING_ADD_RZERO] THEN
     REWRITE_TAC[BINOM_1];
    FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
     REWRITE_TAC[ARITH_RULE `1 <= 2`] THEN
     SIMP_TAC[RING_SUM_CLAUSES_LEFT; NDL_RSUM_EMPTY; ARITH; RING_MUL;
              RING_OF_NUM; qc; RING_ADD_RZERO] THEN
     REWRITE_TAC[BINOM_1];
    FIRST_X_ASSUM(MP_TAC o SPEC `3`) THEN
     REWRITE_TAC[ARITH_RULE `1 <= 3`] THEN
     SIMP_TAC[RING_SUM_CLAUSES_LEFT; NDL_RSUM_EMPTY; ARITH; RING_MUL;
              RING_OF_NUM; qc; RING_ADD_RZERO] THEN
     REWRITE_TAC[BINOM_1];
    FIRST_X_ASSUM(MP_TAC o SPEC `4`) THEN
     REWRITE_TAC[ARITH_RULE `1 <= 4`] THEN
     SIMP_TAC[RING_SUM_CLAUSES_LEFT; NDL_RSUM_EMPTY; ARITH; RING_MUL;
              RING_OF_NUM; qc; RING_ADD_RZERO] THEN
     REWRITE_TAC[BINOM_1];
    FIRST_X_ASSUM(MP_TAC o SPEC `5`) THEN
     REWRITE_TAC[ARITH_RULE `1 <= 5`] THEN
     SIMP_TAC[RING_SUM_CLAUSES_LEFT; NDL_RSUM_EMPTY; ARITH; RING_MUL;
              RING_OF_NUM; qc; RING_ADD_RZERO] THEN
     REWRITE_TAC[BINOM_1];
    FIRST_X_ASSUM(MP_TAC o SPEC `6`) THEN
     REWRITE_TAC[ARITH_RULE `1 <= 6`] THEN
     SIMP_TAC[RING_SUM_CLAUSES_LEFT; NDL_RSUM_EMPTY; ARITH; RING_MUL;
              RING_OF_NUM; qc; RING_ADD_RZERO] THEN
     REWRITE_TAC[BINOM_1]])
  THEN SIMP_TAC[]);;

let NDL_FOLD3 = prove
 (`!(f:A ring) u n (q:num->A) s1 s2 s3.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!r. q r =
             ring_sum f (1..2 * n)
              (\l. ring_mul f
                    (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                    (ring_pow f
                      (ring_sub f
                        (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                        (ring_1 f)) r))) /\
        s1 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    1) /\
        s2 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    2) /\
        s3 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    3)
        ==> ring_mul f (ring_of_num f 2) s1 = q 1 /\
            ring_mul f (ring_of_num f 2) s2 = ring_add f (q 2) (q 3) /\
            ring_mul f (ring_of_num f 2) s3 =
            ring_add f (q 3)
             (ring_add f (ring_mul f (ring_of_num f 2) (q 4)) (q 5))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`] NDL_FOLD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `\l. ring_inv f (ring_sub f (ring_1 f) (ring_pow f (u:A) l))`;
    `1..2 * n`] NDL_QSUMS)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_INV THEN RING_CARRIER_TAC;
    SIMP_TAC[]]);;

let NDL_PHI_ZERO_ODD = prove
 (`!(f:A ring) u n s1 s2 s3.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        s1 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    1) /\
        s2 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    2) /\
        s3 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    3)
        ==> ring_sub f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 8000)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      3))
                 (ring_add f s1 (ring_mul f (ring_of_num f 6) s2)))
               (ring_mul f (ring_of_num f 7)
                  (ring_add f (ring_mul f (ring_of_num f 2) s2)
                     (ring_mul f (ring_of_num f 10) s3))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 47)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      2))
                 (ring_mul f (ring_of_num f 3528)
                    (ring_mul f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      (ring_add f (ring_mul f (ring_of_num f 2) s2)
                         (ring_mul f (ring_of_num f 10) s3)))))
               (ring_mul f (ring_of_num f 21168)
                  (ring_pow f
                    (ring_add f (ring_mul f (ring_of_num f 2) s2)
                       (ring_mul f (ring_of_num f 10) s3))
                    2))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num f (2 * n + 1) = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NDV_ORDER_NZ THEN EXISTS_TAC `u:A` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NDL_PHI_ALG THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_num f (2 * n + 1):A`;
    `ring_of_num f (binom(2 * n + 1,2)):A`;
    `ring_of_num f (binom(2 * n + 1,3)):A`;
    `ring_of_num f (binom(2 * n + 1,4)):A`;
    `ring_of_num f (binom(2 * n + 1,5)):A`;
    `ring_of_num f (binom(2 * n + 1,6)):A`;
    `ring_of_num f (binom(2 * n + 1,7)):A`;
    `\r. ring_sum f (1..2 * n)
          (\l. ring_mul f
                (ring_inv f (ring_sub f (ring_1 f) (ring_pow f (u:A) l)))
                (ring_pow f
                  (ring_sub f
                    (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                    (ring_1 f)) r))`] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`;
    `\r. ring_sum f (1..2 * n)
            (\l. ring_mul f
                  (ring_inv f (ring_sub f (ring_1 f) (ring_pow f (u:A) l)))
                  (ring_pow f
                    (ring_sub f
                      (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                      (ring_1 f)) r))`] NDL_MOMENTS6) THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`;
    `\r. ring_sum f (1..2 * n)
            (\l. ring_mul f
                  (ring_inv f (ring_sub f (ring_1 f) (ring_pow f (u:A) l)))
                  (ring_pow f
                    (ring_sub f
                      (ring_inv f (ring_sub f (ring_1 f) (ring_pow f u l)))
                      (ring_1 f)) r))`;
    `s1:A`; `s2:A`; `s3:A`] NDL_FOLD3) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN
  TRY(ACCEPT_TAC(ISPECL [`f:A ring`; `2 * n + 1`] NDL_PHI_INT)) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Part 7: Phi = 0 in characteristic 2. There Phi = S1 + S1^2 (mod 2) and    *)
(* S1^2 = S1: by Frobenius S1^2 = sum xi(u^k)^2 = sum xi(u^(2k)), and k      *)
(* -> +-2k permutes 1..n modulo 2n + 1, with xi(1/v) = xi(v).                *)
(* ------------------------------------------------------------------------- *)

(* In characteristic 2, x + 2 y = x.                                       *)

let NDL_CHAR2_ADD = prove
 (`!(f:A ring) x y.
        ring_of_num f 2 = ring_0 f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ring_add f x (ring_mul f (ring_of_num f 2) y) = x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO]);;

(* xi(v)^2 = xi(v^2) when 2 = 0.                                             *)

let NDL_XI_SQ_CHAR2 = prove
 (`!(f:A ring) v.
        field f /\ ring_of_num f 2 = ring_0 f /\ v IN ring_carrier f
        ==> ring_pow f (ring_div f v (ring_pow f (ring_sub f (ring_1 f) v) 2))
                       2 =
            ring_div f (ring_pow f v 2)
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f v 2)) 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (f:A ring) (ring_sub f (ring_1 f) (ring_pow f v 2)) 2 =
    ring_pow f (ring_pow f (ring_sub f (ring_1 f) v) 2) 2`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_add f (ring_pow f (ring_pow f (ring_sub f (ring_1 f) v) 2) 2)
       (ring_mul f (ring_of_num f 2)
         (ring_mul f (ring_of_num f 2)
           (ring_sub f (ring_add f v (ring_pow f v 3))
                       (ring_mul f (ring_of_num f 2) (ring_pow f (v:A) 2)))))`
    THEN CONJ_TAC THENL
     [ZCC_PURE_RING_TAC;
      MATCH_MP_TAC NDL_CHAR2_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MUL_POW o lhand o snd) THEN
  ANTS_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_INV_POW THEN
  RING_CARRIER_TAC);;

(* The doubling map k -> +-2k on 1..n modulo 2n + 1.                         *)

let NDL_DOUBLE_PERM = prove
 (`!n. (!x y. x IN 1..n /\ y IN 1..n /\
              (if 2 * x <= n then 2 * x else (2 * n + 1) - 2 * x) =
              (if 2 * y <= n then 2 * y else (2 * n + 1) - 2 * y)
              ==> x = y) /\
       IMAGE (\k. if 2 * k <= n then 2 * k else (2 * n + 1) - 2 * k) (1..n) =
       1..n`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN 1..n /\ y IN 1..n /\
          (if 2 * x <= n then 2 * x else (2 * n + 1) - 2 * x) =
          (if 2 * y <= n then 2 * y else (2 * n + 1) - 2 * y)
          ==> x = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT GEN_TAC THEN
    REPEAT COND_CASES_TAC THEN STRIP_TAC THEN TRY ASM_ARITH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE
     `~(2 * y <= n) /\ y <= n
      ==> (2 * x = (2 * n + 1) - 2 * y <=> 2 * x + 2 * y = 2 * n + 1)`;
                 ARITH_RULE
     `~(2 * x <= n) /\ x <= n
      ==> ((2 * n + 1) - 2 * x = 2 * y <=> 2 * x + 2 * y = 2 * n + 1)`] THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[FINITE_NUMSEG]]);;

(* S1^2 = S1 in characteristic 2.                                            *)

let NDL_S1_FROB = prove
 (`!(f:A ring) u n.
        field f /\ ring_char f = 2 /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f))
        ==> ring_pow f
             (ring_sum f (1..n)
               (\k. ring_pow f
                     (ring_div f (ring_pow f u k)
                       (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                   2)) 1)) 2 =
            ring_sum f (1..n)
             (\k. ring_pow f
                   (ring_div f (ring_pow f u k)
                     (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                   1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  ABBREV_TAC
   `xi = \v. ring_div f v (ring_pow f (ring_sub f (ring_1 f) v) 2):A` THEN
  SUBGOAL_THEN `!k. (xi:A->A) (ring_pow f u k) IN ring_carrier f`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "xi" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_pow f
         (ring_div f (ring_pow f u k)
           (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2)) 1 =
        (xi:A->A) (ring_pow f u k)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN EXPAND_TAC "xi" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POW_1 THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[PRIME_2; ring_endomorphism] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`\k. (xi:A->A) (ring_pow f u k)`; `1..n`] o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= n
        ==> ring_pow f ((xi:A->A) (ring_pow f u k)) 2 =
            xi(ring_pow f u
                (if 2 * k <= n then 2 * k else (2 * n + 1) - 2 * k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "xi" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_pow f (u:A) k`] NDL_XI_SQ_CHAR2) THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL [REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NDV_XI_SYM THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `k <= n ==> k * 2 + (2 * n + 1) - 2 * k =
                                         2 * n + 1`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (1..n)
     (\k. (xi:A->A)
           (ring_pow f u
             (if 2 * k <= n then 2 * k else (2 * n + 1) - 2 * k)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` NDL_DOUBLE_PERM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th])) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF]);;

let NDL_PHI_ZERO_CHAR2 = prove
 (`!(f:A ring) u n s1 s2 s3.
        field f /\ ring_char f = 2 /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        s1 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    1) /\
        s2 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    2) /\
        s3 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    3)
        ==> ring_sub f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 8000)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      3))
                 (ring_add f s1 (ring_mul f (ring_of_num f 6) s2)))
               (ring_mul f (ring_of_num f 7)
                  (ring_add f (ring_mul f (ring_of_num f 2) s2)
                     (ring_mul f (ring_of_num f 10) s3))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 47)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      2))
                 (ring_mul f (ring_of_num f 3528)
                    (ring_mul f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      (ring_add f (ring_mul f (ring_of_num f 2) s2)
                         (ring_mul f (ring_of_num f 10) s3)))))
               (ring_mul f (ring_of_num f 21168)
                  (ring_pow f
                    (ring_add f (ring_mul f (ring_of_num f 2) s2)
                       (ring_mul f (ring_of_num f 10) s3))
                    2))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f s1 2 = (s1:A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NDL_S1_FROB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s1:A) IN ring_carrier f /\ s2 IN ring_carrier f /\ s3 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_add (f:A ring) (ring_sub f (ring_pow f s1 2) s1)
      (ring_mul f (ring_of_num f 2)
         (ring_sub f
           (ring_add f
             (ring_add f
               (ring_add f (ring_mul f (ring_of_num f 4000) (ring_pow f s1 3))
                  (ring_mul f (ring_of_num f 72000)
                     (ring_mul f (ring_pow f s1 2) s2)))
               (ring_add f
                 (ring_mul f (ring_of_num f 432000)
                    (ring_mul f s1 (ring_pow f s2 2)))
                 s1))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 864000) (ring_pow f s2 3))
                 (ring_mul f (ring_of_num f 10) s2))
               (ring_mul f (ring_of_num f 35) s3)))
           (ring_add f
             (ring_add f
               (ring_add f (ring_mul f (ring_of_num f 24) (ring_pow f s1 2))
                  (ring_mul f (ring_of_num f 3810) (ring_mul f s1 s2)))
               (ring_mul f (ring_of_num f 17640) (ring_mul f s1 s3)))
             (ring_add f
               (ring_add f (ring_mul f (ring_of_num f 64350) (ring_pow f s2 2))
                  (ring_mul f (ring_of_num f 529200) (ring_mul f s2 s3)))
               (ring_mul f (ring_of_num f 1058400) (ring_pow f s3 2))))))` THEN
  CONJ_TAC THENL
   [ZCC_PURE_RING_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) NDL_CHAR2_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* Part 8: Phi(S1 + 6 S2, 2 S2 + 10 S3) = 0 in every characteristic, and     *)
(* Delta' = D^6 Phi(tau,om) for the quotient of a nodal cubic with           *)
(* T = D^2 tau, W = x0 T + D^3 om (D = b2 + 12 x0).                          *)
(* ------------------------------------------------------------------------- *)

let NDL_PHI_ZERO = prove
 (`!(f:A ring) u n s1 s2 s3.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        s1 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    1) /\
        s2 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    2) /\
        s3 = ring_sum f (1..n)
              (\k. ring_pow f
                    (ring_div f (ring_pow f u k)
                      (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2))
                    3)
        ==> ring_sub f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 8000)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      3))
                 (ring_add f s1 (ring_mul f (ring_of_num f 6) s2)))
               (ring_mul f (ring_of_num f 7)
                  (ring_add f (ring_mul f (ring_of_num f 2) s2)
                     (ring_mul f (ring_of_num f 10) s3))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 47)
                    (ring_pow f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      2))
                 (ring_mul f (ring_of_num f 3528)
                    (ring_mul f
                      (ring_add f s1 (ring_mul f (ring_of_num f 6) s2))
                      (ring_add f (ring_mul f (ring_of_num f 2) s2)
                         (ring_mul f (ring_of_num f 10) s3)))))
               (ring_mul f (ring_of_num f 21168)
                  (ring_pow f
                    (ring_add f (ring_mul f (ring_of_num f 2) s2)
                       (ring_mul f (ring_of_num f 10) s3))
                    2))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
   [MP_TAC(SPECL [`f:A ring`; `u:A`; `n:num`; `s1:A`; `s2:A`; `s3:A`]
      NDL_PHI_ZERO_CHAR2);
    MP_TAC(SPECL [`f:A ring`; `u:A`; `n:num`; `s1:A`; `s2:A`; `s3:A`]
      NDL_PHI_ZERO_ODD) THEN
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2]] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NDL_DISC_ALG = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 t w ta om:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ta IN ring_carrier f /\ om IN ring_carrier f /\
        t = ring_mul f
             (ring_pow f
               (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                           (ring_mul f (ring_of_num f 12) x0)) 2) ta /\
        w = ring_add f (ring_mul f x0 t)
             (ring_mul f
               (ring_pow f
                 (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                             (ring_mul f (ring_of_num f 12) x0)) 3) om) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_disc(f,a1,a2,a3,ring_sub f a4 (ring_mul f (ring_of_num f 5) t),
                    ring_sub f
                     (ring_sub f a6 (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) t))
                     (ring_mul f (ring_of_num f 7) w)) =
            ring_mul f
             (ring_pow f
               (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                           (ring_mul f (ring_of_num f 12) x0)) 6)
             (ring_sub f
               (ring_add f
                 (ring_add f
                   (ring_mul f (ring_of_num f 8000) (ring_pow f ta 3))
                   ta)
                 (ring_mul f (ring_of_num f 7) om))
               (ring_add f
                 (ring_add f (ring_mul f (ring_of_num f 47) (ring_pow f ta 2))
                    (ring_mul f (ring_of_num f 3528) (ring_mul f ta om)))
                 (ring_mul f (ring_of_num f 21168) (ring_pow f om 2))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VNS_SINGULAR_POINT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a3 = ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                               (ring_mul f a1 (x0:A)))`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 (f:A ring)`)) THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a4 = ring_sub f (ring_mul f a1 y0)
          (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                      (ring_mul f (ring_of_num f 2) (ring_mul f a2 (x0:A))))`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_mul f a1 (y0:A)`)) THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a6 = ring_sub f
          (ring_add f (ring_pow f y0 2)
            (ring_add f (ring_mul f a1 (ring_mul f x0 y0))
              (ring_mul f
                (ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                                        (ring_mul f a1 x0))) y0)))
          (ring_add f (ring_pow f x0 3)
            (ring_add f (ring_mul f a2 (ring_pow f x0 2))
              (ring_mul f
                (ring_sub f (ring_mul f a1 y0)
                  (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                    (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))))
                (x0:A))))`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && free_in `a6:A` (concl th))) THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    (lhs(concl th) = `t:A` || lhs(concl th) = `w:A`)))) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 9: Delta' = 0 for the Velu quotient of a nodal cubic with split      *)
(* tangents, by a point of odd order 2n + 1 (as in NDV_NODAL_CORE: x(kQ) -   *)
(* x0 = D xi(u^k), then Delta' = D^6 Phi(S1 + 6 S2, 2 S2 + 10 S3) = 0).      *)
(* ------------------------------------------------------------------------- *)

let NDL_NODAL_CORE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 al be (Q:(A#A)option) n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be =
        ring_neg f (ring_add f a2 (ring_mul f (ring_of_num f 3) x0)) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ec_disc (ec_velu_quotient(f,a1,a2,a3,a4,a6)
                     (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NDV_NODE_PHI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ec_velu_quotient] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`;
                 `ec_velu_tq(f:A ring,a1,a2,a3,a4,a6)`] NDV_SUMMING_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`;
                 `ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)`] NDV_SUMMING_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ABBREV_TAC
   `D = ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) (x0:A))` THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `xi = \k. ring_div f (ring_pow f u k)
               (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                           2)` THEN
  SUBGOAL_THEN `!k. (xi:num->A) k IN ring_carrier f` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "xi" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN 1..n
        ==> ec_velu_tq(f,a1,a2,a3,a4,a6)
              (ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)) =
            ring_add f (ring_mul f (ring_pow f D 2) (ring_pow f (xi k) 1))
             (ring_add f
               (ring_mul f (ring_mul f (ring_of_num f 6) (ring_pow f D 2))
                           (ring_pow f (xi k) 2))
               (ring_mul f (ring_0 f) (ring_pow f (xi k) 3))) /\
            ec_velu_wq(f,a1,a2,a3,a4,a6)
              (ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)) =
            ring_add f
             (ring_mul f (ring_mul f x0 (ring_pow f D 2))
                         (ring_pow f (xi k) 1))
             (ring_add f
               (ring_mul f
                 (ring_add f
                   (ring_mul f x0
                     (ring_mul f (ring_of_num f 6) (ring_pow f D 2)))
                   (ring_mul f (ring_of_num f 2) (ring_pow f D 3)))
                 (ring_pow f (xi k) 2))
               (ring_mul f (ring_mul f (ring_of_num f 10) (ring_pow f D 3))
                           (ring_pow f ((xi:num->A) k) 3)))`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `FST:A#A->A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = NONE:(A#A)option)`
    MP_TAC THENL
     [MATCH_MP_TAC NDV_POW_NONE THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k IN
      group_carrier(ec_group(f,a1,a2,a3,a4,a6)):(A#A)option->bool`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SPEC_TAC(`group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k:(A#A)option`,
             `p:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    ASM_SIMP_TAC[EC_GROUP] THEN
    REWRITE_TAC[ISPEC `ec_points(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
    REWRITE_TAC[ec_coords; FST] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `x:A`; `y:A`] NDV_TQ_WQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `D:A` then REWRITE_TAC[th]
      else NO_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_sub f (x:A) x0`)) THEN
    SUBGOAL_THEN `(xi:num->A) k IN ring_carrier f` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(D:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier f` THEN
    EXPAND_TAC "xi" THEN BETA_TAC THEN
    SPEC_TAC(`ring_div f (ring_pow f u k)
               (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k)) 2)`,
             `z:A`) THEN
    SPEC_TAC(`D:A`,`d:A`) THEN SPEC_TAC(`x0:A`,`x0:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `T1 = ring_sum (f:A ring) (1..n)
          (\k. ec_velu_tq(f,a1,a2,a3,a4,a6)
                (ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                     (Q:(A#A)option) k)))` THEN
  ABBREV_TAC
   `W1 = ring_sum (f:A ring) (1..n)
          (\k. ec_velu_wq(f,a1,a2,a3,a4,a6)
                (ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6))
                                     (Q:(A#A)option) k)))` THEN
  ABBREV_TAC
   `S1 = ring_sum (f:A ring) (1..n) (\k. ring_pow f ((xi:num->A) k) 1)` THEN
  ABBREV_TAC
   `S2 = ring_sum (f:A ring) (1..n) (\k. ring_pow f ((xi:num->A) k) 2)` THEN
  ABBREV_TAC
   `S3 = ring_sum (f:A ring) (1..n) (\k. ring_pow f ((xi:num->A) k) 3)` THEN
  SUBGOAL_THEN
   `(S1:A) IN ring_carrier f /\ (S2:A) IN ring_carrier f /\
    (S3:A) IN ring_carrier f /\ (T1:A) IN ring_carrier f /\
    (W1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S1"; "S2"; "S3"; "T1"; "W1"] THEN
    REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `T1 = ring_mul f (ring_pow f D 2)
          (ring_add f S1 (ring_mul f (ring_of_num f 6) (S2:A)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "T1" THEN
    USE_THEN "pt" (fun th -> SIMP_TAC[th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NDV_SUM_LIN3 o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `W1 = ring_add f (ring_mul f x0 T1)
          (ring_mul f (ring_pow f D 3)
            (ring_add f (ring_mul f (ring_of_num f 2) S2)
                        (ring_mul f (ring_of_num f 10) (S3:A))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "W1" THEN
    USE_THEN "pt" (fun th -> SIMP_TAC[th]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NDV_SUM_LIN3 o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`; `y0:A`;
    `T1:A`; `W1:A`;
    `ring_add f S1 (ring_mul f (ring_of_num f 6) (S2:A))`;
    `ring_add f (ring_mul f (ring_of_num f 2) S2)
                (ring_mul f (ring_of_num f 10) (S3:A))`]
   NDL_DISC_ALG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`; `S1:A`; `S2:A`; `S3:A`]
    NDL_PHI_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["S1"; "S2"; "S3"; "xi"] THEN
    REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_MUL_RZERO THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 10: the target. Transfer to an algebraic closure, where the node     *)
(* exists and its tangents split (as in NDV_C4_C6_SUMS), then                *)
(* NDL_NODAL_CORE.                                                           *)
(* ------------------------------------------------------------------------- *)

let NDL_DISC_TRANSFER = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 tt ww bb.
        ring_monomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        tt IN ring_carrier f /\ ww IN ring_carrier f /\ bb IN ring_carrier f
        ==> (ec_disc(l,h a1,h a2,h a3,
                     ring_sub l (h a4) (ring_mul l (ring_of_num l 5) (h tt)),
                     ring_sub l (ring_sub l (h a6) (ring_mul l (h bb) (h tt)))
                       (ring_mul l (ring_of_num l 7) (h ww))) =
             ring_0 l <=>
             ec_disc(f,a1,a2,a3,
                     ring_sub f a4 (ring_mul f (ring_of_num f 5) tt),
                     ring_sub f (ring_sub f a6 (ring_mul f bb tt))
                       (ring_mul f (ring_of_num f 7) ww)) =
             ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_sub l ((h:A->B) a4) (ring_mul l (ring_of_num l 5) (h tt)) =
    h(ring_sub f a4 (ring_mul f (ring_of_num f 5) tt)) /\
    ring_sub l (ring_sub l (h a6) (ring_mul l (h bb) (h tt)))
      (ring_mul l (ring_of_num l 7) (h ww)) =
    h(ring_sub f (ring_sub f a6 (ring_mul f bb tt))
                 (ring_mul f (ring_of_num f 7) ww))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
    MATCH_MP_TAC EC_DISC_MONOMORPHISM THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN RING_CARRIER_TAC]);;

let EC_VELU_NODAL_DISC = prove
 (`!f a1 a2 a3 a4 a6:A Q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f /\
        ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ec_disc (ec_velu_quotient(f,a1,a2,a3,a4,a6)
                     (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
      (ec_velu_tq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
      (ec_velu_wq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c6(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM; ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num) ring`
   (X_CHOOSE_THEN `h:A->A#num` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->A#num) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
    h a6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `f:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) = ring_0 l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`;
                   `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_c4(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`;
                   `a2:A`; `a3:A`; `a4:A`; `a6:A`] NDV_INV_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
      `ec_c4(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring)`))
     `ring_monomorphism(f,l) (h:A->A#num)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num) ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                 `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`]
    EC_DISC_ZERO_SINGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A#num` (X_CHOOSE_THEN `y0:A#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x0:A#num) IN ring_carrier l /\ (y0:A#num) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) (SOME(x0,y0))` THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add l (ring_pow l ((h:A->A#num) a1) 2)
       (ring_mul l (ring_of_num l 4)
         (ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0))) =
      ring_0 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ec_c4(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) = ring_0 l)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:(A#num) ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                   `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                   `x0:A#num`; `y0:A#num`] EC_SINGULAR_C4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_add l (ring_pow l ((h:A->A#num) a1) 2)
       (ring_mul l (ring_of_num l 4)
         (ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0))) =
      ring_0 l` THEN
    REWRITE_TAC[ec_b2] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let t = concl th in
      can (dest_binary "IN") t && free_in `l:(A#num)ring` t))) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num) ring`; `2`; `(h:A->A#num) a1`;
                 `ring_add l ((h:A->A#num) a2)
                    (ring_mul l (ring_of_num l 3) x0)`]
    ALGCLOSED_XPOW_LIN_ROOT) THEN
  ASM_SIMP_TAC[ARITH_EQ; RING_ADD; RING_MUL; RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(al = ring_neg l (ring_add l ((h:A->A#num) a1) al))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZCB_ROOTS_DISTINCT THEN
    EXISTS_TAC
     `ring_add l ((h:A->A#num) a2) (ring_mul l (ring_of_num l 3) x0)` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg l (ring_add l ((h:A->A#num) a1) al) IN ring_carrier l /\
    ring_add l al (ring_neg l (ring_add l (h a1) al)) =
    ring_neg l (h a1) /\
    ring_mul l al (ring_neg l (ring_add l (h a1) al)) =
    ring_neg l (ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_ADD]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_add l (ring_pow l al 2) (ring_mul l ((h:A->A#num) a1) al) =
      ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0)` THEN
    UNDISCH_TAC `(al:A#num) IN ring_carrier l` THEN
    UNDISCH_TAC `(x0:A#num) IN ring_carrier l` THEN
    UNDISCH_TAC `(h:A->A#num) a1 IN ring_carrier l` THEN
    UNDISCH_TAC `(h:A->A#num) a2 IN ring_carrier l` THEN
    SPEC_TAC(`(h:A->A#num) a1`,`c1:A#num`) THEN
    SPEC_TAC(`(h:A->A#num) a2`,`c2:A#num`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT GEN_TAC THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] NDV_INV_MAP) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `Q:(A#A)option`; `n:num`]
    NDV_SUMS_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:(A#num) ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                 `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                 `x0:A#num`; `y0:A#num`; `al:A#num`;
                 `ring_neg l (ring_add l ((h:A->A#num) a1) al)`;
                 `ec_map (h:A->A#num) Q`; `n:num`] NDL_NODAL_CORE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_velu_quotient] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC NDL_DISC_TRANSFER THEN ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecgalq3_iface;;
type_invention_error := ellport_ecgalq3_tie;;
