(* ========================================================================= *)
(* The finite layers of the local field inside an algebraic closure of Q:    *)
(* the units of the layer F_f modulo p-th powers.                            *)
(*                                                                           *)
(* In the setting of FLT/mg_loc_defs.ml let O_f be the valuation ring        *)
(* of the layer F_f, q = p^f, z a primitive p-th root of 1 and lam = z - 1.  *)
(* The group of units of O_f modulo p-th powers has p q^(p-1) elements       *)
(* (LOCAL_LAYER_UNITS_MOD_POWERS), so there is a set of at most p q^(p-1)    *)
(* units such that every unit is one of them times a p-th power              *)
(* (LOCAL_LAYER_UNITS_REPRESENTATIVES).                                      *)
(*                                                                           *)
(* The count is the one of DVR_UNITS_MOD_POWERS (FLT/                        *)
(* localfield_units.ml) for a complete discrete valuation ring. The ring O_f *)
(* is not complete; what the proof needs of completeness is that every unit  *)
(* congruent to 1 modulo lam^(2p-1) is the p-th power of a unit congruent to *)
(* 1 modulo lam^p (DVR_UNITS_MOD_POWERS_GEN takes this as a hypothesis).     *)
(* Here it holds because F_f is the fixed field of G_f: for w congruent to 1 *)
(* modulo lam^(2p-1) the p roots of X^p = w in k differ pairwise by a unit   *)
(* times lam, the product of the c - z^j for one root c is w - 1, so exactly *)
(* one root is congruent to 1 modulo lam m, it is congruent to 1 modulo      *)
(* lam^p, and G_f fixes it.                                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

needs "FLT/mg_loc_field.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
needs "FLT/localfield_units.ml";;

let mg_loc_units_saved_interface = !the_interface;;
let mg_loc_units_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The index of the n-th powers in the units of a discrete valuation ring r  *)
(* with finite residue field, (n) = m^e, when every unit congruent to 1      *)
(* modulo m^(2e+1) is the n-th power of a unit congruent to 1 modulo         *)
(* m^(e+1). For a complete ring the last hypothesis holds                    *)
(* (PRINCIPAL_UNITS_POW_SURJECTIVE) and this is DVR_UNITS_MOD_POWERS; the    *)
(* proof is the one given there.                                             *)
(* ------------------------------------------------------------------------- *)

let DVR_UNITS_MOD_POWERS_GEN = prove
 (`!r (m:A->bool) n e.
        DVR r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ~(n = 0) /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\
        (!w. w IN principal_units r m ((e + 1) + e)
             ==> ?u. u IN principal_units r m (e + 1) /\ ring_pow r u n = w)
        ==> group_carrier(quotient_group (unit_group r)
                            {ring_pow r x n | x | ring_unit r x}) HAS_SIZE
            CARD {z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} *
            CARD(ring_carrier(quotient_ring r m)) EXP e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_pow r v n | v | v IN principal_units r m (e + 1)} =
    principal_units r (m:A->bool) ((e + 1) + e)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRINCIPAL_UNITS_POW THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:A`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group (unit_group r)
             (principal_units r (m:A->bool) ((e + 1) + e))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(e + 1) + e`]
      CARD_QUOTIENT_PRINCIPAL_UNITS) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= (e + 1) + e`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} =
    {x:A | ring_unit r x /\ ring_pow r x n = ring_1 r}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(z:A) IN ring_carrier r` THEN
    ASM_SMT_TAC[RING_UNIT_POW_EQ; RING_UNIT_1; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `e + 1`; `e:num`]
    CARD_QUOTIENT_PRINCIPAL_UNITS_ADD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= e + 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`unit_group(r:A ring)`;
                 `principal_units r (m:A->bool) (e + 1)`;
                 `principal_units r (m:A->bool) ((e + 1) + e)`; `n:num`]
    ABELIAN_GROUP_POWERS_INDEX) THEN
  REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP;
              PRINCIPAL_UNITS_SUBGROUP] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PRINCIPAL_UNITS_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_POW_EQ_1 THEN
      MAP_EVERY EXISTS_TAC [`m:A->bool`; `n:num`; `e:num`; `e + 1`] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  MATCH_MP_TAC FINITE_QUOTIENT_GROUP_MONO THEN
  EXISTS_TAC `principal_units r (m:A->bool) ((e + 1) + e)` THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
               PRINCIPAL_UNITS_SUBGROUP] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{ring_pow r x n | x | ring_unit r x} =
      IMAGE (\x. group_pow (unit_group r) x n)
            (group_carrier(unit_group(r:A ring)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(r:A ring)` THEN
    SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP;
             CARRIER_SUBGROUP_OF];
    UNDISCH_TAC
     `{ring_pow r v n | v | v IN principal_units r m (e + 1)} =
      principal_units r (m:A->bool) ((e + 1) + e)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `e + 1`]
      PRINCIPAL_UNITS_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cyclotomic units in a valuation ring. For z of prime order p in k and p   *)
(* not dividing a, z^a - 1 is a unit of v times z - 1 (each divides the      *)
(* other, as z = (z^a)^c for a c with a c = 1 modulo p); so x - 1 is a       *)
(* unit times z - 1 for every p-th root x of 1 other than 1.                 *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_CYCLOTOMIC_UNIT = prove
 (`!(k:A ring) v m z p a.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ z IN ring_carrier k /\ ring_order k z = p /\
        ~(p divides a)
        ==> ?s. ring_unit (subring_generated k v) s /\
                ring_sub k (ring_pow k z a) (ring_1 k) =
                ring_mul k (ring_sub k z (ring_1 k)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (subring_generated k v) (ring_1 k:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `subring_generated k (v:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `p:num`]
      VALUATION_SUBRING_ROOT_UNIT) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:num`; `1`; `p:num`] CONG_SOLVE) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    DISCH_THEN(X_CHOOSE_TAC `c:num`)] THEN
  SUBGOAL_THEN `ring_pow k (z:A) (a * c) = z` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `a * c:num`; `1`]
      RING_POW_EQ_GEN) THEN
    ASM_SIMP_TAC[RING_POW_1; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN
  ABBREV_TAC `la:A = ring_sub k (ring_pow k z a) (ring_1 k)` THEN
  SUBGOAL_THEN `(l:A) IN ring_carrier k /\ ~(l = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `z:A`; `1`; `a:num`]
    RING_DIVIDES_POW_SUB_1) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `z:A`; `a:num`;
                 `a * c:num`] RING_DIVIDES_POW_SUB_1) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; ring_divides; DIVIDES_1;
               DIVIDES_RMUL; DIVIDES_REFL; RING_POW_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `s':A`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN
   `(s:A) IN ring_carrier k /\ (s':A) IN ring_carrier k /\
    (la:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `s:A` THEN
  ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
  EXISTS_TAC `s':A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MATCH_MP_TAC(RING_RULE
   `l IN ring_carrier r /\ la IN ring_carrier r /\ s IN ring_carrier r /\
    s' IN ring_carrier r /\ ring_mul r l s = la /\ ring_mul r la s' = l
    ==> ring_mul r l (ring_mul r s s'):A = ring_mul r l (ring_1 r)`) THEN
  ASM_REWRITE_TAC[]);;

let VALUATION_SUBRING_ROOT_OF_UNITY_SUB_1 = prove
 (`!(k:A ring) v m z p x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ z IN ring_carrier k /\ ring_order k z = p /\
        x IN ring_carrier k /\ ring_pow k x p = ring_1 k /\
        ~(x = ring_1 k)
        ==> ?s. ring_unit (subring_generated k v) s /\
                ring_sub k x (ring_1 k) =
                ring_mul k (ring_sub k z (ring_1 k)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (SUBST_ALL_TAC o CONJUNCT1)) THEN
  MATCH_MP_TAC VALUATION_SUBRING_CYCLOTOMIC_UNIT THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `p:num`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `~(ring_pow k (z:A) a = ring_1 k)` THEN
  ASM_SIMP_TAC[RING_POW_EQ_1]);;

(* ------------------------------------------------------------------------- *)
(* Divisibility in a valuation ring. An element x of v that is not l         *)
(* times an element of m divides l; hence the product of n such elements     *)
(* divides l^n.                                                              *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_NOT_MULTIPLE = prove
 (`!(k:A ring) v m l x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        l IN v /\ x IN v /\
        ~(?y. y IN m /\ x = ring_mul k l y)
        ==> ?a. a IN v /\ l = ring_mul k x a`,
  let lemma1 = prove
   (`!f l x:A. field f /\ l IN ring_carrier f /\ x IN ring_carrier f /\
               ~(x = ring_0 f)
               ==> l = ring_mul f x (ring_mul f l (ring_inv f x))`,
    FIELD_TAC)
  and lemma2 = prove
   (`!f l x:A. field f /\ l IN ring_carrier f /\ x IN ring_carrier f /\
               ~(x = ring_0 f) /\ ~(l = ring_0 f)
               ==> x = ring_mul f l
                         (ring_inv f (ring_mul f l (ring_inv f x)))`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(l:A) IN ring_carrier k /\ (x:A) IN ring_carrier k /\ ring_0 k IN v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:A->bool) SUBSET v` THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN REPEAT DISCH_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(?y:A. y IN m /\ x = ring_mul k l y)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_0 k:A` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_mul k l (ring_inv k x):A IN v` THENL
   [EXISTS_TAC `ring_mul k l (ring_inv k x):A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul k l (ring_inv k x):A IN v)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV];
    ALL_TAC] THEN
  UNDISCH_TAC `~(?y:A. y IN m /\ x = ring_mul k l y)` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  EXISTS_TAC `ring_inv k (ring_mul k l (ring_inv k x)):A` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_INV];
    MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[]]);;

let VALUATION_SUBRING_PRODUCT_NOT_MULTIPLE = prove
 (`!(k:A ring) v m l (x:K->A) s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        l IN v /\ FINITE s /\
        (!j. j IN s
             ==> x j IN v /\ ~(?y. y IN m /\ x j = ring_mul k l y))
        ==> ?a. a IN v /\
                ring_pow k l (CARD s) = ring_mul k (ring_product k s x) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:A. y IN v ==> y IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC
   `!j:K. j IN s
          ==> x j IN v /\ ~(?y:A. y IN m /\ x j = ring_mul k l y)` THEN
  UNDISCH_TAC `FINITE (s:K->bool)` THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_1 k:A` THEN
    ASM_SIMP_TAC[CARD_CLAUSES; RING_PRODUCT_CLAUSES; ring_pow; RING_MUL_LID;
                 RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  REMOVE_THEN "IH" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A`;
                 `(x:K->A) j`] VALUATION_SUBRING_NOT_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `aj:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  EXISTS_TAC `ring_mul k aj a':A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; ring_pow; RING_PRODUCT_CLAUSES] THEN
  MATCH_MP_TAC(RING_RULE
   `xj IN ring_carrier r /\ aj IN ring_carrier r /\ P IN ring_carrier r /\
    a' IN ring_carrier r /\ l IN ring_carrier r /\ ln IN ring_carrier r /\
    ring_mul r xj aj = l /\ ln = ring_mul r P a'
    ==> ring_mul r l ln:A =
        ring_mul r (ring_mul r xj P) (ring_mul r aj a')`) THEN
  ASM_SIMP_TAC[RING_PRODUCT; RING_POW; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The powers of an element of an ideal lie in the ideal; two distinct       *)
(* p-th roots of 1 differ by a unit of v times z - 1.                        *)
(* ------------------------------------------------------------------------- *)

let IN_RING_IDEAL_POW = prove
 (`!r j (x:A) n.
        ring_ideal r j /\ x IN j /\ ~(n = 0) ==> ring_pow r x n IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = SUC(n - 1)` SUBST1_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; REWRITE_TAC[ring_pow]] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_POW THEN
  ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]);;

let VALUATION_SUBRING_ROOTS_OF_UNITY_SUB = prove
 (`!(k:A ring) v m z p x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ z IN ring_carrier k /\ ring_order k z = p /\
        x IN ring_carrier k /\ ring_pow k x p = ring_1 k /\
        y IN ring_carrier k /\ ring_pow k y p = ring_1 k /\ ~(x = y)
        ==> ?s. ring_unit (subring_generated k v) s /\
                ring_sub k x y = ring_mul k (ring_sub k z (ring_1 k)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (subring_generated k v) (y:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ROOT_UNIT THEN
    MAP_EVERY EXISTS_TAC [`m:A->bool`; `p:num`] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    MP_TAC(ISPEC `subring_generated k (v:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y (ring_pow k y (p - 1)):A = ring_1 k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_pow k (y:A) p = ring_1 k` THEN
    SUBGOAL_THEN `p = SUC(p - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
    THENL
     [MP_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime p`)) THEN ARITH_TAC;
      REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_pow k (y:A) (p - 1)) p = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k x (ring_pow k y (p - 1)):A IN ring_carrier k /\
    ring_pow k (ring_mul k x (ring_pow k y (p - 1))) p = ring_1 k /\
    ring_mul k (ring_mul k x (ring_pow k y (p - 1))) y = x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_MUL_POW; RING_MUL_LID; RING_1] THEN
    MATCH_MP_TAC(RING_RULE
     `x IN ring_carrier r /\ y IN ring_carrier r /\ yq IN ring_carrier r /\
      ring_mul r y yq = ring_1 r
      ==> ring_mul r (ring_mul r x yq) y:A = x`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `zt:A = ring_mul k x (ring_pow k y (p - 1))` THEN
  SUBGOAL_THEN `~(zt:A = ring_1 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(x:A = y)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mul k zt y:A = x` THEN
    ASM_SIMP_TAC[RING_MUL_LID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `p:num`;
                 `zt:A`] VALUATION_SUBRING_ROOT_OF_UNITY_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul k y s0:A` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `y:A`; `s0:A`]
      RING_UNIT_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:A) IN ring_carrier k /\ ring_sub k z (ring_1 k) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
      check (fun th -> concl th =
             `ring_unit (subring_generated k v) (s0:A)`)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `x IN ring_carrier r /\ y IN ring_carrier r /\ zt IN ring_carrier r /\
    s0 IN ring_carrier r /\ l IN ring_carrier r /\
    ring_mul r zt y = x /\ ring_sub r zt (ring_1 r) = ring_mul r l s0
    ==> ring_sub r x y:A = ring_mul r l (ring_mul r y s0)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The p-th roots of an element that are congruent to 1 modulo (z - 1) m:    *)
(* there is at most one. Two of them differ by a p-th root of 1, and for a   *)
(* p-th root x of 1 other than 1 the element x - 1 is a unit times z - 1.    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_PTH_ROOT_NEAR_ONE_UNIQUE = prove
 (`!(k:A ring) v m z p b1 b2.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ z IN ring_carrier k /\ ring_order k z = p /\
        ring_sub k z (ring_1 k) IN m /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\
        ring_pow k b1 p = ring_pow k b2 p /\
        (?y. y IN m /\
             ring_sub k b1 (ring_1 k) =
             ring_mul k (ring_sub k z (ring_1 k)) y) /\
        (?y. y IN m /\
             ring_sub k b2 (ring_1 k) =
             ring_mul k (ring_sub k z (ring_1 k)) y)
        ==> b1 = b2`,
  let lemma = prove
   (`!f b1 b2:A. field f /\ b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
                 ~(b1 = ring_0 f)
                 ==> ring_mul f b1 (ring_mul f b2 (ring_inv f b1)) = b2`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c:A. c IN m ==> c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN v ==> c IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k z (ring_1 k):A IN ring_carrier k /\
    ~(ring_sub k z (ring_1 k):A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN
  SUBGOAL_THEN
   `(y:A) IN v /\ (y':A) IN v /\ y IN ring_carrier k /\
    y' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* an element congruent to 1 modulo l m is not 0 *)
  SUBGOAL_THEN
   `!b c:A. b IN ring_carrier k /\ c IN m /\
            ring_sub k b (ring_1 k) = ring_mul k l c
            ==> ~(b = ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(ring_1 k:A IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k:A = ring_neg k (ring_mul k l c)` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_sub k b (ring_1 k):A = ring_mul k l c` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_ACCEPT_TAC(RING_RULE
       `ring_1 r:A =
        ring_neg r (ring_sub r (ring_0 r) (ring_1 r))`);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_mul k l c:A`] IN_RING_IDEAL_NEG) THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `l:A`; `c:A`] IN_RING_IDEAL_RMUL) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b1:A = ring_0 k) /\ ~(b2:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
     [EXISTS_TAC `y:A`; EXISTS_TAC `y':A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k b2 (ring_inv k b1):A IN ring_carrier k /\
    ring_mul k b1 (ring_mul k b2 (ring_inv k b1)) = b2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV] THEN MATCH_MP_TAC lemma THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `zt:A = ring_mul k b2 (ring_inv k b1)` THEN
  SUBGOAL_THEN `ring_pow k (zt:A) p = ring_1 k` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (b2:A) p`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
                 FIELD_POW_EQ_0; RING_MUL_RID] THEN
    MP_TAC(ISPECL [`k:A ring`; `b1:A`; `zt:A`; `p:num`] RING_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `zt:A = ring_1 k` THENL
   [UNDISCH_TAC `ring_mul k b1 zt:A = b2` THEN ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `p:num`;
                 `zt:A`] VALUATION_SUBRING_ROOT_OF_UNITY_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s:A) IN v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
      check (fun th -> concl th =
             `ring_unit (subring_generated k v) (s:A)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A) IN m` MP_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `ring_unit (subring_generated k v) (s:A)` THEN
    ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `s:A = ring_sub k (ring_sub k y' y) (ring_mul k s (ring_mul k l y))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `b1 IN ring_carrier r /\ b2 IN ring_carrier r /\
      zt IN ring_carrier r /\ l IN ring_carrier r /\
      s IN ring_carrier r /\ y IN ring_carrier r /\ y' IN ring_carrier r /\
      ring_mul r b1 zt = b2 /\ ring_sub r zt (ring_1 r) = ring_mul r l s /\
      ring_sub r b1 (ring_1 r) = ring_mul r l y /\
      ring_sub r b2 (ring_1 r) = ring_mul r l y'
      ==> ring_mul r l s:A =
          ring_mul r l (ring_sub r (ring_sub r y' y)
                                   (ring_mul r s (ring_mul r l y)))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `ring_sub k y' y:A`; `ring_mul k s (ring_mul k l y):A`]
    IN_RING_IDEAL_SUB) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `y':A`; `y:A`] IN_RING_IDEAL_SUB) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `s:A`; `ring_mul k l y:A`] IN_RING_IDEAL_LMUL) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `l:A`; `y:A`] IN_RING_IDEAL_RMUL) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* An element congruent to 1 modulo m is a unit of v.                        *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_ONE_ADD_UNIT = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ ring_sub k x (ring_1 k) IN m
        ==> ring_unit (subring_generated k v) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `x:A = ring_add k (ring_sub k x (ring_1 k)) (ring_1 k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `x IN ring_carrier r
        ==> x:A = ring_add r (ring_sub r x (ring_1 r)) (ring_1 r)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(m:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `x:A`;
                 `ring_sub k x (ring_1 k):A`] IN_RING_IDEAL_SUB) THEN
  ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED; RING_RULE
   `x IN ring_carrier r
    ==> ring_sub r x (ring_sub r x (ring_1 r)):A = ring_1 r`]);;

(* ------------------------------------------------------------------------- *)
(* The p-th root nearest 1. Let l = z - 1 lie in m and w - 1 = l^p l^(p-1) d *)
(* with d in v. For a root c of X^p = w the product of the c - z^j, j < p,   *)
(* is w - 1. Not every factor divides l, else l^p would divide into          *)
(* l^(2p-1) d times an element of v; so some c - z^j0 lies in l m, the other *)
(* factors do not (they differ from it by a unit times l) and divide l, and  *)
(* c - z^j0 is l^p times an element of v. Then b = c z^(p-j0) is a p-th      *)
(* root of w with b - 1 in l^p v.                                            *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_PTH_ROOT_NEAR_ONE = prove
 (`!(k:A ring) v m z p w d.
        algebraically_closed_field k /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ z IN ring_carrier k /\ ring_order k z = p /\
        ring_sub k z (ring_1 k) IN m /\
        w IN ring_carrier k /\ d IN v /\
        ring_sub k w (ring_1 k) =
        ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) p)
                   (ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) (p - 1))
                               d)
        ==> ?b y. b IN ring_carrier k /\ ring_pow k b p = w /\ y IN v /\
                  ring_sub k b (ring_1 k) =
                  ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) p) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p - 1 = 0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP PRIME_GE_2 (ASSUME `prime p`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN m ==> c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN v ==> c IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k z (ring_1 k):A IN ring_carrier k /\
    ~(ring_sub k z (ring_1 k):A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN
  SUBGOAL_THEN `ring_unit (subring_generated k v) (ring_1 k:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `subring_generated k (v:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `p:num`]
      VALUATION_SUBRING_ROOT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow k (l:A) n IN ring_carrier k /\
        ~(ring_pow k l n = ring_0 k) /\ ring_pow k l n IN v`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(n = 0) ==> ring_pow k (l:A) n IN m` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `l:A`;
                   `n:num`] IN_RING_IDEAL_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  (* w is a unit of v, and so is a root c1 of X^p = w *)
  SUBGOAL_THEN `ring_unit (subring_generated k v) (w:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_ONE_ADD_UNIT THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_pow k (l:A) p`;
                   `ring_mul k (ring_pow k l (p - 1)) d:A`]
      IN_RING_IDEAL_RMUL) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c1:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `c1:A`; `p:num`]
      VALUATION_SUBRING_ROOT_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_pow k (z:A) j IN v /\ ring_pow k z j IN ring_carrier k /\
        ring_pow k (ring_pow k z j) p = ring_1 k /\
        ring_sub k c1 (ring_pow k z j) IN v /\
        ring_sub k c1 (ring_pow k z j) IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ring_pow k (z:A) j IN v` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; IN_SUBRING_SUB] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c1:A`]
    RING_PRODUCT_SUB_ROOTS_OF_UNITY) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
  (* exactly one factor c1 - z^j0 lies in l m *)
  SUBGOAL_THEN
   `?j0. j0 < p /\
         !j. j < p /\ ~(j = j0)
             ==> ~(?y:A. y IN m /\
                         ring_sub k c1 (ring_pow k z j) = ring_mul k l y)`
  (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `?j0 y0:A. j0 < p /\ y0 IN m /\
                ring_sub k c1 (ring_pow k z j0) = ring_mul k l y0`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A`;
        `\j:num. ring_sub k (c1:A) (ring_pow k z j)`; `{j:num | j < p}`]
       VALUATION_SUBRING_PRODUCT_NOT_MULTIPLE) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
      REWRITE_TAC[NOT_IMP; TAUT `((a ==> b) ==> F) <=> a /\ ~b`] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        DISCH_THEN(X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC
         `~(?j0 y0:A. j0 < p /\ y0 IN m /\
                      ring_sub k c1 (ring_pow k z j0) = ring_mul k l y0)` THEN
        REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`j:num`; `y1:A`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
      UNDISCH_TAC `~(ring_1 k:A IN m)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_1 k:A = ring_mul k (ring_pow k l (p - 1)) (ring_mul k d a)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (l:A) p`] THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL;
                     RING_MUL_RID] THEN
        MATCH_MP_TAC(RING_RULE
         `lp IN ring_carrier r /\ lq IN ring_carrier r /\
          d IN ring_carrier r /\ a IN ring_carrier r /\
          ring_mul r (ring_mul r lp (ring_mul r lq d)) a = lp
          ==> lp:A = ring_mul r lp (ring_mul r lq (ring_mul r d a))`) THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                       `ring_pow k (l:A) (p - 1)`; `ring_mul k d a:A`]
          IN_RING_IDEAL_RMUL) THEN
        ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
        DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `j0:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `p:num`;
                   `ring_pow k (z:A) j0`; `ring_pow k (z:A) j`]
      VALUATION_SUBRING_ROOTS_OF_UNITY_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_IMP; TAUT `((a ==> b) ==> F) <=> a /\ ~b`] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `j0:num`; `j:num`]
        RING_POW_EQ_LT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(s:A) IN v` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
        check (fun th -> concl th =
               `ring_unit (subring_generated k v) (s:A)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A) IN m` MP_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC `ring_unit (subring_generated k v) (s:A)` THEN
      ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN `s:A = ring_sub k y1 y0` SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:A`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB] THEN
      MP_TAC(INST [`ring_pow k (z:A) j`,`zj:A`;
                   `ring_pow k (z:A) j0`,`zj0:A`]
       (RING_RULE
        `c1 IN ring_carrier k /\ zj IN ring_carrier k /\
         zj0 IN ring_carrier k /\ l IN ring_carrier k /\
         s IN ring_carrier k /\ y1 IN ring_carrier k /\
         y0 IN ring_carrier k /\
         ring_sub k c1 zj = ring_mul k l y1 /\
         ring_sub k c1 zj0 = ring_mul k l y0 /\
         ring_sub k zj0 zj = ring_mul k l s
         ==> ring_mul k l s:A = ring_mul k l (ring_sub k y1 y0)`)) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `y1:A`; `y0:A`] IN_RING_IDEAL_SUB) THEN
      ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED]];
    ALL_TAC] THEN
  (* the other factors divide l, so c1 - z^j0 is l^p times an element of v *)
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:A`;
    `\j:num. ring_sub k (c1:A) (ring_pow k z j)`;
    `{j:num | j < p} DELETE j0`]
   VALUATION_SUBRING_PRODUCT_NOT_MULTIPLE) THEN
  ASM_SIMP_TAC[FINITE_DELETE; FINITE_NUMSEG_LT; CARD_DELETE; CARD_NUMSEG_LT;
               IN_DELETE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':A`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\j:num. ring_sub k (c1:A) (ring_pow k z j)`;
    `{j:num | j < p}`; `j0:num`] RING_PRODUCT_DELETE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub k c1 (ring_pow k z j0):A =
    ring_mul k (ring_pow k l p) (ring_mul k d a')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (l:A) (p - 1)`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
    MP_TAC(INST
     [`ring_sub k c1 (ring_pow k z j0):A`,`xj:A`;
      `ring_product k ({j:num | j < p} DELETE j0)
                    (\j. ring_sub k (c1:A) (ring_pow k z j))`,`pd:A`;
      `ring_pow k (l:A) p`,`lp:A`; `ring_pow k (l:A) (p - 1)`,`lq:A`]
     (RING_RULE
      `xj IN ring_carrier k /\ pd IN ring_carrier k /\
       a' IN ring_carrier k /\ d IN ring_carrier k /\
       lp IN ring_carrier k /\ lq IN ring_carrier k /\
       ring_mul k pd a' = lq /\
       ring_mul k xj pd = ring_mul k lp (ring_mul k lq d)
       ==> ring_mul k lq xj:A =
           ring_mul k lq (ring_mul k lp (ring_mul k d a'))`)) THEN
    ASM_SIMP_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k z (p - j0)) (ring_pow k z j0):A = ring_1 k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD;
                 ARITH_RULE `j0 < p ==> p - j0 + j0 = p`];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k c1 (ring_pow k z (p - j0)):A`;
    `ring_mul k (ring_pow k z (p - j0)) (ring_mul k d a'):A`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_RID];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    MP_TAC(INST
     [`ring_pow k (z:A) (p - j0)`,`zq:A`; `ring_pow k (z:A) j0`,`zj0:A`;
      `ring_pow k (l:A) p`,`lp:A`; `ring_mul k d a':A`,`da:A`]
     (RING_RULE
      `c1 IN ring_carrier k /\ zq IN ring_carrier k /\
       zj0 IN ring_carrier k /\ lp IN ring_carrier k /\
       da IN ring_carrier k /\ ring_mul k zq zj0 = ring_1 k /\
       ring_sub k c1 zj0 = ring_mul k lp da
       ==> ring_sub k (ring_mul k c1 zq) (ring_1 k):A =
           ring_mul k lp (ring_mul k zq da)`)) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The layers. The element l = z - 1 and its powers lie in the valuation     *)
(* ring of every layer F_f.                                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_LAMBDA = prove
 (`!(k:A ring) v m p f z.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p
        ==> ring_sub k z (ring_1 k) IN m /\
            ~(ring_sub k z (ring_1 k) = ring_0 k) /\
            ring_sub k z (ring_1 k) IN ring_carrier k /\
            ring_sub k z (ring_1 k) IN v /\
            ring_sub k z (ring_1 k) IN local_layer_field k m p f /\
            (!n. ring_pow k (ring_sub k z (ring_1 k)) n IN v /\
                 ring_pow k (ring_sub k z (ring_1 k)) n IN
                 local_layer_field k m p f /\
                 ring_pow k (ring_sub k z (ring_1 k)) n IN ring_carrier k /\
                 ~(ring_pow k (ring_sub k z (ring_1 k)) n = ring_0 k)) /\
            (!n. ~(n = 0) ==> ring_pow k (ring_sub k z (ring_1 k)) n IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `z:A`]
    QBAR_PRIME_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN
  SUBGOAL_THEN
   `(l:A) IN ring_carrier k /\ l IN v /\ l IN local_layer_field k m p f`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "l" THEN MATCH_MP_TAC RING_SUB THEN
      ASM_REWRITE_TAC[RING_1];
      UNDISCH_TAC `(m:A->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "l" THEN MATCH_MP_TAC IN_SUBFIELD_SUB THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_1; RING_POW_ONE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBFIELD_POW THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `l:A`;
                   `n:num`] IN_RING_IDEAL_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* An element w of F_f congruent to 1 modulo l^(2p-1) is the p-th power of   *)
(* an element b of F_f congruent to 1 modulo l^p: the root nearest 1 is      *)
(* unique, and the elements of G_f map it to a root of the same kind.        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_PTH_ROOT = prove
 (`!(k:A ring) v m p f z w d.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p /\
        w IN local_layer_field k m p f /\ d IN v /\
        ring_sub k w (ring_1 k) =
        ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) p)
                   (ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) (p - 1))
                               d)
        ==> ?b y. b IN v /\ b IN local_layer_field k m p f /\
                  ring_pow k b p = w /\
                  y IN v /\ y IN local_layer_field k m p f /\
                  ring_sub k b (ring_1 k) =
                  ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) p) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p - 1 = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A) IN ring_carrier k /\
    !t:A->A. t IN group_carrier(local_layer_group k m p f) ==> t w = w`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:A) IN local_layer_field k m p f` THEN
    REWRITE_TAC[local_layer_field; IN_FIXED_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `p:num`;
                 `w:A`; `d:A`] VALUATION_SUBRING_PTH_ROOT_NEAR_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!c:A. c IN v ==> c IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k l (ring_pow k l (p - 1)):A = ring_pow k l p`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN `p = SUC(p - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A) IN v` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `b:A`]
      VALUATION_SUBRING_ONE_ADD_UNIT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                     `ring_pow k (l:A) p`; `y:A`] IN_RING_IDEAL_RMUL) THEN
      ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; PRIME_IMP_NZ];
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the elements of G_f fix b and y *)
  SUBGOAL_THEN
   `!t:A->A. t IN group_carrier(local_layer_group k m p f)
             ==> t b = b /\ t y = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                   `t:A->A`] LOCAL_LAYER_GROUP_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n. (t:A->A) (ring_pow k l n) = ring_pow k l n`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `ring_pow k (l:A) n IN local_layer_field k m p f`
      MP_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[local_layer_field; IN_FIXED_FIELD] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k ((t:A->A) b) (ring_1 k) =
      ring_mul k (ring_pow k l p) (t y)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`b:A`; `ring_1 k:A`]
       (MATCH_MP RING_HOMOMORPHISM_SUB
         (ASSUME `ring_homomorphism (k,k) (t:A->A)`))) THEN
      MP_TAC(SPECL [`ring_pow k (l:A) p`; `y:A`]
       (MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism (k,k) (t:A->A)`))) THEN
      ASM_SIMP_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
         (ASSUME `ring_homomorphism (k,k) (t:A->A)`)] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_PTH_ROOT_NEAR_ONE_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `v:A->bool`; `m:A->bool`; `z:A`; `p:num`] THEN
      ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`b:A`; `p:num`]
         (MATCH_MP RING_HOMOMORPHISM_POW
           (ASSUME `ring_homomorphism (k,k) (t:A->A)`))) THEN
        ASM_SIMP_TAC[] THEN MESON_TAC[];
        EXISTS_TAC `ring_mul k (ring_pow k l (p - 1)) ((t:A->A) y)` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                         `ring_pow k (l:A) (p - 1)`; `(t:A->A) y`]
            IN_RING_IDEAL_RMUL) THEN
          ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED];
          ASM_SIMP_TAC[RING_MUL_ASSOC]];
        EXISTS_TAC `ring_mul k (ring_pow k l (p - 1)) (y:A)` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                         `ring_pow k (l:A) (p - 1)`; `y:A`]
            IN_RING_IDEAL_RMUL) THEN
          ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED];
          ASM_SIMP_TAC[RING_MUL_ASSOC]]];
      DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (l:A) p`] THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC
       `ring_sub k ((t:A->A) b) (ring_1 k) =
        ring_mul k (ring_pow k l p) (t y)` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b:A`; `y:A`] THEN
  ASM_SIMP_TAC[local_layer_field; IN_FIXED_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The principal units of O_f: the units u with u - 1 in l^j O_f.            *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_PRINCIPAL_UNITS = prove
 (`!(k:A ring) v m p f z j u.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p
        ==> (u IN principal_units (local_layer_ring k v m p f)
                    (m INTER local_layer_field k m p f) j <=>
             ring_unit (local_layer_ring k v m p f) u /\
             ?c. c IN v /\ c IN local_layer_field k m p f /\
                 ring_sub k u (ring_1 k) =
                 ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) j) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_RING_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  SUBGOAL_THEN `(l:A) IN ring_carrier(local_layer_ring k v m p f)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
  REWRITE_TAC[ring_divides; LOCAL_LAYER_RING] THEN
  ASM_REWRITE_TAC[IN_INTER] THEN
  ASM_CASES_TAC `ring_unit (local_layer_ring k v m p f) (u:A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`local_layer_ring (k:A ring) v m p f`; `u:A`;
                 `ring_1 (local_layer_ring (k:A ring) v m p f)`]
    RING_SUB) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_1] THEN
  REWRITE_TAC[LOCAL_LAYER_RING] THEN ASM_REWRITE_TAC[IN_INTER] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* In O_f the ideal (p) is the (p - 1)-th power of the maximal ideal, and    *)
(* O_f contains the p p-th roots of 1 of k.                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_PRIME_IDEAL_POW = prove
 (`!(k:A ring) v m p f z.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f /\ z IN ring_carrier k /\ ring_order k z = p
        ==> ideal_generated (local_layer_ring k v m p f)
              {ring_of_num (local_layer_ring k v m p f) p} =
            ideal_pow (local_layer_ring k v m p f)
              (m INTER local_layer_field k m p f) (p - 1)`,
  let lemma = prove
   (`!f lq u:A. field f /\ lq IN ring_carrier f /\ u IN ring_carrier f /\
                ~(lq = ring_0 f)
                ==> u = ring_mul f (ring_mul f lq u) (ring_inv f lq)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_RING_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `z:A`]
    QBAR_PRIME_UNIT_LAMBDA_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) o
   CONJUNCT2 o CONJUNCT2) THEN
  ABBREV_TAC `l:A = ring_sub k z (ring_1 k)` THEN
  SUBGOAL_THEN `(l:A) IN ring_carrier(local_layer_ring k v m p f)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p:A IN v /\
    ring_of_num k p IN local_layer_field k m p f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`local_layer_ring (k:A ring) v m p f`; `p:num`]
      RING_OF_NUM) THEN
    REWRITE_TAC[LOCAL_LAYER_RING] THEN ASM_REWRITE_TAC[IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN v ==> c IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u0:A) IN v /\ u0 IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
      check (fun th -> concl th =
             `ring_unit (subring_generated k v) (u0:A)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u0:A) IN local_layer_field k m p f` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `u0:A = ring_mul k (ring_of_num k p)
                        (ring_inv k (ring_pow k l (p - 1)))`
    SUBST1_TAC THENL
     [UNDISCH_THEN
       `ring_mul k (ring_pow k l (p - 1)) u0:A = ring_of_num k p`
       (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `u0:A`] LOCAL_LAYER_RING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_unit; LOCAL_LAYER_RING] THEN
  ASM_REWRITE_TAC[IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IDEALS_GENERATED_SING_EQ o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LOCAL_LAYER_RING] THEN ASM_REWRITE_TAC[IN_INTER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ring_associates; ring_divides; LOCAL_LAYER_RING] THEN
  ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
   [EXISTS_TAC `u0:A` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `u1:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `lq IN ring_carrier r /\ u0 IN ring_carrier r /\
      u1 IN ring_carrier r /\ pe IN ring_carrier r /\
      ring_mul r lq u0 = pe /\ ring_mul r u0 u1 = ring_1 r
      ==> lq:A = ring_mul r pe u1`) THEN
    ASM_SIMP_TAC[]]);;

let LOCAL_LAYER_ROOTS_OF_UNITY = prove
 (`!(k:A ring) v m p f.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f
        ==> {x | x IN ring_carrier(local_layer_ring k v m p f) /\
                 ring_pow (local_layer_ring k v m p f) x p =
                 ring_1 (local_layer_ring k v m p f)}
            HAS_SIZE p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_FIELD_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[LOCAL_LAYER_RING] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    UNDISCH_TAC `local_layer_field (k:A ring) m p f SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `p:num`]
    VALUATION_SUBRING_ROOT_UNIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPEC `subring_generated k (v:A->bool)` RING_UNIT_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The units of O_f modulo p-th powers.                                      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_LAYER_UNITS_MOD_POWERS = prove
 (`!(k:A ring) v m p f.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f
        ==> group_carrier
             (quotient_group (unit_group(local_layer_ring k v m p f))
               {ring_pow (local_layer_ring k v m p f) x p | x |
                ring_unit (local_layer_ring k v m p f) x})
            HAS_SIZE p * (p EXP f) EXP (p - 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LOCAL_PLACE_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(REWRITE_RULE[HAS_SIZE]
   (ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
     LOCAL_LAYER_ROOTS_OF_UNITY)) THEN
  MP_TAC(REWRITE_RULE[HAS_SIZE]
   (ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
     LOCAL_LAYER_RING_RESIDUE_CARD)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`local_layer_ring (k:A ring) v m p f`;
    `m INTER local_layer_field (k:A ring) m p f`; `p:num`; `p - 1`]
   DVR_UNITS_MOD_POWERS_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_RING_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOCAL_LAYER_PRIME_IDEAL_POW THEN EXISTS_TAC `z:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p - 1 + 1 = p` SUBST1_TAC THENL
   [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j u:A. u IN principal_units (local_layer_ring k v m p f)
                   (m INTER local_layer_field k m p f) j <=>
            ring_unit (local_layer_ring k v m p f) u /\
            ?c. c IN v /\ c IN local_layer_field k m p f /\
                ring_sub k u (ring_1 k) =
                ring_mul k (ring_pow k (ring_sub k z (ring_1 k)) j) c`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC LOCAL_LAYER_PRINCIPAL_UNITS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`] LOCAL_LAYER_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `w:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!c:A. c IN v ==> c IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `w:A`] LOCAL_LAYER_RING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `z:A`; `w:A`; `c:A`] LOCAL_LAYER_PTH_ROOT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; GSYM RING_MUL_ASSOC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[LOCAL_LAYER_RING] THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`;
                 `b:A`] LOCAL_LAYER_RING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VALUATION_SUBRING_ONE_ADD_UNIT THEN
  EXISTS_TAC `m:A->bool` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                 `ring_pow k (ring_sub k z (ring_1 k)) p:A`; `y:A`]
    IN_RING_IDEAL_RMUL) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED]);;

let LOCAL_LAYER_UNITS_REPRESENTATIVES = prove
 (`!(k:A ring) v m p f.
        qbar_setting k /\ prime p /\ valuation_lies_over k (v,m) p /\
        1 <= f
        ==> ?r. FINITE r /\ CARD r <= p * (p EXP f) EXP (p - 1) /\
                (!x. x IN r ==> ring_unit (local_layer_ring k v m p f) x) /\
                !u. ring_unit (local_layer_ring k v m p f) u
                    ==> ?x w. x IN r /\
                              ring_unit (local_layer_ring k v m p f) w /\
                              u = ring_mul k x (ring_pow k w p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `f:num`]
    LOCAL_LAYER_UNITS_MOD_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c:A. ring_unit (local_layer_ring k v m p f) c ==> c IN ring_carrier k`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    REWRITE_TAC[local_layer_ring] THEN
    MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_pow (local_layer_ring k v m p f) x p | x |
     ring_unit (local_layer_ring (k:A ring) v m p f) x}
    subgroup_of unit_group(local_layer_ring k v m p f)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `{ring_pow (local_layer_ring k v m p f) x p | x |
       ring_unit (local_layer_ring (k:A ring) v m p f) x} =
      IMAGE (\x. group_pow (unit_group (local_layer_ring k v m p f)) x p)
            (group_carrier(unit_group(local_layer_ring (k:A ring) v m p f)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(local_layer_ring (k:A ring) v m p f)` THEN
    SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP;
             CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  ABBREV_TAC
   `pw = {ring_pow (local_layer_ring k v m p f) x p | x |
          ring_unit (local_layer_ring (k:A ring) v m p f) x}` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`unit_group(local_layer_ring (k:A ring) v m p f)`;
                 `pw:A->bool`] RIGHT_COSET_REPRESENTATIVES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`unit_group(local_layer_ring (k:A ring) v m p f)`;
                 `pw:A->bool`; `r0:A->bool`]
    RIGHT_COSET_REPRESENTATIVES_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(local_layer_ring (k:A ring) v m p f)`;
                 `pw:A->bool`] QUOTIENT_GROUP_CARRIER) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `r0:A->bool` THEN ASM_SIMP_TAC[LE_REFL] THEN
  SUBGOAL_THEN
   `!x:A. x IN r0 ==> ring_unit (local_layer_ring k v m p f) x`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(r0:A->bool) SUBSET
      group_carrier(unit_group(local_layer_ring k v m p f))` THEN
    REWRITE_TAC[SUBSET; UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `!x:A. x IN group_carrier (unit_group (local_layer_ring k v m p f))
          ==> ?!y. y IN r0 /\
                   x IN right_coset
                         (unit_group (local_layer_ring k v m p f)) pw y` THEN
  DISCH_THEN(MP_TAC o SPEC `u:A`) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[right_coset; group_setmul; UNIT_GROUP; IN_ELIM_THM; IN_SING] THEN
  EXPAND_TAC "pw" THEN REWRITE_TAC[IN_ELIM_THM; LOCAL_LAYER_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) ASSUME_TAC)
   ASSUME_TAC) THEN
  EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_loc_units_saved_interface;;
type_invention_error := mg_loc_units_saved_tie;;
