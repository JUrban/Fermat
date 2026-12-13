(* ========================================================================= *)
(* q-twists and the generic Phi layer.                                       *)
(*                                                                           *)
(* laurent_qtwist k u z: the q-twist f(q) |-> f(u q) of a Laurent series     *)
(* over a field k by a nonzero u (coefficient i times u^i, i an integer).    *)
(*                                                                           *)
(* Statements: RING_HOMOMORPHISM_LAURENT_QTWIST (the q-twist as a ring       *)
(* homomorphism), LAURENT_QTWIST_QTWIST, LAURENT_QTWIST_QEXPAND and          *)
(* LAURENT_COEFF_QTWIST. The file needs FLT/modcurve_laurent.ml.             *)
(*                                                                           *)
(* LAURENT_QTWIST_1, LAURENT_QTWIST_INJECTIVE, the coset substitution        *)
(* laurent_cosetsubst k c a b = laurent_qexpand k (a * a) o laurent_qtwist k *)
(* (c^(a b)), RING_HOMOMORPHISM_LAURENT_COSETSUBST (the coset substitution   *)
(* as a ring homomorphism) and LAURENT_COEFF_COSETSUBST (its coefficients).  *)
(* It also needs FLT/modcurve_phi.ml.                                        *)
(*                                                                           *)
(* The coset indices modular_coseta l i and modular_cosetb l i with          *)
(* MODULAR_COSETA_0, MODULAR_COSETB_0, MODULAR_COSETA_SUC,                   *)
(* MODULAR_COSETB_SUC and MODULAR_COSETA_NONZERO; the conjugate family       *)
(* modular_phiconj k l c i, the coset substitution of modular_jq k by those  *)
(* indices, with MODULAR_PHICONJ_0 and MODULAR_PHICONJ_SUC; the product      *)
(* polynomial laurent_phiprod k l f, the product of X - f i for i = 0..l     *)
(* over k((q)), with MONIC_LAURENT_PHIPROD, POLY_DEG_LAURENT_PHIPROD,        *)
(* LAURENT_PHIPROD_NONZERO and POLY_EVAL_LAURENT_PHIPROD_CONJ.               *)
(*                                                                           *)
(* The pole order bound laurent_poleorder_le k f n, the simple pole          *)
(* condition laurent_simplepole k f with LAURENT_SIMPLEPOLE_POLEORDER_LE,    *)
(* integral coefficients laurent_intcoeffs f and the descent condition       *)
(* modular_phigen_descends k h l c cf: the coefficients of laurent_phiprod   *)
(* k l (modular_phiconj k l c) are the images under h of the q-expansions    *)
(* of the cf n.                                                              *)
(*                                                                           *)
(* LAURENT_COEFF_SUM_QTWIST (the coefficients of the sum of the q-twists by  *)
(* the l powers of an element z of order l) and                              *)
(* RING_HOMOMORPHISM_PRIMROOT_PERMUTES (for l prime, a ring endomorphism g   *)
(* of a field permutes the powers of z: g(z^b) = z^(e b) with e a            *)
(* permutation of {b | b < l}).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 22 theorems of this file are kept.  *)

needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_phi.ml";;

(* ------------------------------------------------------------------------- *)
(* q-twists of Laurent series.                                               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QTWIST = new_definition
 `laurent_qtwist (k:A ring) (u:A) z =
    laurent_of k (\i. ring_mul k (group_zpow (unit_group k) u i)
                                 (laurent_coeff k i z))`;;

let LAURENT_COEFF_QTWIST = prove
 (`!(k:A ring) u (z:((1->num)->A)#((1->num)->A)->bool).
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_qtwist k u z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_qtwist k u z) =
                ring_mul k (group_zpow (unit_group k) u i)
                           (laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. group_zpow (unit_group k) u i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  REWRITE_TAC[LAURENT_QTWIST] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\i. ring_mul k (group_zpow (unit_group k) u i)
                    (laurent_coeff k i (z:((1->num)->A)#((1->num)->A)->bool))`;
    `b:int`] LAURENT_OF) THEN
  ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER; RING_MUL_RZERO]);;

let RING_HOMOMORPHISM_LAURENT_QTWIST =
  let qtw_mul = prove
   (`!(k:A ring) u (z:((1->num)->A)#((1->num)->A)->bool) w.
          field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
          z IN ring_carrier(laurent_field k) /\
          w IN ring_carrier(laurent_field k)
          ==> laurent_qtwist k u (ring_mul (laurent_field k) z w) =
              ring_mul (laurent_field k) (laurent_qtwist k u z)
                                         (laurent_qtwist k u w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `u IN group_carrier(unit_group(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. group_zpow (unit_group k) u i IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?N. (!j. j < --(&N) ==> laurent_coeff k j z = ring_0 (k:A ring)) /\
          (!j. j < --(&N) ==> laurent_coeff k j w = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFF_BOUNDED) THEN
      MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFF_BOUNDED) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `b2:int` THEN DISCH_TAC THEN
      X_GEN_TAC `b1:int` THEN DISCH_TAC THEN
      EXISTS_TAC `num_of_int(abs b1 + abs b2)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `&0:int <= abs a + abs b`] THEN
      ASM_MESON_TAC[INT_ARITH
       `!j b1 b2:int. j < --(abs b1 + abs b2) ==> j < b1 /\ j < b2`];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_MUL] THEN X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                   `w:((1->num)->A)#((1->num)->A)->bool`; `N:num`; `i:int`]
      LAURENT_COEFF_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `laurent_qtwist k u (z:((1->num)->A)#((1->num)->A)->bool)`;
                   `laurent_qtwist k u (w:((1->num)->A)#((1->num)->A)->bool)`;
                   `N:num`; `i:int`] LAURENT_COEFF_MUL) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_MUL_RZERO] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_INT_SEG; RING_MUL;
                 LAURENT_COEFF_IN_CARRIER] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_zpow (unit_group k) u i =
      ring_mul k (group_zpow (unit_group k) u j)
                 (group_zpow (unit_group (k:A ring)) u (i - j))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `j:int`; `i - j:int`]
        GROUP_ZPOW_ADD) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; INT_ARITH `j + (i - j):int = i`];
      ASM_SIMP_TAC[RING_MUL_AC; LAURENT_COEFF_IN_CARRIER; RING_MUL]]) in
  prove
 (`!(k:A ring) u.
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k)
        ==> ring_homomorphism (laurent_field k,laurent_field k)
                              (laurent_qtwist k u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. group_zpow (unit_group k) u i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[LAURENT_COEFF_QTWIST];
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_0; LRF_COEFF_0; RING_MUL_RZERO];
    ASM_SIMP_TAC[GSYM LAURENT_CONST_1] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; LAURENT_CONST; RING_1] THEN
    X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; UNIT_GROUP; RING_MUL_RID; RING_MUL_RZERO;
                 RING_1];
    X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_NEG; LAURENT_COEFF_NEG;
                 RING_MUL_RNEG;
                 LAURENT_COEFF_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`x:((1->num)->A)#((1->num)->A)->bool`;
                         `y:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_ADD; LAURENT_COEFF_ADD;
                 RING_ADD_LDISTRIB; LAURENT_COEFF_IN_CARRIER];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[qtw_mul]]);;

let LAURENT_QTWIST_QTWIST = prove
 (`!(k:A ring) u v z.
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
        v IN ring_carrier k /\ ~(v = ring_0 k) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_qtwist k u (laurent_qtwist k v z) =
            laurent_qtwist k (ring_mul k u v) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k u v IN ring_carrier k /\
                ~(ring_mul k u v = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_UNIT_MUL; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w i. w IN ring_carrier k /\ ~(w = ring_0 k)
          ==> group_zpow (unit_group k) w i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `w:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_QTWIST] THEN X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `v:A`; `i:int`]
    ABELIAN_GROUP_MUL_ZPOW) THEN
  ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT;
               RING_MUL_AC; LAURENT_COEFF_IN_CARRIER]);;

let LAURENT_QTWIST_1 = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_qtwist k (ring_1 k) z = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 k:A`;
    `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFF_QTWIST) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
  MP_TAC(SPEC `i:int` (ISPEC `unit_group(k:A ring)`
    (GEN_ALL GROUP_ZPOW_ID))) THEN
  REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LID; LAURENT_COEFF_IN_CARRIER]);;

let LAURENT_QTWIST_INJECTIVE = prove
 (`!(k:A ring) u z w.
        field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
        z IN ring_carrier(laurent_field k) /\ w IN ring_carrier(laurent_field k)
        ==> (laurent_qtwist k u z = laurent_qtwist k u w <=> z = w)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_qtwist k (ring_inv k u:A)`) THEN
  SUBGOAL_THEN `ring_inv k u IN ring_carrier (k:A ring) /\
                ~(ring_inv k u = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CLAUSES; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_QTWIST_QTWIST; FIELD_MUL_LINV; LAURENT_QTWIST_1]);;

let LAURENT_QTWIST_QEXPAND = prove
 (`!(k:A ring) v n z.
        field k /\ v IN ring_carrier k /\ ~(v = ring_0 k) /\ ~(n = 0) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_qtwist k v (laurent_qexpand k n z) =
            laurent_qexpand k n (laurent_qtwist k (ring_pow k v n) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow k v n IN ring_carrier (k:A ring) /\
                ~(ring_pow k v n = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. group_zpow (unit_group k) v i IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `v:A`; `i:int`] GROUP_ZPOW) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A`;
    `laurent_qexpand k n (z:((1->num)->A)#((1->num)->A)->bool)`]
    LAURENT_COEFF_QTWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_pow k v n:A`;
    `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFF_QTWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`;
    `laurent_qtwist k (ring_pow k v n) (z:((1->num)->A)#((1->num)->A)->bool)`]
    LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [int_divides]) THEN
  ASM_SIMP_TAC[MC_INT_DIV_LMUL; GROUP_ZPOW_MUL; GROUP_ZPOW_POW;
               UNIT_GROUP_POW]);;

let LAURENT_COEFF_SUM_QTWIST = prove
 (`!(k:A ring) l z f i.
        field k /\ z IN ring_carrier k /\ ring_order k z = l /\
        f IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i
              (ring_sum (laurent_field k) {b | b < l}
                        (\b. laurent_qtwist k (ring_pow k z b) f)) =
            if (&l:int) divides i
            then ring_mul k (ring_of_num k l) (laurent_coeff k i f)
            else ring_0 k`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `l = 0` THENL
   [ASM_REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[LRF_COEFF_0; RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER;
                 COND_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `l:num`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[RING_0; DIVIDES_REFL; RING_POW_ZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT_GROUP; IN_DIFF; IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) l = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `l:num`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  ABBREV_TAC `w = group_zpow (unit_group k) (z:A) i` THEN
  SUBGOAL_THEN `(w:A) IN group_carrier(unit_group k)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_ZPOW]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_UNIT_GROUP; IN_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN `!b. ring_pow k (z:A) b IN ring_carrier k /\
                    ~(ring_pow k z b = ring_0 k)` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `z:A`; `b:num`] GROUP_POW) THEN
    ASM_SIMP_TAC[UNIT_GROUP_POW; FIELD_UNIT_GROUP; IN_DIFF; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. group_zpow (unit_group k) (ring_pow k z b) i = ring_pow k (w:A) b`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[GSYM UNIT_GROUP_POW; GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL; GROUP_ZPOW] THEN
    REWRITE_TAC[INT_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (w:A) l = ring_1 k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `l:num`) THEN
    UNDISCH_TAC `ring_pow k (z:A) l = ring_1 k` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM UNIT_GROUP; GROUP_ZPOW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `((w:A) = ring_1 k) <=> (&l:int) divides i` ASSUME_TAC THENL
   [SUBGOAL_THEN `group_element_order (unit_group k) (z:A) = l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE; UNIT_GROUP_POW; UNIT_GROUP] THEN
      ASM_MESON_TAC[RING_POW_EQ_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(k:A ring)`; `z:A`; `i:int`]
      GROUP_ZPOW_EQ_ID) THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  UNDISCH_THEN `group_zpow (unit_group k) (z:A) i = w` (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_sum k (0..l-1) (\b. ring_pow k (w:A) b) =
    if (&l:int) divides i then ring_of_num k l else ring_0 k`
  ASSUME_TAC THENL
   [UNDISCH_THEN `((w:A) = ring_1 k) <=> (&l:int) divides i`
     (SUBST1_TAC o SYM) THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ONE; RING_SUM_CONST; FINITE_NUMSEG; RING_1;
                   CARD_NUMSEG; RING_MUL_RID; RING_OF_NUM] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ring_mul k (ring_sub k w (ring_1 k))
                   (ring_sum k (0..n) (\b. ring_pow k (w:A) b)) =
          ring_sub k (ring_pow k w (SUC n)) (ring_1 k)`
    MP_TAC THENL
     [INDUCT_TAC THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; ring_pow; RING_1; RING_MUL;
                   RING_POW] THENL
       [RING_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow k (w:A) n IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_SUM; RING_POW; RING_1; RING_SUB;
                   RING_MUL] THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ring_pow] THEN
      RING_TAC THEN SIMP_TAC[RING_SUM];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `l - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(l = 0) ==> SUC(l - 1) = l`] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_1; RING_SUM; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_SUM o lhand o snd) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_QTWIST] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\b. ring_pow k (w:A) b`;
    `laurent_coeff k i (f:((1->num)->A)#((1->num)->A)->bool)`; `0..l-1`]
   RING_SUM_RMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_POW; LAURENT_COEFF_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Coset substitutions.                                                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COSETSUBST = new_definition
 `laurent_cosetsubst (k:A ring) (c:A) a b z =
    laurent_qexpand k (a * a) (laurent_qtwist k (ring_pow k c (a * b)) z)`;;

let LAURENT_COEFF_COSETSUBST = prove
 (`!(k:A ring) c a b z.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(a = 0) /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_cosetsubst k c a b z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_cosetsubst k c a b z) =
                if &(a * a) divides i
                then ring_mul k
                       (group_zpow (unit_group k) (ring_pow k c (a * b))
                                   (i div &(a * a)))
                       (laurent_coeff k (i div &(a * a)) z)
                else ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow k c (a * b) IN ring_carrier (k:A ring) /\
                ~(ring_pow k c (a * b) = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_pow k c (a * b):A`;
    `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFF_QTWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a * a:num`;
    `laurent_qtwist k (ring_pow k c (a * b))
       (z:((1->num)->A)#((1->num)->A)->bool)`] LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LAURENT_COSETSUBST]);;

(* ------------------------------------------------------------------------- *)
(* Ring endomorphisms permute the powers of a root of prime order.           *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_PRIMROOT_PERMUTES = prove
 (`!(k:A ring) l z (g:A->A).
        field k /\ prime l /\ z IN ring_carrier k /\ ring_order k z = l /\
        ring_homomorphism(k,k) g
        ==> ?e. e permutes {b | b < l} /\
                !b. b < l ==> g(ring_pow k z b) = ring_pow k z (e b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(l = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n = ring_1 k <=> l divides n`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_POW_EQ_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `l:num`) THEN
    REWRITE_TAC[RING_POW_ZERO; DIVIDES_REFL] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->A`; `z:A`]
    RING_ENDOMORPHISM_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[ring_endomorphism; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  SUBGOAL_THEN `coprime(j,l)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->A) z = g(ring_1 k)` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~p /\ (q ==> r) ==> p \/ q ==> r`) THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      DISCH_THEN(MP_TAC o SPECL [`z:A`; `ring_1 k:A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(fun th -> DISCH_THEN
       (ASSUME_TAC o MATCH_MP th)) THEN
      UNDISCH_TAC `ring_order k (z:A) = l` THEN
      ASM_SIMP_TAC[RING_ORDER_1] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `\b. if b < l then (j * b) MOD l else b` THEN CONJ_TAC THENL
   [SIMP_TAC[PERMUTES_FINITE_INJECTIVE; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MOD_LT_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(if x < l then (j * x) MOD l else x) =
                 (if y < l then (j * y) MOD l else y)` THEN
    ASM_REWRITE_TAC[GSYM CONG] THEN
    UNDISCH_TAC `coprime(j,l)` THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:A`; `b:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `j * b:num`; `(j * b) MOD l`]
      RING_POW_EQ) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CONG; MOD_MOD_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Coset indices and the conjugate family.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_COSETA = new_definition
 `modular_coseta l i = if i = 0 then l else 1`;;

let MODULAR_COSETB = new_definition
 `modular_cosetb (l:num) i = if i = 0 then 0 else i - 1`;;

let MODULAR_COSETA_0 = prove
 (`!l. modular_coseta l 0 = l`,
  REWRITE_TAC[MODULAR_COSETA]);;

let MODULAR_COSETB_0 = prove
 (`!l. modular_cosetb l 0 = 0`,
  REWRITE_TAC[MODULAR_COSETB]);;

let MODULAR_COSETA_SUC = prove
 (`!l b. modular_coseta l (SUC b) = 1`,
  REWRITE_TAC[MODULAR_COSETA; NOT_SUC]);;

let MODULAR_COSETB_SUC = prove
 (`!l b. modular_cosetb l (SUC b) = b`,
  REWRITE_TAC[MODULAR_COSETB; NOT_SUC; SUC_SUB1]);;

let MODULAR_PHICONJ = new_definition
 `modular_phiconj (k:A ring) l (c:A) i =
        laurent_cosetsubst k c (modular_coseta l i) (modular_cosetb l i)
                           (modular_jq k)`;;

let MODULAR_PHICONJ_0 = prove
 (`!(k:A ring) l (c:A).
        field k
        ==> modular_phiconj k l c 0 =
            laurent_qexpand k (l * l) (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_PHICONJ; LAURENT_COSETSUBST; MODULAR_COSETA_0;
              MODULAR_COSETB_0; MULT_CLAUSES; ring_pow] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC LAURENT_QTWIST_1 THEN
  ASM_SIMP_TAC[MODULAR_JQ]);;

let MODULAR_PHICONJ_SUC = prove
 (`!(k:A ring) l c b.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> modular_phiconj k l c (SUC b) =
            laurent_qtwist k (ring_pow k c b) (modular_jq k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_PHICONJ; LAURENT_COSETSUBST; MODULAR_COSETA_SUC;
              MODULAR_COSETB_SUC; MULT_CLAUSES] THEN
  MATCH_MP_TAC LAURENT_QEXPAND_1 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_pow k (c:A) b`; `modular_jq(k:A ring)`]
               LAURENT_COEFF_QTWIST) THEN
  ASM_SIMP_TAC[MODULAR_JQ; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The product polynomial.                                                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_PHIPROD = new_definition
 `laurent_phiprod (k:A ring) l f =
        ring_product (poly_ring (laurent_field k) (:1)) (0..l)
          (\i. poly_sub (laurent_field k) (poly_var (laurent_field k) one)
                        (poly_const (laurent_field k) (f i)))`;;

let MONIC_LAURENT_PHIPROD = prove
 (`!(k:A ring) l f.
        field k /\ (!i. i <= l ==> f i IN ring_carrier(laurent_field k))
        ==> monic (laurent_field k) (laurent_phiprod k l f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAURENT_PHIPROD] THEN
  MATCH_MP_TAC MONIC_POLY_PRODUCT THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST]);;

let POLY_DEG_LAURENT_PHIPROD = prove
 (`!(k:A ring) l f.
        field k /\ (!i. i <= l ==> f i IN ring_carrier(laurent_field k))
        ==> poly_deg (laurent_field k) (laurent_phiprod k l f) = l + 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAURENT_PHIPROD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_PRODUCT_MONIC o
    lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `nsum(0..l) (\i:num. 1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN
    ASM_SIMP_TAC[POLY_DEG_X_MINUS_A; LAURENT_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    REWRITE_TAC[NSUM_CONST_NUMSEG] THEN ARITH_TAC]);;

let POLY_EVAL_LAURENT_PHIPROD_CONJ = prove
 (`!(k:A ring) l f i.
        field k /\ (!i. i <= l ==> f i IN ring_carrier(laurent_field k)) /\
        i <= l
        ==> poly_eval (laurent_field k) (laurent_phiprod k l f) (f i) =
            ring_0 (laurent_field k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LAURENT_PHIPROD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
    lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; POLY_RING_CLAUSES; IN_ELIM_THM;
               SUBSET_UNIV; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_NUMSEG; LAURENT_FIELD;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  EXISTS_TAC `i:num` THEN
  ASM_SIMP_TAC[IN_NUMSEG; LE_0; POLY_EVAL_SUB; POLY_EVAL_VAR; POLY_EVAL_CONST;
               RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; RING_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Pole orders, integral coefficients and descent.                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_POLEORDER_LE = new_definition
 `laurent_poleorder_le (k:A ring) f n <=>
        !m:int. m < --(&n) ==> laurent_coeff k m f = ring_0 k`;;

let LAURENT_INTCOEFFS = new_definition
 `laurent_intcoeffs f <=>
        !m:int. ?z:int.
          laurent_coeff rational_field m f = ring_of_int rational_field z`;;
