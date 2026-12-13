(* ========================================================================= *)
(* Langlands-Tunnell: (C1) ANN_COMP_ANNIHILATED, the companion of a pure     *)
(* test function is annihilated by a, with its flat (the statement that      *)
(* FLT/cbd_ann_companion.ml left open).                                      *)
(*                                                                           *)
(* The proof works with operators on the functions on GL2 of the adeles.     *)
(* The left translations psi |-> psi(d .) by diagonal elements d (cut off    *)
(* outside the group: cbd_ann_shift) form a commutative monoid, and their    *)
(* complex span is a commutative ring (ips_operator_ring of                  *)
(* FLT/cbd_ann_algebra.ml: cbd_ann_shift_ring). With H                       *)
(* the horocycle kernel of f, the kernel of every term of the companion is   *)
(* t(H x)(y) for an operator t of the ring (cbd_ann_term_kernel, built up    *)
(* place by place from ANN_POWER_SUM_KERNEL at the primes of a and           *)
(* ANN_WAVE_KERNEL at the infinite places): the part i contributes the       *)
(* power sum x_w^i + y_w^i of two scaled translations at each prime w of a   *)
(* and each infinite place w. The translations are by powers of the CHOSEN   *)
(* IRREDUCIBLE at a prime and by POSITIVE REALS at an infinite place:        *)
(*   x_p = shift by diag(pi_p^-h_p,1),  y_p = N(p)^h_p shift by              *)
(*   diag(1,pi_p^-h_p),  x_v = |a|_v shift by diag(|a|_v^-1,1),              *)
(*   y_v = |a|_v^-1 shift by diag(1,|a|_v^-1)                                *)
(* (not by diag(a,1)^-1 and diag(1,a)^-1). Newton's identities over the      *)
(* compositions                                                              *)
(* (RING_ORBIT_NORM_COMPOSITIONS) make the sum of the terms the product,     *)
(* over the subsets t of the places, of 1 - gam prod_t y prod_(not t) x; the *)
(* factor of the empty subset is 1 - shift by d0, d0 = cbd_ann_shift_elt k a *)
(* the product of the first translations. So the kernel of the companion is  *)
(* cof(H x)(y) - cof(H x)(d0 y) (CBDANN5B_COMPANION_FACTOR), and with        *)
(* B x = (shift d0 o cof)(H x) the clauses of cbd_annihilated_by hold: B x   *)
(* is left invariant under the unipotent group, continuous and of compact    *)
(* support modulo it (span induction from ANN_HOROCYCLE_DIAGONAL), and       *)
(* B x (diag(a,1) y) = cof(H x)(y) because H x is invariant under            *)
(* d0 diag(a,1): a diagonal element that lies in the level at every prime    *)
(* (a unit at the primes of a, which are outside s; congruent to 1 modulo    *)
(* the ideal of the level elsewhere) and is unitary at the infinite places.  *)
(* This invariance is the statement ANN_HOROCYCLE_PRINCIPAL of               *)
(* FLT/cbd_ann_horocycle_principal.ml.                                       *)
(* For the flat the kernel is the transposed conjugate one with the weights  *)
(* of the determinants (ANN_HOROCYCLE_FLAT), and B' x y = -(W(x,y)           *)
(* cnj(cof(H y) x)) works, by ANN_HOROCYCLE_DIAGONAL_LEFT at diag(a,1) and   *)
(* the product formula.                                                      *)
(*                                                                           *)
(* 1. Diagonal matrices of GL2 of a ring; ring products                      *)
(*    over lists, sum types and the subsets of a set; the real numbers of    *)
(*    the wave operators; RING_ORBIT_NORM_COMPOSITIONS and its factor form;  *)
(*    rearrangements with commuting elements of a group.                     *)
(* 2. ANN_FINITE_TRANSLATION, ANN_ARCH_TRANSLATION: the translation          *)
(*    elements are diagonal elements of GL2 of the adeles, multiplicative    *)
(*    in the exponents (cbd_ann_fin_elt k p m n at a prime; the inclusion    *)
(*    of the diagonal matrices of GL2(C) at a complex place).                *)
(* 3. The ring of the shifts. 4. The kernels of the terms (cbd_ann_term_     *)
(*    kernel and its rules). 5. The terms of the companion and their sum     *)
(*    (cbd_ann_part_op). 6. The companion in the ring. 7. Functions modulo   *)
(*    the unipotent group (cbd_ann_mod_unipotent) and the span.              *)
(* 8. ANN_COMP_ANNIHILATED (interface, C1 of FLT/cbd_ann_companion.ml).      *)
(*                                                                           *)
(* The file uses ANN_HOROCYCLE_INVARIANT,                                    *)
(* _CONTINUOUS, _DIAGONAL, _VSUM, _FLAT, _DIAGONAL_LEFT (cbd_ann_kernel.ml); *)
(* ANN_POWER_SUM_SPHERICAL (cbd_ann_finite.ml), ANN_POWER_SUM_KERNEL         *)
(* (cbd_ann_finite_kernel.ml), ANN_HOROCYCLE_PRINCIPAL                       *)
(* (cbd_ann_horocycle_principal.ml); ANN_WAVE_KERNEL (cbd_ann_complex.ml);   *)
(* STF_PURE_REPLACE, STF_TEST_FN_CONTINUOUS_COMPACT (cbd_stf_testfn.ml),     *)
(* STF_FLAT_TEST_FN (cbd_stf_convolution.ml).                                *)
(*                                                                           *)
(* Loading: as FLT/cbd_ann_companion.ml, which is needed (it brings          *)
(* the closure of FLT/cbd_defs.ml, about 90 minutes). The file sets          *)
(* type_invention_error off before every needs line and on for its own       *)
(* text and puts the entry value back at the end; it pins the numeral        *)
(* priorities after the needs lines and restores the interface at the end;   *)
(* the type abbreviations ann5b_gl, ann5b_fn, ann5b_ff are removed at the    *)
(* end.                                                                      *)
(* ========================================================================= *)

let cbd_ann_companion_kernel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "Library/symmetric_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_algebra.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_wave.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_companion.ml";;
(* The horocycle kernel: ANN_HOROCYCLE_INVARIANT, _CONTINUOUS, _DIAGONAL,    *)
(* _VSUM, _FLAT, _DIAGONAL_LEFT.                                             *)
type_invention_error := false;;
needs "FLT/cbd_ann_kernel.ml";;
(* ANN_POWER_SUM_SPHERICAL (cbd_ann_finite.ml), ANN_POWER_SUM_KERNEL         *)
(* (cbd_ann_finite_kernel.ml), ANN_HOROCYCLE_PRINCIPAL                       *)
(* (cbd_ann_horocycle_principal.ml).                                         *)
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_finite_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_horocycle_principal.ml";;
(* ANN_WAVE_KERNEL.                                                          *)
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* STF_PURE_REPLACE, STF_TEST_FN_CONTINUOUS_COMPACT (cbd_stf_testfn.ml),     *)
(* STF_FLAT_TEST_FN (cbd_stf_convolution.ml).                                *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
needs "Library/symmetric_sums_lemmas.ml";;
type_invention_error := true;;

let cbd_ann_companion_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations, for this file only (removed at the end), of the type of    *)
(* the matrices of GL2 of the adeles of a field on the type A and of the     *)
(* type of the complex functions on them, and of the type of the finite      *)
(* factors of unit factorizations.                                           *)

new_type_abbrev("ann5b_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("ann5b_fn",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`);;
new_type_abbrev("ann5b_ff",
 `:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`);;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 1a. Diagonal matrices in GL2 of a commutative ring.                       *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_DIAGONAL_EXPAND = prove
 (`!(r:A ring) (mg:A^2^2).
        mg$1$2 = ring_0 r /\ mg$2$1 = ring_0 r
        ==> mg = ring_mat2 (mg$1$1) (ring_0 r) (ring_0 r) (mg$2$2)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
  ASM_REWRITE_TAC[]);;

let IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL = prove
 (`!(r:A ring) a d.
        ring_mat2 a (ring_0 r) (ring_0 r) d IN
        group_carrier(general_linear_group r) <=>
        ring_unit r a /\ ring_unit r d`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0]);;

let RING_MAT2_DIAGONAL_MUL = prove
 (`!(r:A ring) a d a' d'.
        a IN ring_carrier r /\ d IN ring_carrier r /\
        a' IN ring_carrier r /\ d' IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a (ring_0 r) (ring_0 r) d)
                              (ring_mat2 a' (ring_0 r) (ring_0 r) d') =
            ring_mat2 (ring_mul r a a') (ring_0 r) (ring_0 r)
                      (ring_mul r d d')`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_0; RING_MUL]);;

let GROUP_INV_MAT2_DIAGONAL = prove
 (`!(r:A ring) a d.
        ring_unit r a /\ ring_unit r d
        ==> group_inv (general_linear_group r)
                      (ring_mat2 a (ring_0 r) (ring_0 r) d) =
            ring_mat2 (ring_inv r a) (ring_0 r) (ring_0 r) (ring_inv r d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (r:A ring):(A^2^2)group`;
    `ring_mat2 (a:A) (ring_0 r) (ring_0 r) d`;
    `ring_mat2 (ring_inv r (a:A)) (ring_0 r) (ring_0 r) (ring_inv r d)`]
   GROUP_LINV_EQ) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL; RING_UNIT_INV] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
  ASM_SIMP_TAC[RING_MAT2_DIAGONAL_MUL; RING_UNIT_IN_CARRIER;
               RING_INV; RING_MUL_RINV]);;

let GENERAL_LINEAR_GROUP_2_DIAGONAL_SUBGROUP = prove
 (`!r:A ring.
        {mg:A^2^2 | mg IN group_carrier(general_linear_group r) /\
                   mg$1$2 = ring_0 r /\ mg$2$1 = ring_0 r}
        subgroup_of general_linear_group r`,
  let lemma = prove
   (`!(r:A ring) (mg:A^2^2).
          mg$1$2 = ring_0 r /\ mg$2$1 = ring_0 r
          ==> ?a d. mg = ring_mat2 a (ring_0 r) (ring_0 r) d`,
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(mg:A^2^2)$1$1`; `(mg:A^2^2)$2$2`] THEN
    MATCH_MP_TAC RING_MAT2_DIAGONAL_EXPAND THEN ASM_REWRITE_TAC[]) in
  GEN_TAC THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `mg:A^2^2` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    MP_TAC(ISPECL [`r:A ring`; `mg:A^2^2`] lemma) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `d:A` SUBST_ALL_TAC)) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL]) THEN
    ASM_SIMP_TAC[GROUP_INV_MAT2_DIAGONAL; RING_MAT2_COMPONENT];
    MAP_EVERY X_GEN_TAC [`mg:A^2^2`; `mh:A^2^2`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(ISPECL [`r:A ring`; `mg:A^2^2`] lemma) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `d:A` SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `mh:A^2^2`] lemma) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `d':A` SUBST_ALL_TAC)) THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL])) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MAT2_DIAGONAL_MUL; RING_UNIT_IN_CARRIER;
                 RING_MAT2_COMPONENT]]);;

let GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE = prove
 (`!(r:A ring) (mg:A^2^2) mh.
        mg IN group_carrier(general_linear_group r) /\
        mh IN group_carrier(general_linear_group r) /\
        mg$1$2 = ring_0 r /\ mg$2$1 = ring_0 r /\
        mh$1$2 = ring_0 r /\ mh$2$1 = ring_0 r
        ==> ring_matrix_mul r mg mh = ring_matrix_mul r mh mg`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(?a d:A. mg = ring_mat2 a (ring_0 r) (ring_0 r) d) /\
    (?a' d':A. mh = ring_mat2 a' (ring_0 r) (ring_0 r) d')`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`(mg:A^2^2)$1$1`; `(mg:A^2^2)$2$2`];
      MAP_EVERY EXISTS_TAC [`(mh:A^2^2)$1$1`; `(mh:A^2^2)$2$2`]] THEN
    MATCH_MP_TAC RING_MAT2_DIAGONAL_EXPAND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `d:A` SUBST_ALL_TAC))
   (X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `d':A` SUBST_ALL_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL])) THEN
  ASM_SIMP_TAC[RING_MAT2_DIAGONAL_MUL; RING_UNIT_IN_CARRIER;
               RING_MAT2_EQ] THEN
  ASM_MESON_TAC[RING_MUL_SYM; RING_UNIT_IN_CARRIER]);;

let GENERAL_LINEAR_GROUP_2_DIAGONAL_MUL = prove
 (`!(r:A ring) (mg:A^2^2) mh.
        mg IN group_carrier(general_linear_group r) /\
        mh IN group_carrier(general_linear_group r) /\
        mg$1$2 = ring_0 r /\ mg$2$1 = ring_0 r /\
        mh$1$2 = ring_0 r /\ mh$2$1 = ring_0 r
        ==> ring_matrix_mul r mg mh IN
            group_carrier(general_linear_group r) /\
            (ring_matrix_mul r mg mh)$1$2 = ring_0 r /\
            (ring_matrix_mul r mg mh)$2$1 = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (r:A ring):(A^2^2)group`;
    `{mg:A^2^2 | mg IN group_carrier(general_linear_group r) /\
                 mg$1$2 = ring_0 r /\ mg$2$1 = ring_0 r}`;
    `mg:A^2^2`; `mh:A^2^2`] IN_SUBGROUP_MUL) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP_2_DIAGONAL_SUBGROUP; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]);;

let RING_MATRIX_DET_MAT2_DIAGONAL = prove
 (`!(r:A ring) a d.
        a IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_det r (ring_mat2 a (ring_0 r) (ring_0 r) d) =
            ring_mul r a d`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL_LZERO; RING_SUB_RZERO;
           RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* 1b. A ring product over the set of a list without repetitions as a fold,  *)
(* and the real numbers of the wave operators of the companion.              *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_SET_OF_LIST = prove
 (`!(r:A ring) (f:K->A) l.
        (!x. MEM x l ==> f x IN ring_carrier r) /\
        CARD(set_of_list l) = LENGTH l
        ==> ring_product r (set_of_list l) f =
            ITLIST (\x z. ring_mul r (f x) z) l (ring_1 r)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[set_of_list; ITLIST; RING_PRODUCT_CLAUSES; MEM; LENGTH] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `t:K list` CARD_SET_OF_LIST_LE) THEN
  MP_TAC(ISPEC `t:K list` FINITE_SET_OF_LIST) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `~((h:K) IN set_of_list t) /\ CARD(set_of_list(t:K list)) = LENGTH t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `CARD((h:K) INSERT set_of_list t) = SUC(LENGTH t)` THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:K->A) h IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES]);;

let RING_PRODUCT_LIST_OF_SET = prove
 (`!(r:A ring) (f:K->A) s.
        FINITE s /\ (!x. x IN s ==> f x IN ring_carrier r)
        ==> ring_product r s f =
            ITLIST (\x z. ring_mul r (f x) z) (list_of_set s) (ring_1 r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:K->A`; `list_of_set(s:K->bool)`]
    RING_PRODUCT_SET_OF_LIST) THEN
  ASM_SIMP_TAC[SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET; MEM_LIST_OF_SET]);;

let REAL_EXP_LOG_SQRT_POW = prove
 (`!t (i:num).
        &0 < t
        ==> exp(&i * log t) = t pow i /\
            exp(--(&i * log t)) = inv t pow i /\
            inv(sqrt t) pow i * exp((&i * log t) / &2) = &1 /\
            inv(sqrt t) pow i * exp(--(&i * log t) / &2) = inv t pow i /\
            &0 < inv(sqrt t) pow i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `exp(log t / &2) = sqrt t` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_UNIQUE THEN
    REWRITE_TAC[REAL_EXP_POS_LE; GSYM REAL_EXP_N] THEN
    REWRITE_TAC[REAL_ARITH `&2 * x / &2 = x`] THEN ASM_SIMP_TAC[EXP_LOG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt t * sqrt t = t` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_2] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_N] THEN ASM_SIMP_TAC[EXP_LOG];
    REWRITE_TAC[REAL_EXP_NEG; REAL_EXP_N; REAL_INV_POW] THEN
    ASM_SIMP_TAC[EXP_LOG];
    REWRITE_TAC[REAL_ARITH `(&i * x) / &2 = &i * x / &2`; REAL_EXP_N] THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_POW_ONE];
    REWRITE_TAC[REAL_ARITH `--(&i * x) / &2 = --(&i * x / &2)`;
                REAL_EXP_NEG; REAL_EXP_N] THEN
    ASM_REWRITE_TAC[REAL_INV_POW; GSYM REAL_POW_MUL; GSYM REAL_INV_MUL];
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* 1c. Products of integer powers of two elements of a commutative subgroup; *)
(* the splice of zero at a prime into the zero finite adele.                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_ZPOW_PAIR_COMMUTING_SUBGROUP = prove
 (`!(G:A group) h x y.
        h subgroup_of G /\ x IN h /\ y IN h /\
        (!a b. a IN h /\ b IN h ==> group_mul G a b = group_mul G b a)
        ==> (!m n. group_mul G (group_zpow G x m) (group_zpow G y n) IN h) /\
            group_mul G (group_zpow G x (&0)) (group_zpow G y (&0)) =
            group_id G /\
            (!m n m' n'.
                group_mul G
                  (group_mul G (group_zpow G x m) (group_zpow G y n))
                  (group_mul G (group_zpow G x m') (group_zpow G y n')) =
                group_mul G (group_zpow G x (m + m'))
                            (group_zpow G y (n + n')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:A. z IN h ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. group_zpow G (x:A) m IN h) /\ (!n. group_zpow G (y:A) n IN h)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ZPOW]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_MUL];
    REWRITE_TAC[GROUP_ZPOW_0] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
    SUBGOAL_THEN
     `group_mul G (group_zpow G (y:A) n) (group_zpow G x m') =
      group_mul G (group_zpow G x m') (group_zpow G y n)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]]);;

let FINITE_ADELE_SPLICE_ZERO = prove
 (`!(r:A ring) (p:A->bool).
        finite_adele_splice r p (ring_0(finite_adele_ring r))
          (ring_0(fraction_ring(adic_completion_ring r p))) =
        ring_0(finite_adele_ring r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_adele_splice; FINITE_ADELE_RING; RESTRICTION_EXTENSION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* 1d. The orbit norm as a sum over compositions: the product over the       *)
(* subsets t of s of 1 - c prod_t y prod_(s - t) x is the sum, over the      *)
(* compositions l of the numbers up to 2^|s|, of the terms built by Newton's *)
(* recursion from q i = -(c^i prod_s (x^i + y^i)).                           *)
(* ------------------------------------------------------------------------- *)

let RING_POW_NEG_1_SQUARE_MUL = prove
 (`!(r:A ring) n z.
        z IN ring_carrier r
        ==> ring_mul r (ring_pow r (ring_neg r (ring_1 r)) n)
              (ring_mul r (ring_pow r (ring_neg r (ring_1 r)) n) z) = z`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_MUL_LNEG; RING_NEG_NEG;
               RING_NEG]);;

let RING_ORBIT_NORM_COMPOSITIONS = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) (y:K->A) c.
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r /\ y i IN ring_carrier r) /\
        (!n. 1 <= n /\ n <= 2 EXP (CARD s)
             ==> ring_unit r (ring_of_num r n))
        ==> ring_sum r
              {l:num list | ALL (\i. 1 <= i) l /\
                            ITLIST (\i n. i + n) l 0 <= 2 EXP (CARD s)}
              (\l. FST(ITLIST
                        (\i cs.
                           (ring_mul r
                              (ring_mul r
                                 (ring_inv r (ring_of_num r (i + SND cs)))
                                 (ring_neg r
                                   (ring_mul r (ring_pow r c i)
                                     (ring_product r s
                                       (\v. ring_add r
                                              (ring_pow r (x v) i)
                                              (ring_pow r (y v) i))))))
                              (FST cs),
                            i + SND cs))
                        l (ring_1 r,0))) =
            ring_product r {t | t SUBSET s}
              (\t. ring_sub r (ring_1 r)
                     (ring_mul r c
                       (ring_mul r (ring_product r t y)
                                   (ring_product r (s DIFF t) x))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nb = 2 EXP (CARD(s:K->bool))` THEN
  ABBREV_TAC
   `tm = \l:num list.
           FST(ITLIST
                (\i cs.
                   (ring_mul r
                      (ring_mul r
                         (ring_inv r (ring_of_num r (i + SND cs)))
                         (ring_neg r
                           (ring_mul r (ring_pow r c i)
                             (ring_product r (s:K->bool)
                               (\v. ring_add r
                                      (ring_pow r (x v) i)
                                      (ring_pow r (y v) i))))))
                      (FST cs),
                    i + SND cs))
                l (ring_1 r:A,0))` THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`;
    `\i:num. ring_neg r
               (ring_mul r (ring_pow r c i)
                 (ring_product r (s:K->bool)
                   (\v. ring_add r (ring_pow r (x v) i)
                                   (ring_pow r (y v) i)))):A`;
    `nb:num`] RING_NEWTON_RECURSION_COMPOSITIONS)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_POW; RING_PRODUCT];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n0") (LABEL_TAC "n1"))] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:A ring`; `s:K->bool`; `x:K->A`; `y:K->A`; `c:A`;
    `\m:num. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) m)
               (ring_sum r
                  {l:num list | ALL (\i. 1 <= i) l /\
                                ITLIST (\i n. i + n) l 0 = m}
                  (tm:num list->A))`]
   RING_ORBIT_NORM_NEWTON)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ring_pow] THEN SIMP_TAC[RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[RING_MUL; RING_POW; RING_NEG; RING_1; RING_SUM];
      MATCH_MP_TAC RING_UNIT_IMP_REGULAR THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul r (ring_pow r (ring_neg r (ring_1 r)) n)
        (ring_mul r (ring_of_num r n)
           (ring_sum r
              {l:num list | ALL (\i. 1 <= i) l /\
                            ITLIST (\i n. i + n) l 0 = n}
              (tm:num list->A))):A` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) a (ring_mul r b d) =
        ring_mul r b (ring_mul r a d)`) THEN
      SIMP_TAC[RING_OF_NUM; RING_POW; RING_NEG; RING_1; RING_SUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_POW; RING_NEG; RING_1; RING_MUL;
                   RING_SUM; RING_PRODUCT] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC RING_NEG THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW; RING_PRODUCT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow r (ring_neg r (ring_1 r)) n:A =
      ring_mul r (ring_neg r (ring_1 r))
        (ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (j - 1))
                    (ring_pow r (ring_neg r (ring_1 r)) (n - j)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `n = 1 + ((j - 1) + (n - j))`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[RING_POW_ADD; RING_NEG; RING_1; RING_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring)
        (ring_mul r (ring_neg r (ring_1 r)) (ring_mul r a b))
        (ring_mul r (ring_neg r u) w) =
      ring_mul r a (ring_mul r (ring_mul r b w) u)`) THEN
    ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; RING_MUL; RING_PRODUCT;
                 RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..nb)
      (\m. ring_sum r
             {l:num list | ALL (\i. 1 <= i) l /\
                           ITLIST (\i n. i + n) l 0 = m}
             (tm:num list->A)):A` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_POW_NEG_1_SQUARE_MUL THEN REWRITE_TAC[RING_SUM]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `\l:num list. ITLIST (\i n. i + n) l 0`;
    `tm:num list->A`;
    `{l:num list | ALL (\i. 1 <= i) l /\
                   ITLIST (\i n. i + n) l 0 <= nb}`]
   RING_SUM_IMAGE_GEN) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `nb:num` COMPOSITIONS_UPTO_HAS_SIZE) THEN
    SIMP_TAC[HAS_SIZE];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..nb)
      (\m. ring_sum r
             {z:num list |
              z IN {l:num list | ALL (\i. 1 <= i) l /\
                                 ITLIST (\i n. i + n) l 0 <= nb} /\
              (\l:num list. ITLIST (\i n. i + n) l 0) z = m}
             (tm:num list->A)):A` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `l:num list` THEN
    ASM_CASES_TAC `ITLIST (\i n. i + n) (l:num list) 0 = m` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_NUMSEG; LE_0] THEN
      SIMP_TAC[];
      X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* 1e. The factor of the empty subset; functions on a sum type and a ring    *)
(* product over a disjoint sum of two index sets; a fold of left             *)
(* multiplications applied to u.                                             *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_SUBSETS_EMPTY = prove
 (`!(r:A ring) (s:K->bool) (f:(K->bool)->A).
        FINITE s /\ f {} IN ring_carrier r
        ==> ring_product r {t | t SUBSET s} f =
            ring_mul r (f {})
              (ring_product r ({t | t SUBSET s} DELETE {}) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{t:K->bool | t SUBSET s} = {} INSERT ({t | t SUBSET s} DELETE {})`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
  THENL
   [MATCH_MP_TAC(SET_RULE `(a:A) IN u ==> u = a INSERT (u DELETE a)`) THEN
    REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; FINITE_POWERSET;
               IN_DELETE]);;

let SUM_FUNCTION_EXISTS = prove
 (`!(f:K->B) (g2:L->B).
        ?h. (!x. h (INL x) = f x) /\ (!y. h (INR y) = g2 y)`,
  REPEAT GEN_TAC THEN
  ACCEPT_TAC(prove_recursive_functions_exist sum_RECURSION
   `(!x. (h:K+L->B) (INL x) = f x) /\ (!y. h (INR y) = g2 y)`));;

let RING_PRODUCT_SUM_TYPE = prove
 (`!(r:A ring) (f:K->A) (g2:L->A) s t h.
        FINITE s /\ FINITE t /\
        (!x. h (INL x) = f x) /\ (!y. h (INR y) = g2 y)
        ==> ring_product r (IMAGE INL s UNION IMAGE INR t) h =
            ring_mul r (ring_product r s f) (ring_product r t g2)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    MESON_TAC[sum_DISTINCT];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  (ANTS_TAC THENL [SIMP_TAC[sum_INJECTIVE]; DISCH_THEN SUBST1_TAC]) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_REWRITE_TAC[o_THM]);;

let RING_MUL_ITLIST_SPLIT = prove
 (`!(r:A ring) (f:K->A) l u.
        (!x. MEM x l ==> f x IN ring_carrier r) /\ u IN ring_carrier r
        ==> ITLIST (\x z. ring_mul r (f x) z) l (ring_1 r) IN
            ring_carrier r /\
            ITLIST (\x z. ring_mul r (f x) z) l u =
            ring_mul r (ITLIST (\x z. ring_mul r (f x) z) l (ring_1 r)) u`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MEM] THEN SIMP_TAC[RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN REWRITE_TAC[ITLIST; MEM] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `u:A`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(f:K->A) h IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC]);;

let RING_MUL_ITLIST_LIST_OF_SET = prove
 (`!(r:A ring) (f:K->A) s u.
        FINITE s /\ (!x. x IN s ==> f x IN ring_carrier r) /\
        u IN ring_carrier r
        ==> ITLIST (\x z. ring_mul r (f x) z) (list_of_set s) u =
            ring_mul r (ring_product r s f) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:K->A`; `list_of_set(s:K->bool)`; `u:A`]
    RING_MUL_ITLIST_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MEM_LIST_OF_SET]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_PRODUCT_LIST_OF_SET THEN ASM_REWRITE_TAC[]);;

(* The factor of the empty subset in the orbit norm: 1 - c prod x divides    *)
(* the sum over the compositions.                                            *)

let RING_ORBIT_NORM_COMPOSITIONS_FACTOR = prove
 (`!(r:A ring) (s:K->bool) (x:K->A) (y:K->A) c.
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r /\ y i IN ring_carrier r) /\
        (!n. 1 <= n /\ n <= 2 EXP (CARD s)
             ==> ring_unit r (ring_of_num r n))
        ==> ?q. q IN ring_carrier r /\
                ring_sum r
                  {l:num list | ALL (\i. 1 <= i) l /\
                                ITLIST (\i n. i + n) l 0 <= 2 EXP (CARD s)}
                  (\l. FST(ITLIST
                            (\i cs.
                               (ring_mul r
                                  (ring_mul r
                                     (ring_inv r (ring_of_num r (i + SND cs)))
                                     (ring_neg r
                                       (ring_mul r (ring_pow r c i)
                                         (ring_product r s
                                           (\v. ring_add r
                                                  (ring_pow r (x v) i)
                                                  (ring_pow r (y v) i))))))
                                  (FST cs),
                                i + SND cs))
                            l (ring_1 r,0))) =
                ring_mul r
                  (ring_sub r (ring_1 r) (ring_mul r c (ring_product r s x)))
                  q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_ORBIT_NORM_COMPOSITIONS) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  W(fun (asl,w) ->
     let fz = rand(lhand(rand(snd(dest_exists w)))) in
     MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; fz]
       RING_PRODUCT_SUBSETS_EMPTY)) THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; DIFF_EMPTY] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_PRODUCT; RING_SUB; RING_1; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(fun (asl,w) ->
     EXISTS_TAC(rand(lhand(rand(snd(dest_exists w)))))) THEN
  REWRITE_TAC[RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* 1f. A rearrangement with commuting elements.                              *)
(* ------------------------------------------------------------------------- *)

let GROUP_MUL_SWAP_LEFT = prove
 (`!G x y z:A.
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\
        group_mul G x y = group_mul G y x
        ==> group_mul G x (group_mul G y z) =
            group_mul G y (group_mul G x z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

(* ========================================================================= *)
(* 2. The translation elements of the kernel statements.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* 2a. E2: the element of GL2 of the adeles that is diag(pu,1)^m             *)
(* diag(1,pu)^n at the prime p (pu the chosen irreducible element of the     *)
(* completed ring) and 1 at the other places: the translations of            *)
(* ANN_POWER_SUM_KERNEL are cbd_ann_fin_elt k p (-- &n) (&0) and             *)
(* cbd_ann_fin_elt k p (&0) (-- &n). These elements are diagonal and         *)
(* multiplicative in (m,n).                                                  *)
(* ------------------------------------------------------------------------- *)

let cbd_ann_fin_elt = new_definition
 `cbd_ann_fin_elt (k:A ring) (p:A->bool) (m:int) (n:int) =
    (finite_gl_embedding k
      (local_gl_embedding (ring_of_integers k) p
        (group_mul
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
          (group_zpow
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            (ring_mat2
              (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                 {b | ring_regular
                        (adic_completion_ring (ring_of_integers k) p) b}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) p) wq))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (ring_1
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) p))))
            m)
          (group_zpow
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            (ring_mat2
              (ring_1
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                 {b | ring_regular
                        (adic_completion_ring (ring_of_integers k) p) b}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) p) wq)))
            n)))
     :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;;

let CBDANN5B_UNIFORMIZER_UNIT = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) v))
              (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                 {b | ring_regular
                        (adic_completion_ring (ring_of_integers k) v) b}
                 (@wq. ring_irreducible
                         (adic_completion_ring (ring_of_integers k) v) wq))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring)) v)
      (@wq. ring_irreducible
              (adic_completion_ring (ring_of_integers k) v) wq)`
  MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [field_of_fractions]) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_EQ_0]);;

let ANN_FINITE_TRANSLATION = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> (!m n. cbd_ann_fin_elt k v m n IN
                   group_carrier(general_linear_group(adele_ring k)) /\
                   (cbd_ann_fin_elt k v m n)$1$2 = ring_0(adele_ring k) /\
                   (cbd_ann_fin_elt k v m n)$2$1 = ring_0(adele_ring k)) /\
            cbd_ann_fin_elt k v (&0) (&0) =
            group_id(general_linear_group(adele_ring k)) /\
            (!m n m' n'.
               ring_matrix_mul (adele_ring k)
                 (cbd_ann_fin_elt k v m n) (cbd_ann_fin_elt k v m' n') =
               cbd_ann_fin_elt k v (m + m') (n + n'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDANN5B_UNIFORMIZER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    FINITE_ADELE_SPLICE_ZERO) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  MP_TAC(ISPEC `k:A ring`
    (INST_TYPE [`:2`,`:N`] GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[cbd_ann_fin_elt] THEN
  ABBREV_TAC
   `pu = ring_fractionate
           (adic_completion_ring (ring_of_integers (k:A ring)) v)
           {b | ring_regular
                  (adic_completion_ring (ring_of_integers k) v) b}
           (@wq. ring_irreducible
                   (adic_completion_ring (ring_of_integers k) v) wq)` THEN
  ABBREV_TAC
   `kv = fraction_ring
           (adic_completion_ring (ring_of_integers (k:A ring)) v)` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `kv:((num->A->bool)#(num->A->bool)->bool)ring`
    GENERAL_LINEAR_GROUP_2_DIAGONAL_SUBGROUP) THEN
  ABBREV_TAC
   `hd = {mg:((num->A->bool)#(num->A->bool)->bool)^2^2 |
          mg IN group_carrier(general_linear_group kv) /\
          mg$1$2 = ring_0 kv /\ mg$2$1 = ring_0 kv}` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group kv
     :(((num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `hd:((num->A->bool)#(num->A->bool)->bool)^2^2->bool`;
    `ring_mat2 pu (ring_0 kv) (ring_0 kv) (ring_1 kv)
     :((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `ring_mat2 (ring_1 kv) (ring_0 kv) (ring_0 kv) pu
     :((num->A->bool)#(num->A->bool)->bool)^2^2`]
   GROUP_ZPOW_PAIR_COMMUTING_SUBGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "hd" THEN
    REWRITE_TAC[IN_ELIM_THM; RING_MAT2_COMPONENT;
                IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL] THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "zero") (LABEL_TAC "mult"))) THEN
  SUBGOAL_THEN
   `!mg:((num->A->bool)#(num->A->bool)->bool)^2^2.
       mg IN hd
       ==> mg IN group_carrier(general_linear_group kv) /\
           mg$1$2 = ring_0 kv /\ mg$2$1 = ring_0 kv`
  (LABEL_TAC "hdd") THENL
   [EXPAND_TAC "hd" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n. group_mul (general_linear_group kv)
            (group_zpow (general_linear_group kv)
               (ring_mat2 pu (ring_0 kv) (ring_0 kv) (ring_1 kv)) m)
            (group_zpow (general_linear_group kv)
               (ring_mat2 (ring_1 kv) (ring_0 kv) (ring_0 kv) pu) n) IN
          group_carrier
           (general_linear_group kv
            :(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`
  (LABEL_TAC "gm") THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN
    REMOVE_THEN "mem" (MP_TAC o SPECL [`m:int`; `n:int`]) THEN
    DISCH_THEN(fun th ->
      REMOVE_THEN "hdd" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      SIMP_TAC[finite_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_REWRITE_TAC[ADELICGL2_LGE_MAT2_ENTRIES; adele_ring; PROD_RING];
      SIMP_TAC[finite_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_REWRITE_TAC[ADELICGL2_LGE_MAT2_ENTRIES; adele_ring; PROD_RING]];
    REMOVE_THEN "zero" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    REMOVE_THEN "mult" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* 2b. E3: the inclusion at a complex place of the diagonal matrices of      *)
(* GL2(C): elements of GL2 of the adeles, diagonal, multiplicative. (The     *)
(* local lemmas h0, hc, h1, h2 are copied from the proof of                  *)
(* ARCH_FLOW_AT_COMPLEX_ADD of FLT/archcomplex.ml, which is outside the      *)
(* closure of this file; the bound variable g is renamed.)                   *)
(* ------------------------------------------------------------------------- *)

let ANN_ARCH_TRANSLATION = prove
 (`!(k:A ring) (v:A->real).
        v IN infinite_places k /\ ~(v IN real_infinite_places k)
        ==> (!z1 z2.
               ~(z1 = Cx(&0)) /\ ~(z2 = Cx(&0))
               ==> arch_gl_incl_at k v
                     (ring_mat2 z1 (Cx(&0)) (Cx(&0)) z2) IN
                   group_carrier(general_linear_group(adele_ring k)) /\
                   (arch_gl_incl_at k v
                     (ring_mat2 z1 (Cx(&0)) (Cx(&0)) z2))$1$2 =
                   ring_0(adele_ring k) /\
                   (arch_gl_incl_at k v
                     (ring_mat2 z1 (Cx(&0)) (Cx(&0)) z2))$2$1 =
                   ring_0(adele_ring k)) /\
            arch_gl_incl_at k v
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
            group_id(general_linear_group(adele_ring k)) /\
            (!z1 z2 w1 w2.
               ring_matrix_mul (adele_ring k)
                 (arch_gl_incl_at k v (ring_mat2 z1 (Cx(&0)) (Cx(&0)) z2))
                 (arch_gl_incl_at k v (ring_mat2 w1 (Cx(&0)) (Cx(&0)) w2)) =
               arch_gl_incl_at k v
                 (ring_mat2 (z1 * w1) (Cx(&0)) (Cx(&0)) (z2 * w2)))`,
  let h0 = prove
   (`!(k:A ring) (w:A->real).
          w IN complex_infinite_places k
          ==> infinite_place_embedding k w IN complex_embeddings k /\
              ~(RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k w) =
                infinite_place_embedding k w)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `infinite_place_embedding (k:A ring) (w:A->real) IN
                  complex_embeddings k` ASSUME_TAC THENL
     [ASM_MESON_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS];
      ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_INFINITE_PLACE_EMBEDDING) THEN
    ASM_REWRITE_TAC[real_embeddings; IN_ELIM_THM; REAL_CNJ] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM]) in
  let hc = prove
   (`!(k:A ring) (e:A->complex) (em:A->complex) (a:complex) (d:complex).
          e IN complex_embeddings k /\
          ~(RESTRICTION (ring_carrier k) (cnj o e) = e) /\
          em IN complex_embeddings k /\ cnj d = d
          ==> (if RESTRICTION (ring_carrier k) (cnj o em) = e then a
               else if RESTRICTION (ring_carrier k) (cnj o em) =
                       RESTRICTION (ring_carrier k) (cnj o e)
               then cnj a else d) =
              cnj(if em = e then a
                  else if em = RESTRICTION (ring_carrier k) (cnj o e)
                  then cnj a else d)`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `em:A->complex = e` THEN ASM_REWRITE_TAC[CNJ_CNJ] THEN
    ASM_CASES_TAC
     `em = RESTRICTION (ring_carrier k) (cnj o (e:A->complex))` THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CNJ] THEN
    SUBGOAL_THEN
     `~(RESTRICTION (ring_carrier k) (cnj o em) = (e:A->complex)) /\
      ~(RESTRICTION (ring_carrier k) (cnj o em) =
        RESTRICTION (ring_carrier k) (cnj o (e:A->complex)))`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]) in
  let h1 = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2).
          w IN complex_infinite_places k
          ==> ring_matrix (adele_ring k) (arch_gl_incl_at k w c)`,
    REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP h0) THEN
    SIMP_TAC[ring_matrix; arch_gl_incl_at; LAMBDA_BETA; adele_ring; PROD_RING;
             IN_CROSS; INFINITE_ADELE_RING; IN_ELIM_THM;
             RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
      MATCH_MP_TAC hc THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]]) in
  let h2 = prove
   (`!(k:A ring) (w:A->real) (c:complex^2^2) (c':complex^2^2).
          w IN complex_infinite_places k
          ==> arch_gl_incl_at k w (ring_matrix_mul complex_ring c c') =
              ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w c)
                                             (arch_gl_incl_at k w c')`,
    REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP h0) THEN
    SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(infinite_place_embedding (k:A ring) (w:A->real) =
        RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k w))`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2; h1] THEN
    REWRITE_TAC[arch_gl_incl_at] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING;
                COMPLEX_RING_CLAUSES;
                PAIR_EQ; RESTRICTION_EXTENSION; ARITH_EQ] THEN
    ASM_SIMP_TAC[RESTRICTION; RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID;
                 RING_MUL_RID; RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1;
                 RING_MATRIX_MUL_2; COMPLEX_RING_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL] THEN CONV_TAC COMPLEX_RING) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->real) IN complex_infinite_places k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[complex_infinite_places; IN_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z1 z2 w1 w2.
       ring_matrix_mul (adele_ring k)
         (arch_gl_incl_at (k:A ring) v (ring_mat2 z1 (Cx(&0)) (Cx(&0)) z2))
         (arch_gl_incl_at k v (ring_mat2 w1 (Cx(&0)) (Cx(&0)) w2)) =
       arch_gl_incl_at k v
         (ring_mat2 (z1 * w1) (Cx(&0)) (Cx(&0)) (z2 * w2))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[GSYM h2] THEN AP_TERM_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             RING_MAT2_EQ] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) v
      (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
    ring_matrix_1 (adele_ring k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[arch_gl_incl_at; ring_matrix_1; LAMBDA_BETA; DIMINDEX_2;
             ARITH] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ; CNJ_CX; COND_ID] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z1:complex`; `z2:complex`] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[h1] THEN REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
      EXISTS_TAC
       `ring_matrix_det (adele_ring k)
          (arch_gl_incl_at (k:A ring) v
             (ring_mat2 (inv z1) (Cx(&0)) (Cx(&0)) (inv z2)))` THEN
      REWRITE_TAC[RING_MATRIX_DET] THEN
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`;
        `arch_gl_incl_at (k:A ring) v
           (ring_mat2 z1 (Cx(&0)) (Cx(&0)) z2)`;
        `arch_gl_incl_at (k:A ring) v
           (ring_mat2 (inv z1) (Cx(&0)) (Cx(&0)) (inv z2))`]
       RING_MATRIX_DET_MUL) THEN
      ASM_SIMP_TAC[h1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RINV; RING_MATRIX_DET_1];
      SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ; CNJ_CX; COND_ID] THEN
      REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING];
      SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ; CNJ_CX; COND_ID] THEN
      REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING]];
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 3. The commutative ring of operators spanned by the left translations by  *)
(* diagonal elements of GL2 of the adeles (cut off outside the group).       *)
(* ========================================================================= *)

let cbd_ann_shift = new_definition
 `cbd_ann_shift (k:A ring)
     (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    \(psi:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (y:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
       if y IN group_carrier(general_linear_group(adele_ring k))
       then psi(ring_matrix_mul (adele_ring k) d y) else Cx(&0)`;;

let cbd_ann_shifts = new_definition
 `cbd_ann_shifts (k:A ring) =
    {t | ?d. d IN group_carrier(general_linear_group(adele_ring k)) /\
             d$1$2 = ring_0(adele_ring k) /\
             d$2$1 = ring_0(adele_ring k) /\
             t = cbd_ann_shift k d}`;;

let cbd_ann_shift_ring = new_definition
 `cbd_ann_shift_ring (k:A ring) =
    ips_operator_ring (cbd_ann_shifts k)
      (cbd_ann_shift k (ring_matrix_1 (adele_ring k)))`;;

let CBDANN5B_SHIFT_COMPOSE = prove
 (`!(k:A ring) d1 d2.
        d1 IN group_carrier(general_linear_group(adele_ring k)) /\
        d2 IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_ann_shift k d1 o cbd_ann_shift k d2 =
            cbd_ann_shift k (ring_matrix_mul (adele_ring k) d2 d1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM; cbd_ann_shift] THEN
  MAP_EVERY X_GEN_TAC
   [`psi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
  ASM_CASES_TAC
   `(y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

let CBDANN5B_SHIFT_MONOID = prove
 (`!k:A ring.
        ips_operator_monoid (cbd_ann_shifts k)
          (cbd_ann_shift k (ring_matrix_1 (adele_ring k)))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_1 (adele_ring (k:A ring))
     :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (ring_matrix_1 (adele_ring k)
     :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$2 =
    ring_0(adele_ring k) /\
    (ring_matrix_1 (adele_ring k)
     :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$1 =
    ring_0(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_1_MAT2; RING_MAT2_COMPONENT;
                IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL; RING_UNIT_1];
    ALL_TAC] THEN
  REWRITE_TAC[ips_operator_monoid] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN
    EXISTS_TAC
     `ring_matrix_1 (adele_ring (k:A ring))
      :(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN
     `d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
     STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IPS_LINEAR_UNIV; cbd_ann_shift; FUN_EQ_THM] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[CBDANN5B_SHIFT_COMPOSE] THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)));
        GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID]];
    REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN
       `d1:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
       STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN
       `d2:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
       STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CBDANN5B_SHIFT_COMPOSE] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`;
      `d2:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `d1:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     GENERAL_LINEAR_GROUP_2_DIAGONAL_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC
       `ring_matrix_mul (adele_ring (k:A ring))
          (d2:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          (d1:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
      ASM_REWRITE_TAC[];
      AP_TERM_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE THEN
      ASM_REWRITE_TAC[]]]);;

let CBDANN5B_SHIFT_RING = prove
 (`!k:A ring.
        ring_carrier(cbd_ann_shift_ring k) =
        ips_operator_span (cbd_ann_shifts k) /\
        ring_0(cbd_ann_shift_ring k) = (\f a. Cx(&0)) /\
        ring_1(cbd_ann_shift_ring k) =
        cbd_ann_shift k (ring_matrix_1 (adele_ring k)) /\
        ring_neg(cbd_ann_shift_ring k) = (\t f a. --(t f a)) /\
        ring_add(cbd_ann_shift_ring k) = (\t u f a. t f a + u f a) /\
        ring_mul(cbd_ann_shift_ring k) = (\t u. t o u)`,
  GEN_TAC THEN REWRITE_TAC[cbd_ann_shift_ring] THEN
  MATCH_MP_TAC IPS_OPERATOR_RING THEN REWRITE_TAC[CBDANN5B_SHIFT_MONOID]);;

let CBDANN5B_SHIFT_IN_SPAN = prove
 (`!(k:A ring) d.
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        d$1$2 = ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k)
        ==> cbd_ann_shift k d IN ips_operator_span (cbd_ann_shifts k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IPS_OPERATOR_SPAN_INC THEN
  REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN
  EXISTS_TAC
   `d:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5B_SPAN_CMUL = prove
 (`!(m:((B->complex)->(B->complex))->bool) t c.
        t IN ips_operator_span m
        ==> (\f a. c * t f a) IN ips_operator_span m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN] THEN DISCH_TAC THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ips_operator_span_RULES))) THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5B_SPAN_LINEAR = prove
 (`!(k:A ring) t.
        t IN ips_operator_span (cbd_ann_shifts k)
        ==> (!x y. t (\a. x a + y a) = (\a. t x a + t y a)) /\
            (!c x. t (\a. c * x a) = (\a. c * t x a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM IPS_LINEAR_UNIV] THEN
  MATCH_MP_TAC IPS_OPERATOR_SPAN_LINEAR THEN
  EXISTS_TAC `cbd_ann_shifts (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` CBDANN5B_SHIFT_MONOID) THEN
  REWRITE_TAC[ips_operator_monoid] THEN MESON_TAC[]);;

let CBDANN5B_CMUL_MUL = prove
 (`!(k:A ring) t u c1 c2.
        t IN ips_operator_span (cbd_ann_shifts k)
        ==> ring_mul (cbd_ann_shift_ring k)
              (\f a. c1 * t f a) (\f a. c2 * u f a) =
            (\f a. (c1 * c2) * ring_mul (cbd_ann_shift_ring k) t u f a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CBDANN5B_SPAN_LINEAR) THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING; FUN_EQ_THM; o_THM] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let CBDANN5B_SHIFT_POW = prove
 (`!(k:A ring) d i.
        d IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_pow (cbd_ann_shift_ring k) (cbd_ann_shift k d) i =
            cbd_ann_shift k
              (group_pow (general_linear_group(adele_ring k)) d i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; group_pow; CBDANN5B_SHIFT_RING;
                CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)];
    ASM_REWRITE_TAC[ring_pow; group_pow] THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    ASM_SIMP_TAC[CBDANN5B_SHIFT_COMPOSE; GROUP_POW] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_COMMUTES_POW THEN ASM_REWRITE_TAC[]]);;

let CBDANN5B_CMUL_POW = prove
 (`!(k:A ring) t c i.
        t IN ips_operator_span (cbd_ann_shifts k)
        ==> ring_pow (cbd_ann_shift_ring k) (\f a. c * t f a) i =
            (\f a. c pow i * ring_pow (cbd_ann_shift_ring k) t i f a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; complex_pow; COMPLEX_MUL_LID; ETA_AX];
    ASM_REWRITE_TAC[ring_pow; complex_pow] THEN
    ASM_SIMP_TAC[CBDANN5B_CMUL_MUL; ETA_AX]]);;

let CBDANN5B_FIN_ELT_POW = prove
 (`!(k:A ring) (v:A->bool) m n i.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> group_pow (general_linear_group(adele_ring k))
              (cbd_ann_fin_elt k v m n) i =
            cbd_ann_fin_elt k v (m * &i) (n * &i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ANN_FINITE_TRANSLATION) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[group_pow; INT_MUL_RZERO];
    ASM_REWRITE_TAC[group_pow] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_REWRITE_TAC[] THEN BINOP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN CONV_TAC INT_RING]);;

let CBDANN5B_ARCH_ELT_POW = prove
 (`!(k:A ring) (v:A->real) z1 z2 i.
        v IN infinite_places k /\ ~(v IN real_infinite_places k)
        ==> group_pow (general_linear_group(adele_ring k))
              (arch_gl_incl_at k v (ring_mat2 z1 (Cx(&0)) (Cx(&0)) z2)) i =
            arch_gl_incl_at k v
              (ring_mat2 (z1 pow i) (Cx(&0)) (Cx(&0)) (z2 pow i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ANN_ARCH_TRANSLATION) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[group_pow; complex_pow];
    ASM_REWRITE_TAC[group_pow; complex_pow] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_REWRITE_TAC[]]);;

let CBDANN5B_PRODUCT_SHIFT = prove
 (`!(k:A ring) (c:K->real) (dv:K->ann5b_gl) s.
        FINITE s /\
        (!v. v IN s
             ==> dv v IN group_carrier(general_linear_group(adele_ring k)) /\
                 (dv v)$1$2 = ring_0(adele_ring k) /\
                 (dv v)$2$1 = ring_0(adele_ring k))
        ==> ring_product (cbd_ann_shift_ring k) s
              (\v f a. Cx(c v) * cbd_ann_shift k (dv v) f a) =
            (\f a. Cx(product s c) *
                   cbd_ann_shift k
                     (group_sum (general_linear_group(adele_ring k)) s dv)
                     f a)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_PRODUCT_CLAUSES; PRODUCT_CLAUSES;
                group_sum; GROUP_PRODUCT_CLAUSES] THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING; COMPLEX_MUL_LID; ETA_AX;
                CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `gs = group_sum (general_linear_group(adele_ring (k:A ring)))
           (s:K->bool) (dv:K->ann5b_gl)` THEN
  SUBGOAL_THEN
   `(gs:ann5b_gl) IN group_carrier(general_linear_group(adele_ring k)) /\
    gs$1$2 = ring_0(adele_ring k) /\ gs$2$1 = ring_0(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gs" THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(ann5b_gl)group`;
      `{mg:ann5b_gl |
        mg IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        mg$1$2 = ring_0(adele_ring k) /\ mg$2$1 = ring_0(adele_ring k)}`;
      `s:K->bool`; `dv:K->ann5b_gl`] IN_SUBGROUP_SUM) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP_2_DIAGONAL_SUBGROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_ann_shift k ((dv:K->ann5b_gl) x) IN
    ips_operator_span (cbd_ann_shifts (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\f a. Cx((c:K->real) x) * cbd_ann_shift k ((dv:K->ann5b_gl) x) f a) IN
    ring_carrier(cbd_ann_shift_ring (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
    MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  ASM_SIMP_TAC[CBDANN5B_CMUL_MUL; ETA_AX] THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
  ASM_SIMP_TAC[CBDANN5B_SHIFT_COMPOSE; PRODUCT_CLAUSES; CX_MUL] THEN
  SUBGOAL_THEN
   `group_sum (general_linear_group(adele_ring (k:A ring)))
      ((x:K) INSERT s) (dv:K->ann5b_gl) =
    ring_matrix_mul (adele_ring k) gs (dv x)`
  SUBST1_TAC THENL [ALL_TAC; REFL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(ann5b_gl)group`;
    `x:K`; `s:K->bool`; `dv:K->ann5b_gl`] GROUP_SUM_CLAUSES_COMMUTING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `j:K` THEN STRIP_TAC THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE THEN
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 4. The kernels of the pure tensors that are built from f by changing the  *)
(* archimedean factor and the components at the primes of a.                 *)
(* ========================================================================= *)

(* The context (f a pure test function of the level ul with factorization    *)
(* fa, fs, accepted fa, spherical components at the primes of a, which are   *)
(* outside s), data fa', fs' that STF_PURE_REPLACE accepts (fa' accepted and *)
(* 0 where fa is; fs' p spherical and 0 where fs p is), an operator t of     *)
(* the span of the translations, and: every pure tensor with the factor fa'  *)
(* and the components fs' p at the primes of a, fs p elsewhere, has the      *)
(* horocycle kernel t applied to the kernel of f in the second variable.     *)

let cbd_ann_term_kernel = new_definition
 `cbd_ann_term_kernel (k:A ring) (a:A) ul s s1 (f:ann5b_fn) fa fs fa' fs'
     (t:ann5b_fn->ann5b_fn) <=>
    number_field k /\ real_infinite_places k = {} /\
    a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
    cbd_level k s ul /\ (!p. p IN s ==> ~(a IN p)) /\
    cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
    (?fq. is_unit_factorization k s1 f fa fq fs) /\
    fa IN cbd_arch_accepted k /\
    (!p. p IN cbd_ann_primes k a
         ==> p IN s1 /\ fs p IN cbd_local_spherical k p) /\
    fa' IN cbd_arch_accepted k /\
    ((!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa x = Cx(&0))
     ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
              ==> fa' x = Cx(&0))) /\
    (!p. p IN cbd_ann_primes k a
         ==> fs' p IN cbd_local_spherical k p /\
             ((!x. x IN group_carrier
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) p)))
                   ==> fs p x = Cx(&0))
              ==> (!x. x IN group_carrier
                              (general_linear_group
                                (fraction_ring
                                  (adic_completion_ring
                                     (ring_of_integers k) p)))
                       ==> fs' p x = Cx(&0)))) /\
    t IN ips_operator_span (cbd_ann_shifts k) /\
    (!f2 q2. cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
             is_unit_factorization k s1 f2 fa' q2
               (\p. if a IN p then fs' p else fs p)
             ==> !x y.
                    x IN group_carrier(general_linear_group(adele_ring k)) /\
                    y IN group_carrier(general_linear_group(adele_ring k))
                    ==> cbd_horocycle k f2 x y =
                        t (cbd_horocycle k f x) y)`;;

(* The conjuncts of the predicate as labelled assumptions lab1 to lab15.     *)

let cbdann5b_unfold (lab:string) : thm_tactic =
  fun th -> cbdann5_label lab (GEN_REWRITE_RULE I [cbd_ann_term_kernel] th);;

(* A pure tensor with given admissible data exists (STF_PURE_REPLACE).       *)

let CBDANN5B_TERM_EXISTS = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' t.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' t
      ==> ?f2 q2.
            cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
            is_unit_factorization k s1 f2 fa' q2
              (\p. if a IN p then fs' p else fs p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5b_unfold "h") THEN
  USE_THEN "h8" (X_CHOOSE_TAC
   `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`) THEN
  USE_THEN "h7" (LABEL_TAC "pr" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  W(fun (asl,w) ->
    let cj = rand(rand(snd(strip_exists w))) in
    let v = cbdann5_fv (asl,w) in
    MP_TAC(ISPECL
     [v "k"; v "s"; v "ul"; v "s1"; v "f"; v "fa"; v "fq"; v "fs";
      v "fa'"; cj] STF_PURE_REPLACE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN5_ACCEPTED_IN_ALGEBRA THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k})`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "h6" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "h13" (fun th -> FIRST_ASSUM(ACCEPT_TAC o MATCH_MP th))];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f3:ann5b_fn`
   (X_CHOOSE_THEN
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`f3:ann5b_fn`;
    `q3:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The base: the data of f itself, with the unit of the ring.                *)

let CBDANN5B_KERNEL_BASE = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fq fs.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_level k s ul /\ (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      fa IN cbd_arch_accepted k /\
      (!p. p IN cbd_ann_primes k a
           ==> p IN s1 /\ fs p IN cbd_local_spherical k p)
      ==> cbd_ann_term_kernel k a ul s s1 f fa fs fa fs
            (ring_1(cbd_ann_shift_ring k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_ann_term_kernel] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC
     `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    MP_TAC(ISPEC `cbd_ann_shift_ring (k:A ring)` RING_1) THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING];
    MAP_EVERY X_GEN_TAC
     [`f2:ann5b_fn`;
      `q2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
    MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      USE_THEN "u2" (MP_TAC o SPEC (v "fs") o
        MATCH_MP CBDANN5_FACTORIZATION_COMPS_EQ_IMP)) THEN
    ANTS_TAC THENL [REWRITE_TAC[COND_ID]; DISCH_TAC] THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; `cbd_ktypes (k:A ring)`; `cbd_ktypes (k:A ring)`;
        v "ul"; v "ul"; v "s1"; v "f2"; v "f"; v "fa"; v "q2"; v "fq";
        v "fs"; v "fs"] CBDANN5_PURE_UNIQUE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CBDANN5B_SHIFT_RING; cbd_ann_shift] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID]]);;

(* The components may be changed pointwise at the primes of a.               *)

let CBDANN5B_KERNEL_EQ = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' fs'' t.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' t /\
      (!p. p IN cbd_ann_primes k a ==> fs' p = fs'' p)
      ==> cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs'' t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (cbdann5b_unfold "h") (LABEL_TAC "eq")) THEN
  USE_THEN "h7" (LABEL_TAC "pr" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  REWRITE_TAC[cbd_ann_term_kernel] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "eq" (fun th -> FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP th)) THEN
    USE_THEN "h13" (fun th -> FIRST_ASSUM(ACCEPT_TAC o MATCH_MP th));
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f2:ann5b_fn`;
    `q2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
  USE_THEN "h15" MATCH_MP_TAC THEN
  EXISTS_TAC
   `q2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    USE_THEN "u2" (MP_TAC o SPEC (rand w) o
      MATCH_MP CBDANN5_FACTORIZATION_COMPS_EQ_IMP)) THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  BETA_TAC THEN ASM_CASES_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "eq" MATCH_MP_TAC THEN
  REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "pr" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  SIMP_TAC[]);;

(* One prime of a: right convolution of the component with a power sum       *)
(* (ANN_POWER_SUM_KERNEL), on the kernels.                                   *)

let CBDANN5B_PRIME_STEP = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' t p n.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' t /\
      p IN cbd_ann_primes k a
      ==> !f2 q2.
            cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
            is_unit_factorization k s1 f2 fa' q2
              (\q. if a IN q
                   then (if q = p
                         then hecke_convolution
                                (general_linear_group
                                  (fraction_ring
                                    (adic_completion_ring
                                       (ring_of_integers k) p)))
                                (local_integral_set k p) complex_ring
                                (fs' p) (cbd_hecke_power_sum k p n)
                         else fs' q)
                   else fs q)
            ==> !x y.
                  x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k))
                  ==> cbd_horocycle k f2 x y =
                      t (cbd_horocycle k f x)
                        (ring_matrix_mul (adele_ring k)
                           (cbd_ann_fin_elt k p (-- &n) (&0)) y) +
                      Cx(&(CARD(ring_carrier
                                 (quotient_ring
                                   (adic_completion_ring
                                      (ring_of_integers k) p)
                                   (ideal_generated
                                     (adic_completion_ring
                                        (ring_of_integers k) p)
                                     {@wq. ring_irreducible
                                             (adic_completion_ring
                                                (ring_of_integers k) p)
                                             wq})))) pow n) *
                      t (cbd_horocycle k f x)
                        (ring_matrix_mul (adele_ring k)
                           (cbd_ann_fin_elt k p (&0) (-- &n)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "pin")) THEN
  USE_THEN "ker" (cbdann5b_unfold "h") THEN
  USE_THEN "h7" (fun th ->
    let th' = GEN_REWRITE_RULE I [cbd_pure_test_fn] th in
    LABEL_TAC "fin" (CONJUNCT1 th') THEN
    LABEL_TAC "pr" (CONJUNCT1(CONJUNCT2 th'))) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; v "a"; v "s"; v "s1"; v "fs"; v "p"]
             CBDANN5_ANN_PRIME_FACTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "h13" (fun th ->
    USE_THEN "pin" (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  USE_THEN "ker" (X_CHOOSE_THEN `g0:ann5b_fn` (X_CHOOSE_THEN `q0:ann5b_ff`
    (CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "u0"))) o
    MATCH_MP CBDANN5B_TERM_EXISTS) THEN
  USE_THEN "h15" (fun th -> USE_THEN "p0" (fun p0 -> USE_THEN "u0"
    (fun u0 -> LABEL_TAC "k0" (MATCH_MP th (CONJ p0 u0))))) THEN
  MAP_EVERY X_GEN_TAC [`f2:ann5b_fn`; `q2:ann5b_ff`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
  MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_FINITE_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el" o CONJUNCT1) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    let cs = rand(concl(snd(find (fun (l,_) -> l = "u0") (fst gl)))) in
    let th = REWRITE_RULE[ASSUME `(a:A) IN p`]
      (BETA_RULE(ISPECL
        [v "k"; v "p"; v "n"; v "s1"; v "g0"; v "fa'"; v "q0"; cs;
         v "f2"; v "q2"; v "x"; v "y"] ANN_POWER_SUM_KERNEL)) in
    let hyps = conjuncts(lhand(concl th)) in
    USE_THEN "u2" (MP_TAC o SPEC (rand(el 8 hyps)) o
      MATCH_MP CBDANN5_FACTORIZATION_COMPS_EQ_IMP) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_CASES_TAC `q:A->bool = p` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM cbd_ann_fin_elt] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (cbd_ann_fin_elt k p (-- &n) (&0)) (y:ann5b_gl) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k)
      (cbd_ann_fin_elt k p (&0) (-- &n)) y IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The rule for one prime p of a and the part i (n = i * e): the operator    *)
(* is the i-th power sum of the scaled translations x = L(d(-e,0)) and       *)
(* y = N^e L(d(0,-e)), N the cardinality of the residue field.               *)

let CBDANN5B_KERNEL_PRIME = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' t p e i.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' t /\
      p IN cbd_ann_primes k a
      ==> cbd_ann_term_kernel k a ul s s1 f fa fs fa'
            (\q. if q = p
                 then hecke_convolution
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) p)))
                        (local_integral_set k p) complex_ring
                        (fs' p) (cbd_hecke_power_sum k p (i * e))
                 else fs' q)
            (ring_mul (cbd_ann_shift_ring k)
               (ring_add (cbd_ann_shift_ring k)
                  (ring_pow (cbd_ann_shift_ring k)
                     (cbd_ann_shift k (cbd_ann_fin_elt k p (-- &e) (&0))) i)
                  (ring_pow (cbd_ann_shift_ring k)
                     (\psi y.
                        Cx(&(CARD(ring_carrier
                                   (quotient_ring
                                     (adic_completion_ring
                                        (ring_of_integers k) p)
                                     (ideal_generated
                                       (adic_completion_ring
                                          (ring_of_integers k) p)
                                       {@wq. ring_irreducible
                                               (adic_completion_ring
                                                  (ring_of_integers k) p)
                                               wq})))) pow e) *
                        cbd_ann_shift k (cbd_ann_fin_elt k p (&0) (-- &e))
                          psi y)
                     i))
               t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "pin")) THEN
  USE_THEN "ker" (cbdann5b_unfold "h") THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; v "a"; v "s"; v "s1"; v "fs"; v "p"]
             CBDANN5_ANN_PRIME_FACTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "h13" (fun th -> USE_THEN "pin" (fun pin ->
    let th' = MATCH_MP th pin in
    ASSUME_TAC(CONJUNCT1 th') THEN LABEL_TAC "zp" (CONJUNCT2 th'))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_FINITE_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `cbd_ann_shift k (cbd_ann_fin_elt (k:A ring) p (-- &e) (&0)) IN
    ips_operator_span (cbd_ann_shifts k) /\
    cbd_ann_shift k (cbd_ann_fin_elt k p (&0) (-- &e)) IN
    ips_operator_span (cbd_ann_shifts k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_term_kernel] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q:A->bool = p` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[cbd_local_spherical] THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
        REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical]
          THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `i * e:num`]
          ANN_POWER_SUM_SPHERICAL) THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        MATCH_MP_TAC HECKE_CONVOLUTION_EQ_0_LEFT THEN
        REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP] THEN
        USE_THEN "zp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ASM_REWRITE_TAC[] THEN
      USE_THEN "h13" (fun th -> FIRST_ASSUM(ACCEPT_TAC o MATCH_MP th))];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(SPEC `k:A ring` CBDANN5B_SHIFT_RING))] THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f2:ann5b_fn`; `q2:ann5b_ff`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
  MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
  USE_THEN "ker" (fun ker -> USE_THEN "pin" (fun pin ->
    MP_TAC(SPECL [`f2:ann5b_fn`; `q2:ann5b_ff`]
      (SPEC `i * e:num` (MATCH_MP CBDANN5B_PRIME_STEP (CONJ ker pin)))))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:ann5b_gl`; `y:ann5b_gl`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[CBDANN5B_SHIFT_POW; CBDANN5B_CMUL_POW;
               CBDANN5B_FIN_ELT_POW; ETA_AX] THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING; o_THM] THEN
  REWRITE_TAC[cbd_ann_shift] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `-- &e * &i:int = -- &(i * e) /\ &0 * &i:int = &0`
   (fun th -> REWRITE_TAC[th])
  THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
      REWRITE_TAC[INT_MUL_LZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_POW; REAL_POW_POW] THEN
  SUBST1_TAC(ARITH_RULE `(e:num) * i = i * e`) THEN REFL_TAC);;

(* A unit factorization may take the finite factor of another one with the   *)
(* same components (the finite factors agree on GL2 of the finite adeles).   *)

let CBDANN5B_FACTORIZATION_FIN_SWAP = prove
 (`!(k:A ring) s (f:ann5b_fn) (f':ann5b_fn) fa fa' fq fq' fs.
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa' fq' fs
        ==> is_unit_factorization k s f fa fq' fs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "u2")) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "s"; v "f"; v "f'"; v "fa"; v "fa'"; v "fq"; v "fq'";
      v "fs"; v "fs"] CBDANN5_UNIT_FACTORIZATION_FIN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fin")] THEN
  USE_THEN "u1" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  USE_THEN "u2" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  REWRITE_TAC[is_unit_factorization] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `y:ann5b_gl` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(lambda i j. SND((y:ann5b_gl)$i$j))
      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 IN
    group_carrier
      (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:ann5b_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING;
                ring_matrix_map] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "u1" (MP_TAC o SPEC `y:ann5b_gl` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN USE_THEN "fin" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* One infinite place: the wave operator on the archimedean factor           *)
(* (ANN_WAVE_KERNEL), on the kernels.                                        *)

let CBDANN5B_PLACE_STEP = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' t v c r.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' t /\
      v IN infinite_places k /\ &0 < r
      ==> cbd_arch_wave k v c r fa' IN cbd_arch_accepted k /\
          ((!x. x IN group_carrier
                       (general_linear_group(infinite_adele_ring k))
                ==> fa x = Cx(&0))
           ==> (!x. x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                    ==> cbd_arch_wave k v c r fa' x = Cx(&0))) /\
          (!f2 q2.
            cbd_pure_test_fn k (cbd_ktypes k) ul s1 f2 /\
            is_unit_factorization k s1 f2 (cbd_arch_wave k v c r fa') q2
              (\p. if a IN p then fs' p else fs p)
            ==> !x y.
                  x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k))
                  ==> cbd_horocycle k f2 x y =
                      Cx(exp(--c)) *
                      t (cbd_horocycle k f x)
                        (ring_matrix_mul (adele_ring k)
                           (arch_gl_incl_at k v
                              (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0))
                                 (Cx(&0)) (Cx(r * exp(--c / &2))))) y) +
                      Cx(exp c) *
                      t (cbd_horocycle k f x)
                        (ring_matrix_mul (adele_ring k)
                           (arch_gl_incl_at k v
                              (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0))
                                 (Cx(&0)) (Cx(r * exp(c / &2))))) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") STRIP_ASSUME_TAC) THEN
  USE_THEN "ker" (cbdann5b_unfold "h") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `c:real`; `r:real`]
    CBDANN5_ARCH_WAVE_OPERATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "acc")
    (LABEL_TAC "lin" o CONJUNCT1)) THEN
  CONJ_TAC THENL
   [USE_THEN "acc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
    DISCH_TAC THEN
    W(fun gl -> let u = cbdann5_fv gl in
      USE_THEN "lin" (MP_TAC o SPECL
       [`Cx(&0)`; `Cx(&0)`; u "fa'"; u "fa'"; u "fa'"; u "x"])) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "h12" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "ker" (X_CHOOSE_THEN `g0:ann5b_fn` (X_CHOOSE_THEN `q0:ann5b_ff`
    (CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "u0"))) o
    MATCH_MP CBDANN5B_TERM_EXISTS) THEN
  USE_THEN "h15" (fun th -> USE_THEN "p0" (fun p0 -> USE_THEN "u0"
    (fun u0 -> LABEL_TAC "k0" (MATCH_MP th (CONJ p0 u0))))) THEN
  MAP_EVERY X_GEN_TAC [`f2:ann5b_fn`; `q2:ann5b_ff`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
  MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
  USE_THEN "u2" (fun u2 -> USE_THEN "u0" (fun u0 ->
    LABEL_TAC "u3" (MATCH_MP CBDANN5B_FACTORIZATION_FIN_SWAP
      (CONJ u2 u0)))) THEN
  W(fun gl -> let u = cbdann5_fv gl in
    let cs = rand(concl(snd(find (fun (l,_) -> l = "u0") (fst gl)))) in
    MP_TAC(ISPECL
     [u "k"; u "v"; u "c"; u "r"; u "s1"; u "g0"; u "fa'"; u "q0"; cs;
      u "f2"; u "x"; u "y"] ANN_WAVE_KERNEL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ANN_ARCH_TRANSLATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ae" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `~(Cx(r * exp(c / &2)) = Cx(&0)) /\ ~(Cx(r * exp(--c / &2)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_ENTIRE; REAL_EXP_NZ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (arch_gl_incl_at k v
         (ring_mat2 (Cx(r * exp(c / &2))) (Cx(&0)) (Cx(&0))
                    (Cx(r * exp(--c / &2))))) (y:ann5b_gl) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k)
      (arch_gl_incl_at k v
         (ring_mat2 (Cx(r * exp(--c / &2))) (Cx(&0)) (Cx(&0))
                    (Cx(r * exp(c / &2))))) y IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The rule for one infinite place v and the part i: the wave operator with  *)
(* c = i log |a|_v read at |a|_v^(-i/2); the operator is the i-th power sum  *)
(* of x = |a|_v L(diag(1/|a|_v,1)) and y = |a|_v^-1 L(diag(1,1/|a|_v)).      *)

let CBDANN5B_KERNEL_PLACE = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' t v i.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' t /\
      v IN infinite_places k
      ==> cbd_ann_term_kernel k a ul s s1 f fa fs
            (cbd_arch_wave k v (&i * log(v a)) (inv(sqrt(v a)) pow i) fa')
            fs'
            (ring_mul (cbd_ann_shift_ring k)
               (ring_add (cbd_ann_shift_ring k)
                  (ring_pow (cbd_ann_shift_ring k)
                     (\psi y.
                        Cx(v a) *
                        cbd_ann_shift k
                          (arch_gl_incl_at k v
                             (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0))
                                        (Cx(&1))))
                          psi y)
                     i)
                  (ring_pow (cbd_ann_shift_ring k)
                     (\psi y.
                        Cx(inv(v a)) *
                        cbd_ann_shift k
                          (arch_gl_incl_at k v
                             (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0))
                                        (Cx(inv(v a)))))
                          psi y)
                     i))
               t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "vin")) THEN
  USE_THEN "ker" (cbdann5b_unfold "h") THEN
  SUBGOAL_THEN `&0 < (v:A->real) a` (LABEL_TAC "va") THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `a:A`] INFINITE_PLACES_POS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v:A->real) IN real_infinite_places k)` (LABEL_TAC "vc")
  THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(SPECL [`(v:A->real) a`; `i:num`] REAL_EXP_LOG_SQRT_POW) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  W(fun gl -> let u = cbdann5_fv gl in
    MP_TAC(ISPECL
     [u "k"; u "a"; u "ul"; u "s"; u "s1"; u "f"; u "fa"; u "fs"; u "fa'";
      u "fs'"; u "t"; u "v"; `&i * log((v:A->real) a)`;
      `inv(sqrt((v:A->real) a)) pow i`] CBDANN5B_PLACE_STEP)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "acc")
    (CONJUNCTS_THEN2 (LABEL_TAC "zer") (LABEL_TAC "krn"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ANN_ARCH_TRANSLATION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ae" o CONJUNCT1) THEN
  SUBGOAL_THEN `~(Cx(inv((v:A->real) a)) = Cx(&0)) /\ ~(Cx(&1) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_ann_shift k
      (arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0)) (Cx(&1)))) IN
    ips_operator_span (cbd_ann_shifts k) /\
    cbd_ann_shift k
      (arch_gl_incl_at k v
         (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv(v a))))) IN
    ips_operator_span (cbd_ann_shifts k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_ann_term_kernel] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1(SPEC `k:A ring` CBDANN5B_SHIFT_RING))] THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN
      MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[CBDANN5B_SHIFT_RING] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f2:ann5b_fn`; `q2:ann5b_ff`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "u2")) THEN
  MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
  USE_THEN "krn" (fun th -> USE_THEN "p2" (fun p2 -> USE_THEN "u2"
    (fun u2 -> MP_TAC(SPECL [`x:ann5b_gl`; `y:ann5b_gl`]
                 (MATCH_MP th (CONJ p2 u2)))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CBDANN5B_CMUL_POW; CBDANN5B_SHIFT_POW;
               CBDANN5B_ARCH_ELT_POW; ETA_AX] THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING; o_THM] THEN
  REWRITE_TAC[cbd_ann_shift] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CX_POW; COMPLEX_POW_ONE] THEN
  MATCH_ACCEPT_TAC COMPLEX_ADD_SYM);;

(* The i-th power sum of two members of the span is in the ring.             *)

let CBDANN5B_POWER_SUM_OPERATOR = prove
 (`!(k:A ring) t u i.
        t IN ips_operator_span (cbd_ann_shifts k) /\
        u IN ips_operator_span (cbd_ann_shifts k)
        ==> ring_add (cbd_ann_shift_ring k)
              (ring_pow (cbd_ann_shift_ring k) t i)
              (ring_pow (cbd_ann_shift_ring k) u i) IN
            ring_carrier(cbd_ann_shift_ring k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[CBDANN5B_SHIFT_RING]);;

(* All primes of a finite set w of primes of a, for the part i; hv p is the  *)
(* exponent at p (the valuation of a in the application).                    *)

let CBDANN5B_KERNEL_PRIMES = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' t (hv:(A->bool)->num) i.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' t
      ==> !w. FINITE w
              ==> w SUBSET cbd_ann_primes k a
                  ==> cbd_ann_term_kernel k a ul s s1 f fa fs fa'
                        (\q. if q IN w
                             then hecke_convolution
                                    (general_linear_group
                                      (fraction_ring
                                        (adic_completion_ring
                                           (ring_of_integers k) q)))
                                    (local_integral_set k q) complex_ring
                                    (fs' q)
                                    (cbd_hecke_power_sum k q (i * hv q))
                             else fs' q)
                        (ring_mul (cbd_ann_shift_ring k)
                           (ring_product (cbd_ann_shift_ring k) w
                              (\p. ring_add (cbd_ann_shift_ring k)
                                     (ring_pow (cbd_ann_shift_ring k)
                                        (cbd_ann_shift k
                                           (cbd_ann_fin_elt k p
                                              (-- &(hv p)) (&0))) i)
                                     (ring_pow (cbd_ann_shift_ring k)
                                        (\psi y.
                                           Cx(&(CARD(ring_carrier
                                             (quotient_ring
                                               (adic_completion_ring
                                                  (ring_of_integers k) p)
                                               (ideal_generated
                                                 (adic_completion_ring
                                                    (ring_of_integers k) p)
                                                 {@wq. ring_irreducible
                                                   (adic_completion_ring
                                                      (ring_of_integers k) p)
                                                   wq})))) pow (hv p)) *
                                           cbd_ann_shift k
                                             (cbd_ann_fin_elt k p (&0)
                                                (-- &(hv p))) psi y)
                                        i)))
                           t)`,
  let lemma = prove
   (`!(r:B ring) (xf:K->B) w p t.
          FINITE w /\ ~(p IN w) /\ xf p IN ring_carrier r /\
          t IN ring_carrier r
          ==> ring_mul r (ring_product r (p INSERT w) xf) t =
              ring_mul r (xf p) (ring_mul r (ring_product r w xf) t)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_MUL_ASSOC; RING_PRODUCT]) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ker") THEN
  USE_THEN "ker" (cbdann5b_unfold "h") THEN
  SUBGOAL_THEN
   `(t:ann5b_fn->ann5b_fn) IN ring_carrier(cbd_ann_shift_ring (k:A ring))`
  (LABEL_TAC "tc") THENL
   [ASM_REWRITE_TAC[CBDANN5B_SHIFT_RING]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[NOT_IN_EMPTY; RING_PRODUCT_CLAUSES; ETA_AX] THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `w:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pin") (LABEL_TAC "wsub")) THEN
  REMOVE_THEN "ih" (fun th ->
    USE_THEN "wsub" (LABEL_TAC "kw" o MATCH_MP th)) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; v "a"; v "s"; v "s1"; v "fs"; v "p"]
             CBDANN5_ANN_PRIME_FACTS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_FINITE_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "el" o CONJUNCT1) THEN
  W(fun (asl,w) ->
    let op = rand w in
    let lam = rand(rand(rator op)) in
    let v = cbdann5_fv (asl,w) in
    MP_TAC(BETA_RULE(ISPECL
     [`cbd_ann_shift_ring (k:A ring)`; lam; v "w"; v "p"; v "t"] lemma))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDANN5B_POWER_SUM_OPERATOR THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "kw" (fun kw -> USE_THEN "pin" (fun pin ->
    let kp = SPECL [`(hv:(A->bool)->num) p`; `i:num`]
               (MATCH_MP CBDANN5B_KERNEL_PRIME (CONJ kw pin)) in
    MATCH_MP_TAC CBDANN5B_KERNEL_EQ THEN
    EXISTS_TAC (rand(rator(concl kp))) THEN
    CONJ_TAC THENL [ACCEPT_TAC kp; ALL_TAC])) THEN
  X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN
  ASM_CASES_TAC `q:A->bool = p` THEN ASM_REWRITE_TAC[]);;

(* All places of a list of infinite places, for the part i: the wave         *)
(* operators are applied along the list (as in cbd_comp_wave) and the        *)
(* power sums at the places are composed in front of t.                      *)

let CBDANN5B_KERNEL_PLACES = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs i lv.
      (!v. MEM v lv ==> v IN infinite_places k)
      ==> !fa' fs' tz.
            cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' tz
            ==> cbd_ann_term_kernel k a ul s s1 f fa fs
                  (ITLIST (\v fb. cbd_arch_wave k v (&i * log(v a))
                                    (inv(sqrt(v a)) pow i) fb) lv fa')
                  fs'
                  (ITLIST
                    (\v z.
                       ring_mul (cbd_ann_shift_ring k)
                         (ring_add (cbd_ann_shift_ring k)
                            (ring_pow (cbd_ann_shift_ring k)
                               (\psi y.
                                  Cx(v a) *
                                  cbd_ann_shift k
                                    (arch_gl_incl_at k v
                                       (ring_mat2 (Cx(inv(v a))) (Cx(&0))
                                                  (Cx(&0)) (Cx(&1))))
                                    psi y)
                               i)
                            (ring_pow (cbd_ann_shift_ring k)
                               (\psi y.
                                  Cx(inv(v a)) *
                                  cbd_ann_shift k
                                    (arch_gl_incl_at k v
                                       (ring_mat2 (Cx(&1)) (Cx(&0))
                                                  (Cx(&0)) (Cx(inv(v a)))))
                                    psi y)
                               i))
                         z)
                    lv tz)`,
  REPLICATE_TAC 9 GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM; ITLIST] THEN SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN REWRITE_TAC[MEM; ITLIST] THEN
  DISCH_THEN(LABEL_TAC "mem") THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v:A->real. MEM v t ==> v IN infinite_places (k:A ring)`
  (LABEL_TAC "mt") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "mem" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDANN5B_KERNEL_PLACE THEN CONJ_TAC THENL
   [REMOVE_THEN "ih" (fun ih -> USE_THEN "mt" (fun mt ->
      MATCH_MP_TAC(MP ih mt))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "mem" MATCH_MP_TAC THEN REWRITE_TAC[]]);;

let CBDANN5B_KERNEL_COMP_WAVE = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs fa' fs' tz i.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa' fs' tz
      ==> cbd_ann_term_kernel k a ul s s1 f fa fs
            (cbd_comp_wave k a i fa') fs'
            (ITLIST
              (\v z.
                 ring_mul (cbd_ann_shift_ring k)
                   (ring_add (cbd_ann_shift_ring k)
                      (ring_pow (cbd_ann_shift_ring k)
                         (\psi y.
                            Cx(v a) *
                            cbd_ann_shift k
                              (arch_gl_incl_at k v
                                 (ring_mat2 (Cx(inv(v a))) (Cx(&0))
                                            (Cx(&0)) (Cx(&1))))
                              psi y)
                         i)
                      (ring_pow (cbd_ann_shift_ring k)
                         (\psi y.
                            Cx(inv(v a)) *
                            cbd_ann_shift k
                              (arch_gl_incl_at k v
                                 (ring_mat2 (Cx(&1)) (Cx(&0))
                                            (Cx(&0)) (Cx(inv(v a)))))
                              psi y)
                         i))
                   z)
              (list_of_set (infinite_places k)) tz)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cbd_comp_wave] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "ul"; v "s"; v "s1"; v "f"; v "fa"; v "fs"; v "i";
      `list_of_set (infinite_places (k:A ring))`]
     CBDANN5B_KERNEL_PLACES)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(fun th ->
      SIMP_TAC[MEM_LIST_OF_SET; FINITE_INFINITE_PLACES;
               CONJUNCT1(GEN_REWRITE_RULE I [cbd_ann_term_kernel] th)]);
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The list of parts of a composition: the archimedean factor of the         *)
(* companion term without its coefficient, the components in the form of     *)
(* right convolutions (CBDANN5_COMP_FIN_FOLD), and the composite operator.   *)

let CBDANN5B_KERNEL_PARTS = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs (hv:(A->bool)->num) l.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa fs
        (ring_1(cbd_ann_shift_ring k))
      ==> cbd_ann_term_kernel k a ul s s1 f fa fs
            (ITLIST (\i fb. cbd_comp_wave k a i fb) l fa)
            (\p. ITLIST
                   (\i y. hecke_convolution
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers k) p)))
                            (local_integral_set k p) complex_ring
                            y (cbd_hecke_power_sum k p (i * hv p)))
                   l (fs p))
            (ITLIST
              (\i z.
                 ITLIST
                  (\v z2.
                     ring_mul (cbd_ann_shift_ring k)
                       (ring_add (cbd_ann_shift_ring k)
                          (ring_pow (cbd_ann_shift_ring k)
                             (\psi y.
                                Cx(v a) *
                                cbd_ann_shift k
                                  (arch_gl_incl_at k v
                                     (ring_mat2 (Cx(inv(v a))) (Cx(&0))
                                                (Cx(&0)) (Cx(&1))))
                                  psi y)
                             i)
                          (ring_pow (cbd_ann_shift_ring k)
                             (\psi y.
                                Cx(inv(v a)) *
                                cbd_ann_shift k
                                  (arch_gl_incl_at k v
                                     (ring_mat2 (Cx(&1)) (Cx(&0))
                                                (Cx(&0)) (Cx(inv(v a)))))
                                  psi y)
                             i))
                       z2)
                  (list_of_set (infinite_places k))
                  (ring_mul (cbd_ann_shift_ring k)
                     (ring_product (cbd_ann_shift_ring k)
                        (cbd_ann_primes k a)
                        (\p. ring_add (cbd_ann_shift_ring k)
                               (ring_pow (cbd_ann_shift_ring k)
                                  (cbd_ann_shift k
                                     (cbd_ann_fin_elt k p
                                        (-- &(hv p)) (&0))) i)
                               (ring_pow (cbd_ann_shift_ring k)
                                  (\psi y.
                                     Cx(&(CARD(ring_carrier
                                       (quotient_ring
                                         (adic_completion_ring
                                            (ring_of_integers k) p)
                                         (ideal_generated
                                           (adic_completion_ring
                                              (ring_of_integers k) p)
                                           {@wq. ring_irreducible
                                             (adic_completion_ring
                                                (ring_of_integers k) p)
                                             wq})))) pow (hv p)) *
                                     cbd_ann_shift k
                                       (cbd_ann_fin_elt k p (&0)
                                          (-- &(hv p))) psi y)
                                  i)))
                     z))
              l (ring_1(cbd_ann_shift_ring k)))`,
  REPLICATE_TAC 9 GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; ETA_AX]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN DISCH_THEN(LABEL_TAC "kb") THEN
  REMOVE_THEN "ih" (fun ih ->
    USE_THEN "kb" (LABEL_TAC "kt" o MATCH_MP ih)) THEN
  USE_THEN "kb" (cbdann5b_unfold "h") THEN
  SUBGOAL_THEN `FINITE(cbd_ann_primes (k:A ring) a)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    CONJ_TAC THENL
     [USE_THEN "h7" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [cbd_pure_test_fn]);
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "h10" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST] THEN
  USE_THEN "kt" (MP_TAC o SPEC `cbd_ann_primes (k:A ring) a` o
    SPECL [`hv:(A->bool)->num`; `h:num`] o
    MATCH_MP CBDANN5B_KERNEL_PRIMES) THEN
  REWRITE_TAC[SUBSET_REFL] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `h:num` o MATCH_MP CBDANN5B_KERNEL_COMP_WAVE) THEN
  DISCH_THEN(fun kw ->
    MATCH_MP_TAC CBDANN5B_KERNEL_EQ THEN
    EXISTS_TAC (rand(rator(concl kw))) THEN
    CONJ_TAC THENL [ACCEPT_TAC kw; ALL_TAC]) THEN
  X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. The terms of the companion and their sum.                              *)
(* ========================================================================= *)

(* The operator of one part i applied in front of z: the power sums at the   *)
(* infinite places, composed along the list of the places, of the product    *)
(* over the primes of a of the power sums at the primes (hv p the exponent   *)
(* at p), of z.                                                              *)

let cbd_ann_part_op = new_definition
 `cbd_ann_part_op (k:A ring) (a:A) (hv:(A->bool)->num) (i:num)
     (z:ann5b_fn->ann5b_fn) =
    ITLIST
     (\v z2.
        ring_mul (cbd_ann_shift_ring k)
          (ring_add (cbd_ann_shift_ring k)
             (ring_pow (cbd_ann_shift_ring k)
                (\psi y.
                   Cx(v a) *
                   cbd_ann_shift k
                     (arch_gl_incl_at k v
                        (ring_mat2 (Cx(inv(v a))) (Cx(&0))
                                   (Cx(&0)) (Cx(&1))))
                     psi y)
                i)
             (ring_pow (cbd_ann_shift_ring k)
                (\psi y.
                   Cx(inv(v a)) *
                   cbd_ann_shift k
                     (arch_gl_incl_at k v
                        (ring_mat2 (Cx(&1)) (Cx(&0))
                                   (Cx(&0)) (Cx(inv(v a)))))
                     psi y)
                i))
          z2)
     (list_of_set (infinite_places k))
     (ring_mul (cbd_ann_shift_ring k)
        (ring_product (cbd_ann_shift_ring k)
           (cbd_ann_primes k a)
           (\p. ring_add (cbd_ann_shift_ring k)
                  (ring_pow (cbd_ann_shift_ring k)
                     (cbd_ann_shift k
                        (cbd_ann_fin_elt k p
                           (-- &(hv p)) (&0))) i)
                  (ring_pow (cbd_ann_shift_ring k)
                     (\psi y.
                        Cx(&(CARD(ring_carrier
                          (quotient_ring
                            (adic_completion_ring
                               (ring_of_integers k) p)
                            (ideal_generated
                              (adic_completion_ring
                                 (ring_of_integers k) p)
                              {@wq. ring_irreducible
                                (adic_completion_ring
                                   (ring_of_integers k) p)
                                wq})))) pow (hv p)) *
                        cbd_ann_shift k
                          (cbd_ann_fin_elt k p (&0)
                             (-- &(hv p))) psi y)
                     i)))
        z)`;;

let CBDANN5B_KERNEL_PARTS_OP = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fs (hv:(A->bool)->num) l.
      cbd_ann_term_kernel k a ul s s1 f fa fs fa fs
        (ring_1(cbd_ann_shift_ring k))
      ==> cbd_ann_term_kernel k a ul s s1 f fa fs
            (ITLIST (\i fb. cbd_comp_wave k a i fb) l fa)
            (\p. ITLIST
                   (\i y. hecke_convolution
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers k) p)))
                            (local_integral_set k p) complex_ring
                            y (cbd_hecke_power_sum k p (i * hv p)))
                   l (fs p))
            (ITLIST (\i z. cbd_ann_part_op k a hv i z) l
               (ring_1(cbd_ann_shift_ring k)))`,
  REWRITE_TAC[cbd_ann_part_op] THEN
  MATCH_ACCEPT_TAC CBDANN5B_KERNEL_PARTS);;

(* The j-th term of the companion is its coefficient times a pure tensor     *)
(* whose kernel is the composite of the operators of the parts of the j-th   *)
(* composition, applied to the kernel of f.                                  *)

let CBDANN5B_TERM_KERNEL = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fq fs fj f' hv j.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_level k s ul /\ (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      cbd_companion_terms k a (cbd_comp_card k a) (cbd_comp_fin k a)
        (cbd_comp_arch k a) s1 fa fq fs f fj f' /\
      (!p. p IN cbd_ann_primes k a
           ==> hv p = num_of_int(dedekind_valuation
                                   (ring_of_integers k,k) I p a)) /\
      j < cbd_comp_card k a
      ==> ?g0. cbd_pure_test_fn k (cbd_ktypes k) ul s1 g0 /\
               (!z. fj j z =
                    Cx(FST(ITLIST
                            (\i cs.
                               (--(inv(product (infinite_places k)
                                         (\v. v a)) pow i) /
                                &(i + SND cs) * FST cs,
                                i + SND cs))
                            (EL j (cbd_comp_list k a)) (&1,0))) *
                    g0 z) /\
               (!x y.
                  x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k))
                  ==> cbd_horocycle k g0 x y =
                      ITLIST (\i z. cbd_ann_part_op k a hv i z)
                        (EL j (cbd_comp_list k a))
                        (ring_1(cbd_ann_shift_ring k))
                        (cbd_horocycle k f x) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "c") THEN
  USE_THEN "c8" (cbdann5_label "t" o
    GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  USE_THEN "c7" (LABEL_TAC "pr" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  USE_THEN "t4" (fun th -> USE_THEN "c10" (fun c10 ->
    let th' = MATCH_MP th c10 in
    LABEL_TAC "zo" (CONJUNCT1 th') THEN
    X_CHOOSE_THEN `qj:ann5b_ff` (LABEL_TAC "uj") (CONJUNCT2 th'))) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "ul"; v "s"; v "s1"; v "f"; v "fa"; v "fq"; v "fs"]
     CBDANN5B_KERNEL_BASE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "kp" o
    SPECL [`hv:(A->bool)->num`; `EL j (cbd_comp_list (k:A ring) a)`] o
    MATCH_MP CBDANN5B_KERNEL_PARTS_OP) THEN
  USE_THEN "kp" (X_CHOOSE_THEN `g0:ann5b_fn` (X_CHOOSE_THEN `q0:ann5b_ff`
    (CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "u0"))) o
    MATCH_MP CBDANN5B_TERM_EXISTS) THEN
  EXISTS_TAC `g0:ann5b_fn` THEN
  CONJ_TAC THENL [USE_THEN "p0" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "kp" (fun kp -> USE_THEN "p0" (fun p0 -> USE_THEN "u0"
      (fun u0 -> ACCEPT_TAC(MATCH_MP
        (last(CONJUNCTS(GEN_REWRITE_RULE I [cbd_ann_term_kernel] kp)))
        (CONJ p0 u0)))))] THEN
  X_GEN_TAC `z:ann5b_gl` THEN
  ASM_CASES_TAC
   `(z:ann5b_gl) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL
   [ALL_TAC;
    USE_THEN "zo" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    USE_THEN "p0" (fun p0 -> FIRST_ASSUM(SUBST1_TAC o
      MATCH_MP (MATCH_MP CBDANN5_PURE_ZERO_OFF p0))) THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO]] THEN
  SUBGOAL_THEN
   `(lambda i j. SND((z:ann5b_gl)$i$j))
      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 IN
    group_carrier
      (general_linear_group(finite_adele_ring(ring_of_integers (k:A ring))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(z:ann5b_gl) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING;
                ring_matrix_map] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  W(fun gl ->
    let v = cbdann5_fv gl in
    let get l = concl(snd(find (fun (l',_) -> l' = l) (fst gl))) in
    let uj = get "uj" and u0 = get "u0" in
    MP_TAC(ISPECL
     [v "k"; v "s1"; mk_comb(v "fj",v "j"); v "g0";
      rand(rator(rator uj)); rand(rator(rator u0)); v "qj"; v "q0";
      rand uj; rand u0] CBDANN5_UNIT_FACTORIZATION_FIN)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "uj" ACCEPT_TAC; USE_THEN "u0" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_CASES_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pr" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes (k:A ring) a` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
    USE_THEN "c9" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    USE_THEN "t3" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[cbd_comp_fin] THEN
    MATCH_MP_TAC CBDANN5_COMP_FIN_FOLD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(lambda i j. SND((z:ann5b_gl)$i$j))
    :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "qe")] THEN
  USE_THEN "uj" (MP_TAC o SPEC `z:ann5b_gl` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "u0" (MP_TAC o SPEC `z:ann5b_gl` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "qe" SUBST1_TAC THEN REWRITE_TAC[cbd_comp_arch] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* The kernel of the companion: the sum over the terms.                      *)

let CBDANN5B_COMPANION_KERNEL = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fq fs fj f' hv.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_level k s ul /\ (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      cbd_companion_terms k a (cbd_comp_card k a) (cbd_comp_fin k a)
        (cbd_comp_arch k a) s1 fa fq fs f fj f' /\
      (!p. p IN cbd_ann_primes k a
           ==> hv p = num_of_int(dedekind_valuation
                                   (ring_of_integers k,k) I p a))
      ==> !x y.
            x IN group_carrier(general_linear_group(adele_ring k)) /\
            y IN group_carrier(general_linear_group(adele_ring k))
            ==> cbd_horocycle k f' x y =
                vsum {j | j < cbd_comp_card k a}
                  (\j. Cx(FST(ITLIST
                               (\i cs.
                                  (--(inv(product (infinite_places k)
                                            (\v. v a)) pow i) /
                                   &(i + SND cs) * FST cs,
                                   i + SND cs))
                               (EL j (cbd_comp_list k a)) (&1,0))) *
                       ITLIST (\i z. cbd_ann_part_op k a hv i z)
                         (EL j (cbd_comp_list k a))
                         (ring_1(cbd_ann_shift_ring k))
                         (cbd_horocycle k f x) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "c") THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "ul"; v "s"; v "s1"; v "f"; v "fa"; v "fq"; v "fs";
      v "fj"; v "f'"; v "hv"] CBDANN5B_TERM_KERNEL)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:num->ann5b_fn` (LABEL_TAC "gg")) THEN
  USE_THEN "c8" (cbdann5_label "t" o
    GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
  USE_THEN "t5" SUBST1_TAC THEN
  SUBGOAL_THEN
   `(\gz. vsum {j | j < cbd_comp_card (k:A ring) a}
           (\j. (fj:num->ann5b_fn) j gz)) =
    (\gz. vsum {j | j < cbd_comp_card k a}
           (\j. Cx(FST(ITLIST
                        (\i cs.
                           (--(inv(product (infinite_places k)
                                     (\v. v (a:A))) pow i) /
                            &(i + SND cs) * FST cs,
                            i + SND cs))
                        (EL j (cbd_comp_list k a)) (&1,0))) *
                (gg:num->ann5b_fn) j gz))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:ann5b_gl` THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "gg" (fun th -> FIRST_ASSUM(fun jl ->
      MATCH_ACCEPT_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP th jl)))));
    ALL_TAC] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(BETA_RULE(ISPECL
     [v "k"; `cbd_comp_card (k:A ring) a`;
      `\j:num. Cx(FST(ITLIST
                       (\i cs.
                          (--(inv(product (infinite_places (k:A ring))
                                    (\v. v (a:A))) pow i) /
                           &(i + SND cs) * FST cs,
                           i + SND cs))
                       (EL j (cbd_comp_list k a)) (&1,0)))`;
      v "gg"; v "x"; v "y"] ANN_HOROCYCLE_VSUM))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN5_PURE_CC THEN
    MAP_EVERY EXISTS_TAC
     [`cbd_ktypes (k:A ring)`; `ul:ann5b_gl->bool`; `s1:(A->bool)->bool`] THEN
    USE_THEN "gg" (fun th -> FIRST_ASSUM(fun jl ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP th jl))));
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  USE_THEN "gg" (fun th -> FIRST_ASSUM(fun jl ->
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP th jl))))) THEN
  ASM_REWRITE_TAC[]);;

(* Continuity and compact support: a pure test function is a test function;  *)
(* the companion is a test function; the flat of a pure test function.       *)

let CBDANN5B_COMPANION_TEST_FN = prove
 (`!(k:A ring) a ul s mi s1 (f:ann5b_fn) fa fq fs fj f'.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
      (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      cbd_companion_terms k a (cbd_comp_card k a) (cbd_comp_fin k a)
        (cbd_comp_arch k a) s1 fa fq fs f fj f'
      ==> cbd_test_fn k (cbd_ktypes k) ul s1 f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_test_fn] THEN
  MAP_EVERY EXISTS_TAC
   [`cbd_comp_card (k:A ring) a`; `fj:num->ann5b_fn`] THEN
  CONJ_TAC THENL
   [W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "a"; v "ul"; v "s"; v "mi"; v "s1"; v "f"; v "fa";
        v "fq"; v "fs"; v "fj"; v "f'"] CBDANN5_TERMS_PURE)) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
    SIMP_TAC[]]);;

let CBDANN5B_FLAT_PURE_CC = prove
 (`!(k:A ring) s ul s1 md (f:ann5b_fn).
      number_field k /\ cbd_level k s ul /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f
      ==> continuous_map
            (general_linear_topology (adele_ring k) (adele_topology k),
             euclidean) (spectrum_flat k md f) /\
          (?cpt. compact_in
                   (general_linear_topology (adele_ring k)
                      (adele_topology k)) cpt /\
                 !pt. ~(pt IN cpt) ==> spectrum_flat k md f pt = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; v "s"; v "ul"; v "s1"; v "md"; v "f"]
      STF_FLAT_TEST_FN)) THEN
  ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN] THEN DISCH_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; `cbd_ktypes (k:A ring)`; v "ul"; v "s1";
      `spectrum_flat (k:A ring) md (f:ann5b_fn)`]
     STF_TEST_FN_CONTINUOUS_COMPACT)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 6. The companion in the ring of operators.                                *)
(* ========================================================================= *)

(* The scalars c * 1 of the ring.                                            *)

let CBDANN5B_SCALAR_IN_RING = prove
 (`!(k:A ring) c.
        (\f a. c * ring_1(cbd_ann_shift_ring k) f a) IN
        ring_carrier(cbd_ann_shift_ring k)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING)] THEN
  MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN
  REWRITE_TAC[ETA_AX; GSYM(CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING));
              RING_1]);;

let CBDANN5B_SCALAR_MUL = prove
 (`!(k:A ring) c t.
        t IN ring_carrier(cbd_ann_shift_ring k)
        ==> ring_mul (cbd_ann_shift_ring k)
              (\f a. c * ring_1(cbd_ann_shift_ring k) f a) t =
            (\f a. c * t f a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING)] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`cbd_ann_shifts (k:A ring)`;
    `cbd_ann_shift (k:A ring) (ring_matrix_1 (adele_ring k))`;
    `t:ann5b_fn->ann5b_fn`] IPS_OPERATOR_SPAN_UNIT) THEN
  ASM_REWRITE_TAC[CBDANN5B_SHIFT_MONOID] THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING; FUN_EQ_THM; o_THM] THEN SIMP_TAC[]);;

let CBDANN5B_SCALAR_MUL_SCALAR = prove
 (`!(k:A ring) c1 c2.
        ring_mul (cbd_ann_shift_ring k)
          (\f a. c1 * ring_1(cbd_ann_shift_ring k) f a)
          (\f a. c2 * ring_1(cbd_ann_shift_ring k) f a) =
        (\f a. (c1 * c2) * ring_1(cbd_ann_shift_ring k) f a)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CBDANN5B_SCALAR_MUL; CBDANN5B_SCALAR_IN_RING] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let CBDANN5B_SCALAR_1 = prove
 (`!k:A ring.
        (\f a. Cx(&1) * ring_1(cbd_ann_shift_ring k) f a) =
        ring_1(cbd_ann_shift_ring k)`,
  REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX]);;

let CBDANN5B_SCALAR_OF_NUM = prove
 (`!(k:A ring) n.
        ring_of_num (cbd_ann_shift_ring k) n =
        (\f a. Cx(&n) * ring_1(cbd_ann_shift_ring k) f a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2
    (SPEC_ALL CBDANN5B_SHIFT_RING)))] THEN
  REWRITE_TAC[cbd_ann_shift_ring] THEN
  MATCH_MP_TAC IPS_OPERATOR_RING_OF_NUM THEN
  REWRITE_TAC[CBDANN5B_SHIFT_MONOID]);;

let CBDANN5B_SCALAR_NEG = prove
 (`!(k:A ring) c.
        ring_neg (cbd_ann_shift_ring k)
          (\f a. c * ring_1(cbd_ann_shift_ring k) f a) =
        (\f a. --c * ring_1(cbd_ann_shift_ring k) f a)`,
  REWRITE_TAC[CBDANN5B_SHIFT_RING; FUN_EQ_THM; COMPLEX_MUL_LNEG]);;

let CBDANN5B_SCALAR_POW = prove
 (`!(k:A ring) c i.
        ring_pow (cbd_ann_shift_ring k)
          (\f a. c * ring_1(cbd_ann_shift_ring k) f a) i =
        (\f a. c pow i * ring_1(cbd_ann_shift_ring k) f a)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_1(cbd_ann_shift_ring (k:A ring))`; `c:complex`;
    `i:num`] CBDANN5B_CMUL_POW) THEN
  REWRITE_TAC[RING_POW_ONE] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING)); RING_1]);;

let CBDANN5B_SCALAR_INV_NUM = prove
 (`!(k:A ring) n.
        ~(n = 0)
        ==> ring_inv (cbd_ann_shift_ring k)
              (\f a. Cx(&n) * ring_1(cbd_ann_shift_ring k) f a) =
            (\f a. inv(Cx(&n)) * ring_1(cbd_ann_shift_ring k) f a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  REWRITE_TAC[CBDANN5B_SCALAR_IN_RING; CBDANN5B_SCALAR_MUL_SCALAR] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RINV; CX_INJ; REAL_OF_NUM_EQ;
               CBDANN5B_SCALAR_1]);;

(* The term of a composition in the ring: the fold of Newton's recursion     *)
(* with q i = -((gam 1)^i pw i) is the coefficient of the composition (the   *)
(* real fold of cbd_comp_arch) times the composite of the parts.             *)

let CBDANN5B_COEF_SND = prove
 (`!gam l.
        SND(ITLIST (\i cs. (--(gam pow i) / &(i + SND cs) * FST cs,
                            i + SND cs)) l (&1,0)) =
        ITLIST (\i n. i + n) l 0`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; SND]);;

let CBDANN5B_SCALAR_STEP = prove
 (`!(k:A ring) a1 a2 a3 p t.
        p IN ring_carrier(cbd_ann_shift_ring k) /\
        t IN ring_carrier(cbd_ann_shift_ring k)
        ==> ring_mul (cbd_ann_shift_ring k)
              (ring_mul (cbd_ann_shift_ring k)
                 (\f a. a1 * ring_1(cbd_ann_shift_ring k) f a)
                 (ring_neg (cbd_ann_shift_ring k)
                    (ring_mul (cbd_ann_shift_ring k)
                       (\f a. a2 * ring_1(cbd_ann_shift_ring k) f a) p)))
              (ring_mul (cbd_ann_shift_ring k)
                 (\f a. a3 * ring_1(cbd_ann_shift_ring k) f a) t) =
            ring_mul (cbd_ann_shift_ring k)
              (\f a. --((a1 * a2) * a3) * ring_1(cbd_ann_shift_ring k) f a)
              (ring_mul (cbd_ann_shift_ring k) p t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CBDANN5B_SCALAR_NEG] THEN
  REWRITE_TAC[GSYM CBDANN5B_SCALAR_MUL_SCALAR] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:B ring)
      (ring_mul r s1 (ring_neg r (ring_mul r s2 p)))
      (ring_mul r s3 t) =
    ring_mul r (ring_neg r (ring_mul r (ring_mul r s1 s2) s3))
               (ring_mul r p t)`) THEN
  ASM_REWRITE_TAC[CBDANN5B_SCALAR_IN_RING]);;

let CBDANN5B_TERM_FORM = prove
 (`!(k:A ring) gam (pw:num->ann5b_fn->ann5b_fn) po l.
        (!i. pw i IN ring_carrier(cbd_ann_shift_ring k)) /\
        (!i z. z IN ring_carrier(cbd_ann_shift_ring k)
               ==> po i z = ring_mul (cbd_ann_shift_ring k) (pw i) z) /\
        ALL (\i. 1 <= i) l
        ==> ITLIST (\i z. po i z) l (ring_1(cbd_ann_shift_ring k)) IN
            ring_carrier(cbd_ann_shift_ring k) /\
            FST(ITLIST
                 (\i cs.
                    (ring_mul (cbd_ann_shift_ring k)
                       (ring_mul (cbd_ann_shift_ring k)
                          (ring_inv (cbd_ann_shift_ring k)
                             (ring_of_num (cbd_ann_shift_ring k)
                                (i + SND cs)))
                          (ring_neg (cbd_ann_shift_ring k)
                             (ring_mul (cbd_ann_shift_ring k)
                                (ring_pow (cbd_ann_shift_ring k)
                                   (\f a. Cx gam *
                                          ring_1(cbd_ann_shift_ring k) f a)
                                   i)
                                (pw i))))
                       (FST cs),
                     i + SND cs))
                 l (ring_1(cbd_ann_shift_ring k),0)) =
            ring_mul (cbd_ann_shift_ring k)
              (\f a. Cx(FST(ITLIST
                             (\i cs. (--(gam pow i) / &(i + SND cs) * FST cs,
                                      i + SND cs))
                             l (&1,0))) *
                     ring_1(cbd_ann_shift_ring k) f a)
              (ITLIST (\i z. po i z) l (ring_1(cbd_ann_shift_ring k)))`,
  REPLICATE_TAC 4 GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; ALL; FST; RING_1; CBDANN5B_SCALAR_1] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[ITLIST; RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[ITLIST; FST; SND] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COMPOSITION_TERM_SND; CBDANN5B_COEF_SND] THEN
  ASM_SIMP_TAC[CBDANN5B_SCALAR_OF_NUM; CBDANN5B_SCALAR_INV_NUM;
               CBDANN5B_SCALAR_POW;
               ARITH_RULE `1 <= h ==> ~(h + n = 0)`] THEN
  ASM_SIMP_TAC[CBDANN5B_SCALAR_STEP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_MUL; CX_DIV; CX_NEG; CX_POW; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

(* Finite sums in the ring of operators are pointwise.                       *)

let CBDANN5B_SHIFT_RING_SUM = prove
 (`!(k:A ring) (t:K->ann5b_fn->ann5b_fn) s.
        FINITE s /\
        (!i. i IN s ==> t i IN ips_operator_span (cbd_ann_shifts k))
        ==> ring_sum (cbd_ann_shift_ring k) s t =
            (\f a. vsum s (\i. t i f a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_ann_shift_ring] THEN
  MATCH_MP_TAC IPS_OPERATOR_RING_SUM THEN
  ASM_REWRITE_TAC[CBDANN5B_SHIFT_MONOID]);;

(* The sum over the terms of the companion is the sum over the compositions  *)
(* of the terms of Newton's recursion (ANN_COMP_LIST re-indexes).            *)

let CBDANN5B_SUM_FORM = prove
 (`!(k:A ring) a gam (pw:num->ann5b_fn->ann5b_fn) po.
        (!i. pw i IN ring_carrier(cbd_ann_shift_ring k)) /\
        (!i z. z IN ring_carrier(cbd_ann_shift_ring k)
               ==> po i z = ring_mul (cbd_ann_shift_ring k) (pw i) z)
        ==> (\f y. vsum {j | j < cbd_comp_card k a}
                    (\j. Cx(FST(ITLIST
                                 (\i cs.
                                    (--(gam pow i) / &(i + SND cs) * FST cs,
                                     i + SND cs))
                                 (EL j (cbd_comp_list k a)) (&1,0))) *
                         ITLIST (\i z. po i z) (EL j (cbd_comp_list k a))
                           (ring_1(cbd_ann_shift_ring k)) f y)) =
            ring_sum (cbd_ann_shift_ring k)
              {l:num list |
               ALL (\i. 1 <= i) l /\
               ITLIST (\i n. i + n) l 0 <=
               2 EXP (CARD(cbd_ann_primes k a) + CARD(infinite_places k))}
              (\l. FST(ITLIST
                        (\i cs.
                           (ring_mul (cbd_ann_shift_ring k)
                              (ring_mul (cbd_ann_shift_ring k)
                                 (ring_inv (cbd_ann_shift_ring k)
                                    (ring_of_num (cbd_ann_shift_ring k)
                                       (i + SND cs)))
                                 (ring_neg (cbd_ann_shift_ring k)
                                    (ring_mul (cbd_ann_shift_ring k)
                                       (ring_pow (cbd_ann_shift_ring k)
                                          (\f a. Cx gam *
                                                 ring_1(cbd_ann_shift_ring k)
                                                   f a)
                                          i)
                                       (pw i))))
                              (FST cs),
                            i + SND cs))
                        l (ring_1(cbd_ann_shift_ring k),0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2")) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] ANN_COMP_LIST) THEN
  ABBREV_TAC
   `co = {l:num list |
          ALL (\i. 1 <= i) l /\
          ITLIST (\i n. i + n) l 0 <=
          2 EXP (CARD(cbd_ann_primes (k:A ring) a) +
                 CARD(infinite_places k))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l1")
    (CONJUNCTS_THEN2 (LABEL_TAC "l2") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!j. j < cbd_comp_card (k:A ring) a
        ==> ALL (\i. 1 <= i) (EL j (cbd_comp_list k a))`
  (LABEL_TAC "all") THENL
   [GEN_TAC THEN REWRITE_TAC[cbd_comp_card] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`cbd_comp_list (k:A ring) a`; `j:num`] MEM_EL) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "co" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `co = IMAGE (\j. EL j (cbd_comp_list (k:A ring) a))
               {j | j < cbd_comp_card k a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `l:num list` THEN
    USE_THEN "l1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[MEM_EXISTS_EL; cbd_comp_card] THEN MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~((x:num) < y) /\ ~(y < x) ==> x = y`) THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CBDANN5B_SHIFT_RING_SUM o
    rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING))] THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "gam"; v "pw"; v "po";
        `EL j (cbd_comp_list (k:A ring) a)`] CBDANN5B_TERM_FORM)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[CBDANN5B_SCALAR_IN_RING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:ann5b_fn`; `y:ann5b_gl`] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "gam"; v "pw"; v "po";
      `EL j (cbd_comp_list (k:A ring) a)`] CBDANN5B_TERM_FORM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_SIMP_TAC[CBDANN5B_SCALAR_MUL]);;

(* The translation elements at the primes of a and at the infinite places    *)
(* are diagonal elements of GL2 of the adeles.                               *)

let CBDANN5B_PRIME_ELT = prove
 (`!(k:A ring) a p m n.
        number_field k /\ ~(a = ring_0 k) /\ p IN cbd_ann_primes k a
        ==> cbd_ann_fin_elt k p m n IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (cbd_ann_fin_elt k p m n)$1$2 = ring_0(adele_ring k) /\
            (cbd_ann_fin_elt k p m n)$2$1 = ring_0(adele_ring k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] ANN_FINITE_TRANSLATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[IN_SING];
    SIMP_TAC[]]);;

let CBDANN5B_PLACE_ELT = prove
 (`!(k:A ring) a v.
        number_field k /\ real_infinite_places k = {} /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        v IN infinite_places k
        ==> &0 < v a /\
            arch_gl_incl_at k v
              (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (arch_gl_incl_at k v
              (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))))$1$2 =
            ring_0(adele_ring k) /\
            (arch_gl_incl_at k v
              (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))))$2$1 =
            ring_0(adele_ring k) /\
            arch_gl_incl_at k v
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv(v a)))) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (arch_gl_incl_at k v
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv(v a)))))$1$2 =
            ring_0(adele_ring k) /\
            (arch_gl_incl_at k v
              (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv(v a)))))$2$1 =
            ring_0(adele_ring k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (v:A->real) a` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `a:A`] INFINITE_PLACES_POS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] ANN_ARCH_TRANSLATION) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(Cx(inv((v:A->real) a)) = Cx(&0)) /\ ~(Cx(&1) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_INV_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ASM_SIMP_TAC[]]);;

(* A group_sum of diagonal elements is diagonal; products of plain shifts;   *)
(* a scalar times a shift times the inverse scalar times a shift.            *)

let CBDANN5B_DIAGONAL_SUM = prove
 (`!(k:A ring) (dv:K->ann5b_gl) s.
        (!v. v IN s
             ==> dv v IN group_carrier(general_linear_group(adele_ring k)) /\
                 (dv v)$1$2 = ring_0(adele_ring k) /\
                 (dv v)$2$1 = ring_0(adele_ring k))
        ==> group_sum (general_linear_group(adele_ring k)) s dv IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (group_sum (general_linear_group(adele_ring k)) s dv)$1$2 =
            ring_0(adele_ring k) /\
            (group_sum (general_linear_group(adele_ring k)) s dv)$2$1 =
            ring_0(adele_ring k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(ann5b_gl)group`;
    `{mg:ann5b_gl |
      mg IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      mg$1$2 = ring_0(adele_ring k) /\ mg$2$1 = ring_0(adele_ring k)}`;
    `s:K->bool`; `dv:K->ann5b_gl`] IN_SUBGROUP_SUM) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP_2_DIAGONAL_SUBGROUP; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let CBDANN5B_PRODUCT_SHIFT_1 = prove
 (`!(k:A ring) (dv:K->ann5b_gl) s.
        FINITE s /\
        (!v. v IN s
             ==> dv v IN group_carrier(general_linear_group(adele_ring k)) /\
                 (dv v)$1$2 = ring_0(adele_ring k) /\
                 (dv v)$2$1 = ring_0(adele_ring k))
        ==> ring_product (cbd_ann_shift_ring k) s
              (\v. cbd_ann_shift k (dv v)) =
            cbd_ann_shift k
              (group_sum (general_linear_group(adele_ring k)) s dv)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\v:K. &1`; `dv:K->ann5b_gl`; `s:K->bool`]
    CBDANN5B_PRODUCT_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[PRODUCT_EQ_1] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; ETA_AX]);;

let CBDANN5B_SCALED_SHIFT_PAIR = prove
 (`!(k:A ring) c d1 d2.
        ~(c = &0) /\
        d1 IN group_carrier(general_linear_group(adele_ring k)) /\
        d2 IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_mul (cbd_ann_shift_ring k)
              (\f y. Cx(inv c) * ring_1(cbd_ann_shift_ring k) f y)
              (ring_mul (cbd_ann_shift_ring k) (cbd_ann_shift k d1)
                 (\f y. Cx c * cbd_ann_shift k d2 f y)) =
            cbd_ann_shift k (ring_matrix_mul (adele_ring k) d2 d1)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM CBDANN5B_SHIFT_COMPOSE] THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING; FUN_EQ_THM; o_THM] THEN
  REWRITE_TAC[cbd_ann_shift] THEN
  MAP_EVERY X_GEN_TAC [`f:ann5b_fn`; `y:ann5b_gl`] THEN
  ASM_CASES_TAC
   `(y:ann5b_gl) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_1 (adele_ring k)) (y:ann5b_gl) = y`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; COMPLEX_MUL_LID]);;

(* The operators of the parts as power sums over ONE index set (the primes   *)
(* of a and the infinite places, as a sum type), and the product of the      *)
(* first translations over it, scaled by gam: the translation by d0.         *)

let CBDANN5B_PART_OP_FORM = prove
 (`!(k:A ring) a (hv:(A->bool)->num).
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      FINITE(cbd_ann_primes k a)
      ==> ?(sx:((A->bool)+(A->real))->bool) xs ys d0.
            FINITE sx /\
            CARD sx = CARD(cbd_ann_primes k a) + CARD(infinite_places k) /\
            (!w. w IN sx
                 ==> xs w IN ring_carrier(cbd_ann_shift_ring k) /\
                     ys w IN ring_carrier(cbd_ann_shift_ring k)) /\
            (!i z. z IN ring_carrier(cbd_ann_shift_ring k)
                   ==> cbd_ann_part_op k a hv i z =
                       ring_mul (cbd_ann_shift_ring k)
                         (ring_product (cbd_ann_shift_ring k) sx
                            (\w. ring_add (cbd_ann_shift_ring k)
                                   (ring_pow (cbd_ann_shift_ring k)
                                      (xs w) i)
                                   (ring_pow (cbd_ann_shift_ring k)
                                      (ys w) i)))
                         z) /\
            d0 =
            group_mul (general_linear_group(adele_ring k))
              (group_sum (general_linear_group(adele_ring k))
                 (cbd_ann_primes k a)
                 (\p. cbd_ann_fin_elt k p (-- &(hv p)) (&0)))
              (group_sum (general_linear_group(adele_ring k))
                 (infinite_places k)
                 (\v. arch_gl_incl_at k v
                        (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0))
                                   (Cx(&1))))) /\
            d0 IN group_carrier(general_linear_group(adele_ring k)) /\
            d0$1$2 = ring_0(adele_ring k) /\
            d0$2$1 = ring_0(adele_ring k) /\
            ring_mul (cbd_ann_shift_ring k)
              (\f y. Cx(inv(product (infinite_places k) (\v. v a))) *
                     ring_1(cbd_ann_shift_ring k) f y)
              (ring_product (cbd_ann_shift_ring k) sx xs) =
            cbd_ann_shift k d0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  MP_TAC(GEN `p:A->bool` (ISPECL [`k:A ring`; `a:A`; `p:A->bool`]
    CBDANN5B_PRIME_ELT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pe") THEN
  MP_TAC(GEN `v:A->real` (ISPECL [`k:A ring`; `a:A`; `v:A->real`]
    CBDANN5B_PLACE_ELT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ve") THEN
  MP_TAC(ISPECL
   [`\p:A->bool.
       cbd_ann_shift (k:A ring)
         (cbd_ann_fin_elt k p (-- &((hv:(A->bool)->num) p)) (&0))`;
    `\v:A->real.
       (\(psi:ann5b_fn) (y:ann5b_gl).
          Cx(v (a:A)) *
          cbd_ann_shift (k:A ring)
            (arch_gl_incl_at k v
               (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1))))
            psi y)`] SUM_FUNCTION_EXISTS) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`
   (CONJUNCTS_THEN2 (LABEL_TAC "xl") (LABEL_TAC "xr"))) THEN
  MP_TAC(ISPECL
   [`\p:A->bool.
       (\(psi:ann5b_fn) (y:ann5b_gl).
          Cx(&(CARD(ring_carrier
                     (quotient_ring
                       (adic_completion_ring (ring_of_integers (k:A ring)) p)
                       (ideal_generated
                         (adic_completion_ring (ring_of_integers k) p)
                         {@wq. ring_irreducible
                                 (adic_completion_ring
                                    (ring_of_integers k) p) wq}))))
             pow ((hv:(A->bool)->num) p)) *
          cbd_ann_shift k (cbd_ann_fin_elt k p (&0) (-- &(hv p))) psi y)`;
    `\v:A->real.
       (\(psi:ann5b_fn) (y:ann5b_gl).
          Cx(inv(v (a:A))) *
          cbd_ann_shift (k:A ring)
            (arch_gl_incl_at k v
               (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(inv(v a)))))
            psi y)`] SUM_FUNCTION_EXISTS) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`
   (CONJUNCTS_THEN2 (LABEL_TAC "yl") (LABEL_TAC "yr"))) THEN
  SUBGOAL_THEN
   `(!p. p IN cbd_ann_primes (k:A ring) a
         ==> (xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INL p) IN
             ips_operator_span (cbd_ann_shifts k) /\
             (ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INL p) IN
             ips_operator_span (cbd_ann_shifts k)) /\
    (!v. v IN infinite_places k
         ==> xs (INR v) IN ips_operator_span (cbd_ann_shifts k) /\
             ys (INR v) IN ips_operator_span (cbd_ann_shifts k))`
  (CONJUNCTS_THEN2 (LABEL_TAC "spl") (LABEL_TAC "spr")) THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    CONJ_TAC THEN
    TRY(MATCH_MP_TAC CBDANN5B_SPAN_CMUL THEN REWRITE_TAC[ETA_AX]) THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_IN_SPAN THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE INL (cbd_ann_primes (k:A ring) a) UNION
     IMAGE INR (infinite_places k):((A->bool)+(A->real))->bool`;
    `xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`;
    `ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`;
    `group_mul (general_linear_group(adele_ring (k:A ring)))
       (group_sum (general_linear_group(adele_ring k))
          (cbd_ann_primes k a)
          (\p. cbd_ann_fin_elt k p (-- &((hv:(A->bool)->num) p)) (&0)))
       (group_sum (general_linear_group(adele_ring k))
          (infinite_places k)
          (\v. arch_gl_incl_at k v
                 (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0))
                            (Cx(&1)))))`] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
      MESON_TAC[sum_DISTINCT];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[sum_INJECTIVE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:(A->bool)+(A->real)` THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE;
                CONJUNCT1(SPEC_ALL CBDANN5B_SHIFT_RING)] THEN
    DISCH_THEN(DISJ_CASES_THEN (CHOOSE_THEN
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THENL
     [USE_THEN "spl" MATCH_MP_TAC; USE_THEN "spr" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `z:ann5b_fn->ann5b_fn`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`cbd_ann_shift_ring (k:A ring)`;
      `\p:A->bool.
         ring_add (cbd_ann_shift_ring (k:A ring))
           (ring_pow (cbd_ann_shift_ring k)
              ((xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INL p)) i)
           (ring_pow (cbd_ann_shift_ring k)
              ((ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INL p)) i)`;
      `\v:A->real.
         ring_add (cbd_ann_shift_ring (k:A ring))
           (ring_pow (cbd_ann_shift_ring k)
              ((xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INR v)) i)
           (ring_pow (cbd_ann_shift_ring k)
              ((ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INR v)) i)`;
      `cbd_ann_primes (k:A ring) a`; `infinite_places (k:A ring)`;
      `\w:(A->bool)+(A->real).
         ring_add (cbd_ann_shift_ring (k:A ring))
           (ring_pow (cbd_ann_shift_ring k)
              ((xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) w) i)
           (ring_pow (cbd_ann_shift_ring k)
              ((ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) w) i)`]
     RING_PRODUCT_SUM_TYPE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[cbd_ann_part_op] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MUL_ITLIST_LIST_OF_SET o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
        MATCH_MP_TAC CBDANN5B_POWER_SUM_OPERATOR THEN
        USE_THEN "spr" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_PRODUCT]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_PRODUCT] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cbd_ann_shift_ring (k:A ring)`;
    `\p:A->bool.
       (xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INL p)`;
    `\v:A->real.
       (xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) (INR v)`;
    `cbd_ann_primes (k:A ring) a`; `infinite_places (k:A ring)`;
    `xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`]
   RING_PRODUCT_SUM_TYPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\p:A->bool.
       cbd_ann_fin_elt (k:A ring) p (-- &((hv:(A->bool)->num) p)) (&0)`;
    `cbd_ann_primes (k:A ring) a`] CBDANN5B_PRODUCT_SHIFT_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\v:A->real. v (a:A)`;
    `\v:A->real.
       arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0)) (Cx(&1)))`;
    `infinite_places (k:A ring)`] CBDANN5B_PRODUCT_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\p:A->bool.
       cbd_ann_fin_elt (k:A ring) p (-- &((hv:(A->bool)->num) p)) (&0)`;
    `cbd_ann_primes (k:A ring) a`] CBDANN5B_DIAGONAL_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\v:A->real.
       arch_gl_incl_at (k:A ring) v
         (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0)) (Cx(&1)))`;
    `infinite_places (k:A ring)`] CBDANN5B_DIAGONAL_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `dp:ann5b_gl =
    group_sum (general_linear_group(adele_ring (k:A ring)))
      (cbd_ann_primes k a)
      (\p. cbd_ann_fin_elt k p (-- &((hv:(A->bool)->num) p)) (&0))` THEN
  ABBREV_TAC
   `dv:ann5b_gl =
    group_sum (general_linear_group(adele_ring (k:A ring)))
      (infinite_places k)
      (\v. arch_gl_incl_at k v
             (ring_mat2 (Cx(inv(v (a:A)))) (Cx(&0)) (Cx(&0)) (Cx(&1))))` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `dp:ann5b_gl`; `dv:ann5b_gl`]
    GENERAL_LINEAR_GROUP_2_DIAGONAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `dp:ann5b_gl`; `dv:ann5b_gl`]
    GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CBDANN5B_SCALED_SHIFT_PAIR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 7. Functions modulo the unipotent group and the span of the shifts.       *)
(* ========================================================================= *)

(* The class of the kernels B x of cbd_annihilated_by: left invariant under  *)
(* the unipotent group, continuous, of compact support modulo it (the three  *)
(* clauses of cbd_annihilated_by for one x, word for word).                  *)

let cbd_ann_mod_unipotent = new_definition
 `cbd_ann_mod_unipotent (k:A ring) (fz:ann5b_fn) <=>
    (!t y. t IN ring_carrier(adele_ring k) /\
           y IN group_carrier(general_linear_group(adele_ring k))
           ==> fz (ring_matrix_mul (adele_ring k)
                     (ring_mat2 (ring_1(adele_ring k)) t
                                (ring_0(adele_ring k))
                                (ring_1(adele_ring k))) y) =
               fz y) /\
    continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      fz /\
    ?c. compact_in
          (general_linear_topology (adele_ring k) (adele_topology k)) c /\
        !y. y IN group_carrier(general_linear_group(adele_ring k)) /\
            ~(fz y = Cx(&0))
            ==> ?t. t IN ring_carrier(adele_ring k) /\
                    ring_matrix_mul (adele_ring k)
                      (ring_mat2 (ring_1(adele_ring k)) t
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k))) y IN c`;;

let CBDANN5B_UNIPOTENT_ELT = prove
 (`!(k:A ring) t (y:ann5b_gl).
        t IN ring_carrier(adele_ring k) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_mat2 (ring_1(adele_ring k)) t
                         (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) y IN
            group_carrier(general_linear_group(adele_ring k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1]);;

let CBDANN5B_MOD_UNIPOTENT_EQ = prove
 (`!(k:A ring) (fz:ann5b_fn) fz'.
        (!y. y IN group_carrier(general_linear_group(adele_ring k))
             ==> fz y = fz' y) /\
        cbd_ann_mod_unipotent k fz
        ==> cbd_ann_mod_unipotent k fz'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_mod_unipotent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq")
   (CONJUNCTS_THEN2 (LABEL_TAC "i1")
     (CONJUNCTS_THEN2 (LABEL_TAC "k1")
       (X_CHOOSE_THEN `c1:ann5b_gl->bool`
         (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "s1")))))) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_mat2 (ring_1(adele_ring k)) t
                   (ring_0(adele_ring k))
                   (ring_1(adele_ring k))) (y:ann5b_gl) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CBDANN5B_UNIPOTENT_ELT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "eq" (fun th -> ASM_SIMP_TAC[GSYM th]);
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `fz:ann5b_fn` THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    EXISTS_TAC `c1:ann5b_gl->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:ann5b_gl` THEN STRIP_TAC THEN
    USE_THEN "s1" MATCH_MP_TAC THEN
    REMOVE_THEN "eq" (fun th -> ASM_SIMP_TAC[th])]);;

let CBDANN5B_MOD_UNIPOTENT_ZERO = prove
 (`!k:A ring. cbd_ann_mod_unipotent k (\y. Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[cbd_ann_mod_unipotent] THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  EXISTS_TAC `{}:ann5b_gl->bool` THEN REWRITE_TAC[COMPACT_IN_EMPTY]);;

let CBDANN5B_MOD_UNIPOTENT_ADD = prove
 (`!(k:A ring) (fz:ann5b_fn) fz'.
        cbd_ann_mod_unipotent k fz /\ cbd_ann_mod_unipotent k fz'
        ==> cbd_ann_mod_unipotent k (\y. fz y + fz' y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_mod_unipotent] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "i1") (CONJUNCTS_THEN2 (LABEL_TAC "k1")
     (X_CHOOSE_THEN `c1:ann5b_gl->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "s1")))))
   (CONJUNCTS_THEN2 (LABEL_TAC "i2") (CONJUNCTS_THEN2 (LABEL_TAC "k2")
     (X_CHOOSE_THEN `c2:ann5b_gl->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "s2")))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `c1 UNION c2:ann5b_gl->bool` THEN
    ASM_SIMP_TAC[COMPACT_IN_UNION; IN_UNION] THEN
    X_GEN_TAC `y:ann5b_gl` THEN
    ASM_CASES_TAC `(fz:ann5b_fn) y = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN STRIP_TAC THEN
      REMOVE_THEN "s2" (MP_TAC o SPEC `y:ann5b_gl`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      STRIP_TAC THEN REMOVE_THEN "s1" (MP_TAC o SPEC `y:ann5b_gl`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let CBDANN5B_MOD_UNIPOTENT_CMUL = prove
 (`!(k:A ring) (fz:ann5b_fn) c.
        cbd_ann_mod_unipotent k fz
        ==> cbd_ann_mod_unipotent k (\y. c * fz y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_mod_unipotent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i1")
   (CONJUNCTS_THEN2 (LABEL_TAC "k1")
     (X_CHOOSE_THEN `c1:ann5b_gl->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "s1"))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `c1:ann5b_gl->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:ann5b_gl` THEN
    ASM_CASES_TAC `(fz:ann5b_fn) y = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN STRIP_TAC THEN
    REMOVE_THEN "s1" (MP_TAC o SPEC `y:ann5b_gl`) THEN ASM_REWRITE_TAC[]]);;

(* cbd_annihilated_by from a kernel in the class, in terms of the horocycle  *)
(* kernel.                                                                   *)

let CBDANN5B_ANNIHILATED_BY = prove
 (`!(k:A ring) a (f:ann5b_fn) bk.
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_ann_mod_unipotent k (bk x)) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN group_carrier(general_linear_group(adele_ring k))
               ==> cbd_horocycle k f x y =
                   bk x (ring_matrix_mul (adele_ring k)
                           (ring_matrix_map (adele_map k)
                              (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                           y) -
                   bk x y)
        ==> cbd_annihilated_by k a f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_annihilated_by; cbd_horocycle] THEN
  REWRITE_TAC[cbd_ann_mod_unipotent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kf") (LABEL_TAC "fm")))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `bk:ann5b_gl->ann5b_fn` THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "kf" (MP_TAC o SPEC `x:ann5b_gl`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    REMOVE_THEN "kf" (MP_TAC o SPEC `x:ann5b_gl`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "fm" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The principal diagonal element diag(a,1) of cbd_annihilated_by: it is a   *)
(* diagonal element of GL2 of the adeles, its diagonal entries have idele    *)
(* norm 1, and multiplying by it does not change the norm of the             *)
(* determinant.                                                              *)

let CBDANN5B_PRINCIPAL_ELT = prove
 (`!(k:A ring) a.
        number_field k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> ring_matrix_map (adele_map k)
              (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            (ring_matrix_map (adele_map k)
              (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))$1$2 =
            ring_0(adele_ring k) /\
            (ring_matrix_map (adele_map k)
              (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))$2$1 =
            ring_0(adele_ring k) /\
            idele_norm k
             ((ring_matrix_map (adele_map k)
                (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))$1$1) = &1 /\
            idele_norm k
             ((ring_matrix_map (adele_map k)
                (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))$2$2) = &1 /\
            (!y. y IN group_carrier(general_linear_group(adele_ring k))
                 ==> idele_norm k
                       (ring_matrix_det (adele_ring k)
                         (ring_matrix_mul (adele_ring k)
                            (ring_matrix_map (adele_map k)
                               (ring_mat2 a (ring_0 k) (ring_0 k)
                                          (ring_1 k)))
                            y)) =
                     idele_norm k (ring_matrix_det (adele_ring k) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_norm k (ring_1(adele_ring (k:A ring))) = &1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map (k:A ring) a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_norm k (adele_map (k:A ring) a) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `adele_map (k:A ring) a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[RING_MATRIX_MAP_MAT2;
    MATCH_MP RING_HOMOMORPHISM_0 th; MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                  RING_UNIT_1; RING_0] THEN
  X_GEN_TAC `y:ann5b_gl` THEN
  REWRITE_TAC[CONJUNCT1 GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MAT2; RING_0; RING_1;
               RING_MATRIX_DET_MAT2_DIAGONAL; RING_MUL_RID;
               IDELE_NORM_MUL; REAL_MUL_LID]);;

(* Diagonal elements commute past each other in front of any element.        *)

let CBDANN5B_DIAGONAL_SWAP = prove
 (`!(k:A ring) (d:ann5b_gl) e y.
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        d$1$2 = ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k) /\
        e IN group_carrier(general_linear_group(adele_ring k)) /\
        e$1$2 = ring_0(adele_ring k) /\ e$2$1 = ring_0(adele_ring k) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k) d
              (ring_matrix_mul (adele_ring k) e y) =
            ring_matrix_mul (adele_ring k) e
              (ring_matrix_mul (adele_ring k) d y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC GROUP_MUL_SWAP_LEFT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5B_DIAGONAL_INV_SWAP = prove
 (`!(k:A ring) (d:ann5b_gl) e y.
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        d$1$2 = ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k) /\
        e IN group_carrier(general_linear_group(adele_ring k)) /\
        e$1$2 = ring_0(adele_ring k) /\ e$2$1 = ring_0(adele_ring k) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring k)) e)
              (ring_matrix_mul (adele_ring k) d y) =
            ring_matrix_mul (adele_ring k) d
              (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k)) e) y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC GROUP_MUL_SWAP_LEFT THEN ASM_SIMP_TAC[GROUP_INV] THEN
  MATCH_MP_TAC GROUP_COMMUTES_INV THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_DIAGONAL_COMMUTE THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5B_MUL_INV_CANCEL = prove
 (`!(k:A ring) (e:ann5b_gl) y.
        e IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (group_inv (general_linear_group(adele_ring k)) e) y IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_mul (adele_ring k) e
              (ring_matrix_mul (adele_ring k)
                 (group_inv (general_linear_group(adele_ring k)) e) y) = y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
               GROUP_MUL_LID]);;

(* The horocycle kernel of a continuous function of compact support, and    *)
(* its translates by diagonal elements, are in the class (the statements     *)
(* ANN_HOROCYCLE_INVARIANT, _CONTINUOUS and _DIAGONAL of cbd_ann_kernel.ml). *)

let CBDANN5B_HOROCYCLE_MOD_UNIPOTENT = prove
 (`!(k:A ring) (f:ann5b_fn) x.
      number_field k /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
      x IN group_carrier(general_linear_group(adele_ring k))
      ==> cbd_ann_mod_unipotent k (cbd_horocycle k f x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[cbd_ann_mod_unipotent] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL [v "k"; v "f"; v "x"; v "y"; v "t"]
        ANN_HOROCYCLE_INVARIANT)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL [v "k"; v "f"; v "x"] ANN_HOROCYCLE_CONTINUOUS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]]);;

let CBDANN5B_SHIFT_HOROCYCLE_MOD_UNIPOTENT = prove
 (`!(k:A ring) (f:ann5b_fn) x d.
      number_field k /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
      x IN group_carrier(general_linear_group(adele_ring k)) /\
      d IN group_carrier(general_linear_group(adele_ring k)) /\
      d$1$2 = ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k)
      ==> cbd_ann_mod_unipotent k
            (cbd_ann_shift k d (cbd_horocycle k f x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC CBDANN5B_MOD_UNIPOTENT_EQ THEN
  EXISTS_TAC
   `\y:ann5b_gl. cbd_horocycle (k:A ring) f x
                   (ring_matrix_mul (adele_ring k) d y)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cbd_ann_shift] THEN SIMP_TAC[];
    REWRITE_TAC[cbd_ann_mod_unipotent] THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL [v "k"; v "f"; v "x"; v "d"]
        ANN_HOROCYCLE_DIAGONAL)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]]);;

(* The conjuncts of a hypothesis but the last as assumptions; the last one   *)
(* goes to the theorem tactic.                                               *)

let rec cbdann5b_hyps_then (ttac:thm_tactic) : thm_tactic =
  fun th ->
    if is_conj(concl th)
    then CONJUNCTS_THEN2 ASSUME_TAC (cbdann5b_hyps_then ttac) th
    else ttac th;;

(* P1: every member t of the span applied to the horocycle kernel of f at x  *)
(* is in the class.                                                          *)

let CBDANN5B_SPAN_MOD_UNIPOTENT = prove
 (`!(k:A ring) (f:ann5b_fn) t.
      number_field k /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
      t IN ips_operator_span (cbd_ann_shifts k)
      ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
              ==> cbd_ann_mod_unipotent k (t (cbd_horocycle k f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  SPEC_TAC(`t:ann5b_fn->ann5b_fn`,`t:ann5b_fn->ann5b_fn`) THEN
  MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:ann5b_fn->ann5b_fn` THEN
    REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:ann5b_gl`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN5B_SHIFT_HOROCYCLE_MOD_UNIPOTENT THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CBDANN5B_MOD_UNIPOTENT_ZERO];
    MAP_EVERY X_GEN_TAC
     [`t:ann5b_fn->ann5b_fn`; `u:ann5b_fn->ann5b_fn`] THEN
    STRIP_TAC THEN X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(t:ann5b_fn->ann5b_fn) (cbd_horocycle (k:A ring) f x)`;
      `(u:ann5b_fn->ann5b_fn) (cbd_horocycle (k:A ring) f x)`]
     CBDANN5B_MOD_UNIPOTENT_ADD) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:complex`; `t:ann5b_fn->ann5b_fn`] THEN
    DISCH_TAC THEN X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `(t:ann5b_fn->ann5b_fn) (cbd_horocycle (k:A ring) f x)`;
      `c:complex`] CBDANN5B_MOD_UNIPOTENT_CMUL) THEN
    ASM_SIMP_TAC[]]);;

(* P2: an invariance of the kernel under the translation by d0 dg, for two   *)
(* diagonal elements, passes to every member of the span.                    *)

let CBDANN5B_SPAN_PRINCIPAL = prove
 (`!(k:A ring) (f:ann5b_fn) (d0:ann5b_gl) dg t.
      d0 IN group_carrier(general_linear_group(adele_ring k)) /\
      d0$1$2 = ring_0(adele_ring k) /\ d0$2$1 = ring_0(adele_ring k) /\
      dg IN group_carrier(general_linear_group(adele_ring k)) /\
      dg$1$2 = ring_0(adele_ring k) /\ dg$2$1 = ring_0(adele_ring k) /\
      (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_horocycle k f x
                   (ring_matrix_mul (adele_ring k) d0
                      (ring_matrix_mul (adele_ring k) dg y)) =
                 cbd_horocycle k f x y) /\
      t IN ips_operator_span (cbd_ann_shifts k)
      ==> !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN group_carrier(general_linear_group(adele_ring k))
                ==> t (cbd_horocycle k f x)
                      (ring_matrix_mul (adele_ring k) d0
                         (ring_matrix_mul (adele_ring k) dg y)) =
                    t (cbd_horocycle k f x) y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(cbdann5b_hyps_then MP_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "e1" o check (is_forall o concl)) THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  SPEC_TAC(`t:ann5b_fn->ann5b_fn`,`t:ann5b_fn->ann5b_fn`) THEN
  MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:ann5b_fn->ann5b_fn` THEN
    REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:ann5b_gl`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
    REWRITE_TAC[cbd_ann_shift] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (d:ann5b_gl)
        (ring_matrix_mul (adele_ring k) (d0:ann5b_gl)
           (ring_matrix_mul (adele_ring k) (dg:ann5b_gl) (y:ann5b_gl))) =
      ring_matrix_mul (adele_ring k) d0
        (ring_matrix_mul (adele_ring k) dg
           (ring_matrix_mul (adele_ring k) d y))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_matrix_mul (adele_ring (k:A ring)) (d0:ann5b_gl)
          (ring_matrix_mul (adele_ring k) (d:ann5b_gl)
             (ring_matrix_mul (adele_ring k) (dg:ann5b_gl)
                (y:ann5b_gl)))` THEN
      CONJ_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
      MATCH_MP_TAC CBDANN5B_DIAGONAL_SWAP THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP];
      USE_THEN "e1" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]];
    REWRITE_TAC[];
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* P3: a translation of the first variable by the diagonal element dg is     *)
(* the inverse translation of the second one, for every member of the span.  *)

let CBDANN5B_SPAN_LEFT_PRINCIPAL = prove
 (`!(k:A ring) (f:ann5b_fn) (dg:ann5b_gl) t.
      dg IN group_carrier(general_linear_group(adele_ring k)) /\
      dg$1$2 = ring_0(adele_ring k) /\ dg$2$1 = ring_0(adele_ring k) /\
      (!x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
             z IN group_carrier(general_linear_group(adele_ring k))
             ==> cbd_horocycle k f (ring_matrix_mul (adele_ring k) dg x) z =
                 cbd_horocycle k f x
                   (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k)) dg)
                      z)) /\
      t IN ips_operator_span (cbd_ann_shifts k)
      ==> !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                y IN group_carrier(general_linear_group(adele_ring k))
                ==> t (cbd_horocycle k f
                         (ring_matrix_mul (adele_ring k) dg y)) x =
                    t (cbd_horocycle k f y)
                      (ring_matrix_mul (adele_ring k)
                         (group_inv (general_linear_group(adele_ring k)) dg)
                         x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(cbdann5b_hyps_then MP_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "hl" o check (is_forall o concl)) THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  SPEC_TAC(`t:ann5b_fn->ann5b_fn`,`t:ann5b_fn->ann5b_fn`) THEN
  MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:ann5b_fn->ann5b_fn` THEN
    REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:ann5b_gl`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (group_inv (general_linear_group(adele_ring k)) dg)
        (x:ann5b_gl) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_mul (adele_ring k) (d:ann5b_gl) x IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP; GROUP_INV];
      ALL_TAC] THEN
    REWRITE_TAC[cbd_ann_shift] THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "hl" (MP_TAC o SPECL
     [`y:ann5b_gl`;
      `ring_matrix_mul (adele_ring (k:A ring)) (d:ann5b_gl)
         (x:ann5b_gl)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDANN5B_DIAGONAL_INV_SWAP THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[];
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* P4, for the flat: the transposed conjugate kernels with the weights of    *)
(* the determinants are in the class, for every member of the span.          *)

let CBDANN5B_WEIGHT_CNJ = prove
 (`(!a b z w. a * b * cnj(z + w) = a * b * cnj z + a * b * cnj w) /\
   (!a b c z. a * b * cnj(c * z) = cnj c * a * b * cnj z) /\
   (!a b. a * b * cnj(Cx(&0)) = Cx(&0))`,
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX] THEN CONV_TAC COMPLEX_RING);;

let CBDANN5B_WEIGHT_UNIT = prove
 (`!(k:A ring) md (z:ann5b_gl).
        number_field k /\
        z IN group_carrier(general_linear_group(adele_ring k))
        ==> Cx(idele_norm k (ring_matrix_det (adele_ring k) z)
               rpow (--md)) *
            Cx(idele_norm k (ring_matrix_det (adele_ring k) z) rpow md) =
            Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT1 GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; RPOW_NEG; CX_INJ] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC IDELE_NORM_POS THEN
  ASM_REWRITE_TAC[]);;

let CBDANN5B_SPAN_FLAT_MOD_UNIPOTENT = prove
 (`!(k:A ring) md (f:ann5b_fn) t.
      number_field k /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
      continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        (spectrum_flat k md f) /\
      (?cpt. compact_in
               (general_linear_topology (adele_ring k) (adele_topology k))
               cpt /\
             !pt. ~(pt IN cpt) ==> spectrum_flat k md f pt = Cx(&0)) /\
      t IN ips_operator_span (cbd_ann_shifts k)
      ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
              ==> cbd_ann_mod_unipotent k
                    (\y. Cx(idele_norm k (ring_matrix_det (adele_ring k) x)
                            rpow md) *
                         Cx(idele_norm k (ring_matrix_det (adele_ring k) y)
                            rpow (--md)) *
                         cnj(t (cbd_horocycle k f y) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(cbdann5b_hyps_then MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  SPEC_TAC(`t:ann5b_fn->ann5b_fn`,`t:ann5b_fn->ann5b_fn`) THEN
  MATCH_MP_TAC ips_operator_span_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:ann5b_fn->ann5b_fn` THEN
    REWRITE_TAC[cbd_ann_shifts; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:ann5b_gl`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (d:ann5b_gl) x IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC CBDANN5B_MOD_UNIPOTENT_EQ THEN
    EXISTS_TAC
     `\y:ann5b_gl.
        (Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x)
            rpow md) *
         Cx(idele_norm k
              (ring_matrix_det (adele_ring k)
                 (ring_matrix_mul (adele_ring k) (d:ann5b_gl) x))
            rpow (--md))) *
        cbd_horocycle k (spectrum_flat k md f)
          (ring_matrix_mul (adele_ring k) d x) y` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:ann5b_gl` THEN DISCH_TAC THEN
      REWRITE_TAC[cbd_ann_shift] THEN ASM_REWRITE_TAC[] THEN
      W(fun gl -> let v = cbdann5_fv gl in
        MP_TAC(ISPECL
         [v "k"; v "md"; v "f";
          `ring_matrix_mul (adele_ring (k:A ring)) (d:ann5b_gl)
             (x:ann5b_gl)`; v "y"]
         ANN_HOROCYCLE_FLAT)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `md:real`;
        `ring_matrix_mul (adele_ring (k:A ring)) (d:ann5b_gl)
           (x:ann5b_gl)`]
       CBDANN5B_WEIGHT_UNIT) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC CBDANN5B_MOD_UNIPOTENT_CMUL THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CBDANN5B_HOROCYCLE_MOD_UNIPOTENT THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[CBDANN5B_WEIGHT_CNJ; CBDANN5B_MOD_UNIPOTENT_ZERO];
    MAP_EVERY X_GEN_TAC
     [`t:ann5b_fn->ann5b_fn`; `u:ann5b_fn->ann5b_fn`] THEN
    STRIP_TAC THEN X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    REWRITE_TAC[CBDANN5B_WEIGHT_CNJ] THEN
    MATCH_MP_TAC CBDANN5B_MOD_UNIPOTENT_ADD THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:complex`; `t:ann5b_fn->ann5b_fn`] THEN
    DISCH_TAC THEN X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    REWRITE_TAC[CBDANN5B_WEIGHT_CNJ] THEN
    MATCH_MP_TAC CBDANN5B_MOD_UNIPOTENT_CMUL THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 8. The companion of an annihilated function is annihilated.               *)
(* ========================================================================= *)

let CBDANN5B_SHIFT_RING_SUB = prove
 (`!k:A ring.
        ring_sub (cbd_ann_shift_ring k) = (\t u f a. t f a - u f a)`,
  GEN_TAC THEN REWRITE_TAC[cbd_ann_shift_ring] THEN
  MATCH_MP_TAC IPS_OPERATOR_RING_SUB THEN
  REWRITE_TAC[CBDANN5B_SHIFT_MONOID]);;

let CBDANN5B_MUL_LID = prove
 (`!(k:A ring) (y:ann5b_gl).
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_1 (adele_ring k)) y = y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
              GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID]);;

(* The element of the translation under which the kernel of the companion    *)
(* telescopes: the inverse first translations at the primes of a and at the  *)
(* infinite places (the element of the statement ANN_HOROCYCLE_PRINCIPAL).   *)

let cbd_ann_shift_elt = new_definition
 `(cbd_ann_shift_elt (k:A ring) (a:A):ann5b_gl) =
    group_mul (general_linear_group(adele_ring k))
      (group_sum (general_linear_group(adele_ring k))
         (cbd_ann_primes k a)
         (\p. cbd_ann_fin_elt k p
                (-- &(num_of_int(dedekind_valuation
                                   (ring_of_integers k,k) I p a)))
                (&0)))
      (group_sum (general_linear_group(adele_ring k))
         (infinite_places k)
         (\v. arch_gl_incl_at k v
                (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0)) (Cx(&1)))))`;;

let CBDANN5B_HOROCYCLE_PRINCIPAL = prove
 (`!(k:A ring) a ul s mi s1 (f:ann5b_fn) fa fq fs x y.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
      (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      is_unit_factorization k s1 f fa fq fs /\
      fa IN cbd_arch_accepted k /\
      x IN group_carrier(general_linear_group(adele_ring k)) /\
      y IN group_carrier(general_linear_group(adele_ring k))
      ==> cbd_horocycle k f x
            (ring_matrix_mul (adele_ring k) (cbd_ann_shift_elt k a)
               (ring_matrix_mul (adele_ring k)
                  (ring_matrix_map (adele_map k)
                     (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                  y)) =
          cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[cbd_ann_shift_elt; cbd_ann_fin_elt] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "ul"; v "s"; v "mi"; v "s1"; v "f"; v "fa"; v "fq";
      v "fs"; v "x"; v "y"] ANN_HOROCYCLE_PRINCIPAL)) THEN
  ASM_REWRITE_TAC[]);;

(* The kernel of the companion telescopes: it is cof(H x)(y) minus           *)
(* cof(H x)(d0 y) for an operator cof of the span (the product of the        *)
(* factors of the nonempty subsets) and the element d0.                      *)

let CBDANN5B_COMPANION_FACTOR = prove
 (`!(k:A ring) a ul s s1 (f:ann5b_fn) fa fq fs fj f'.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
      cbd_level k s ul /\ (!p. p IN s ==> ~(a IN p)) /\
      cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
      cbd_companion_terms k a (cbd_comp_card k a) (cbd_comp_fin k a)
        (cbd_comp_arch k a) s1 fa fq fs f fj f'
      ==> cbd_ann_shift_elt k a IN
          group_carrier(general_linear_group(adele_ring k)) /\
          (cbd_ann_shift_elt k a)$1$2 = ring_0(adele_ring k) /\
          (cbd_ann_shift_elt k a)$2$1 = ring_0(adele_ring k) /\
          ?cof. cof IN ips_operator_span (cbd_ann_shifts k) /\
                !x y. x IN group_carrier
                             (general_linear_group(adele_ring k)) /\
                      y IN group_carrier
                             (general_linear_group(adele_ring k))
                      ==> cbd_horocycle k f' x y =
                          cof (cbd_horocycle k f x) y -
                          cof (cbd_horocycle k f x)
                            (ring_matrix_mul (adele_ring k)
                               (cbd_ann_shift_elt k a) y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "c") THEN
  SUBGOAL_THEN `FINITE(cbd_ann_primes (k:A ring) a)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    CONJ_TAC THENL
     [USE_THEN "c7" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [cbd_pure_test_fn]);
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
      USE_THEN "c8" (MP_TAC o SPEC `p:A->bool` o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `a:A`;
    `\p:A->bool. num_of_int(dedekind_valuation
                   (ring_of_integers (k:A ring),k) I p (a:A))`]
   CBDANN5B_PART_OP_FORM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM cbd_ann_shift_elt] THEN
  DISCH_THEN(X_CHOOSE_THEN `sx:((A->bool)+(A->real))->bool`
   (X_CHOOSE_THEN `xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`
     (X_CHOOSE_THEN `ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`
       (X_CHOOSE_THEN `d0:ann5b_gl` (cbdann5_label "p"))))) THEN
  REMOVE_THEN "p5" SUBST_ALL_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `a:A`;
    `inv(product (infinite_places (k:A ring)) (\v. v (a:A)))`;
    `\i:num.
       ring_product (cbd_ann_shift_ring (k:A ring))
         (sx:((A->bool)+(A->real))->bool)
         (\w. ring_add (cbd_ann_shift_ring k)
                (ring_pow (cbd_ann_shift_ring k)
                   ((xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) w) i)
                (ring_pow (cbd_ann_shift_ring k)
                   ((ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn) w) i))`;
    `\(i:num) (z:ann5b_fn->ann5b_fn).
       cbd_ann_part_op (k:A ring) a
         (\p. num_of_int(dedekind_valuation (ring_of_integers k,k) I p a))
         i z`] CBDANN5B_SUM_FORM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_PRODUCT]; DISCH_THEN(LABEL_TAC "sf")] THEN
  MP_TAC(ISPECL
   [`cbd_ann_shift_ring (k:A ring)`;
    `sx:((A->bool)+(A->real))->bool`;
    `xs:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`;
    `ys:((A->bool)+(A->real))->ann5b_fn->ann5b_fn`;
    `\(f:ann5b_fn) (y:ann5b_gl).
        Cx(inv(product (infinite_places (k:A ring)) (\v. v (a:A)))) *
        ring_1(cbd_ann_shift_ring k) f y`]
   RING_ORBIT_NORM_COMPOSITIONS_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CBDANN5B_SCALAR_IN_RING] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[cbd_ann_shift_ring] THEN
    MATCH_MP_TAC IPS_OPERATOR_RING_UNIT_OF_NUM THEN
    REWRITE_TAC[CBDANN5B_SHIFT_MONOID] THEN
    UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "p9" (fun p9 -> USE_THEN "p2" (fun p2 ->
    DISCH_THEN(X_CHOOSE_THEN `cof:ann5b_fn->ann5b_fn`
     (CONJUNCTS_THEN2 (LABEL_TAC "cof")
       (LABEL_TAC "on" o REWRITE_RULE[p9; p2]))))) THEN
  REMOVE_THEN "on" (fun on -> REMOVE_THEN "sf" (fun sf ->
    LABEL_TAC "op" (TRANS sf on))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `cof:ann5b_fn->ann5b_fn` THEN
  CONJ_TAC THENL
   [USE_THEN "cof" MP_TAC THEN REWRITE_TAC[CBDANN5B_SHIFT_RING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "ul"; v "s"; v "s1"; v "f"; v "fa"; v "fq"; v "fs";
      v "fj"; v "f'";
      `\p:A->bool. num_of_int(dedekind_valuation
                     (ring_of_integers (k:A ring),k) I p (a:A))`]
     CBDANN5B_COMPANION_KERNEL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`x:ann5b_gl`; `y:ann5b_gl`])] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "op" (SUBST1_TAC o BETA_RULE o C AP_THM `y:ann5b_gl` o
    C AP_THM `cbd_horocycle (k:A ring) f x`) THEN
  REWRITE_TAC[CBDANN5B_SHIFT_RING_SUB; CBDANN5B_SHIFT_RING; o_THM] THEN
  REWRITE_TAC[cbd_ann_shift] THEN ASM_SIMP_TAC[CBDANN5B_MUL_LID]);;

let CBDANN5B_SHIFT_COMPOSE_IN_SPAN = prove
 (`!(k:A ring) (d:ann5b_gl) t.
        d IN group_carrier(general_linear_group(adele_ring k)) /\
        d$1$2 = ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k) /\
        t IN ips_operator_span (cbd_ann_shifts k)
        ==> cbd_ann_shift k d o t IN ips_operator_span (cbd_ann_shifts k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IPS_OPERATOR_SPAN_COMPOSE THEN
  EXISTS_TAC `cbd_ann_shift (k:A ring) (ring_matrix_1 (adele_ring k))` THEN
  ASM_SIMP_TAC[CBDANN5B_SHIFT_MONOID; CBDANN5B_SHIFT_IN_SPAN]);;

(* THE THEOREM (C1 of the interface of FLT/cbd_ann_companion.ml). With       *)
(* H the horocycle kernel of f: the kernel of the companion f' is cof(H      *)
(* x)(y) minus                                                               *)
(* cof(H x)(d0 y); B x = (shift d0 o cof)(H x) is in the class and, by the   *)
(* invariance of H x under d0 diag(a,1) (ANN_HOROCYCLE_PRINCIPAL), B x at    *)
(* diag(a,1) y is cof(H x)(y). For the flat the kernel is the transposed     *)
(* conjugate one with the weights of the determinants, and                   *)
(* B' x y = -(W(x,y) cnj(cof(H y) x)).                                       *)

let ANN_COMP_ANNIHILATED = prove
 (`!(k:A ring) a.
      number_field k /\ real_infinite_places k = {} /\
      a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k)
      ==> (!ul s mi md s1 f f'.
              cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
              (!p. p IN s ==> ~(a IN p)) /\
              cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
              cbd_companion k a s1 f f'
              ==> cbd_annihilated k a md f')`,
  REPEAT GEN_TAC THEN DISCH_THEN(cbdann5_label "h") THEN
  MAP_EVERY X_GEN_TAC
   [`ul:ann5b_gl->bool`; `s:(A->bool)->bool`; `mi:A->bool`; `md:real`;
    `s1:(A->bool)->bool`; `f:ann5b_fn`; `f':ann5b_fn`] THEN
  DISCH_THEN(cbdann5_label "c") THEN
  USE_THEN "c5" (MP_TAC o REWRITE_RULE[cbd_companion; cbd_companion_from]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:((A->complex)->complex)^2^2->complex`
   (X_CHOOSE_THEN `fq:ann5b_ff`
     (X_CHOOSE_THEN
       `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
       (X_CHOOSE_THEN `fj:num->ann5b_fn` (LABEL_TAC "ct"))))) THEN
  USE_THEN "ct" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [cbd_companion_terms] th) in
    LABEL_TAC "u1" (el 0 cs) THEN LABEL_TAC "u2" (el 1 cs)) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` (LABEL_TAC "ak") THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "h3" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "c4" (fun th ->
    let cc = MATCH_MP CBDANN5_PURE_CC th in
    LABEL_TAC "cc1" (CONJUNCT1 cc) THEN LABEL_TAC "cc2" (CONJUNCT2 cc)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `ul:ann5b_gl->bool`;
    `s1:(A->bool)->bool`; `md:real`; `f:ann5b_fn`] CBDANN5B_FLAT_PURE_CC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc1") (LABEL_TAC "fc2")) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "ul"; v "s"; v "mi"; v "s1"; v "f"; v "fa"; v "fq";
      v "fs"; v "fj"; v "f'"] CBDANN5B_COMPANION_TEST_FN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tf")] THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; `cbd_ktypes (k:A ring)`; v "ul"; v "s1"; v "f'"]
     STF_TEST_FN_CONTINUOUS_COMPACT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gc1") (LABEL_TAC "gc2")) THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL
     [v "k"; v "a"; v "ul"; v "s"; v "s1"; v "f"; v "fa"; v "fq"; v "fs";
      v "fj"; v "f'"] CBDANN5B_COMPANION_FACTOR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1")
   (CONJUNCTS_THEN2 (LABEL_TAC "d2") (CONJUNCTS_THEN2 (LABEL_TAC "d3")
     (X_CHOOSE_THEN `cof:ann5b_fn->ann5b_fn`
       (CONJUNCTS_THEN2 (LABEL_TAC "cof") (LABEL_TAC "kf")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] CBDANN5B_PRINCIPAL_ELT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `dg:ann5b_gl =
    ring_matrix_map (adele_map (k:A ring))
      (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k))` THEN
  DISCH_THEN(cbdann5_label "g") THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
          y IN group_carrier(general_linear_group(adele_ring k))
          ==> cbd_horocycle k (f:ann5b_fn) x
                (ring_matrix_mul (adele_ring k) (cbd_ann_shift_elt k a)
                   (ring_matrix_mul (adele_ring k) dg y)) =
              cbd_horocycle k f x y`
  (LABEL_TAC "e1") THENL
   [REPEAT STRIP_TAC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL
       [v "k"; v "a"; v "ul"; v "s"; v "mi"; v "s1"; v "f"; v "fa";
        v "fq"; v "fs"; v "x"; v "y"] CBDANN5B_HOROCYCLE_PRINCIPAL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
          z IN group_carrier(general_linear_group(adele_ring k))
          ==> cbd_horocycle k (f:ann5b_fn)
                (ring_matrix_mul (adele_ring k) dg x) z =
              cbd_horocycle k f x
                (ring_matrix_mul (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) dg) z)`
  (LABEL_TAC "hl") THENL
   [REPEAT STRIP_TAC THEN
    W(fun gl -> let v = cbdann5_fv gl in
      MP_TAC(ISPECL [v "k"; v "f"; v "x"; v "z"; v "dg"]
        ANN_HOROCYCLE_DIAGONAL_LEFT)) THEN
    ASM_REWRITE_TAC[REAL_DIV_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_annihilated] THEN CONJ_TAC THEN
  MATCH_MP_TAC CBDANN5B_ANNIHILATED_BY THENL
   [EXISTS_TAC
     `\x:ann5b_gl.
        (cbd_ann_shift (k:A ring) (cbd_ann_shift_elt k a) o
         (cof:ann5b_fn->ann5b_fn)) (cbd_horocycle k f x)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `f:ann5b_fn`;
        `cbd_ann_shift (k:A ring) (cbd_ann_shift_elt k a) o
         (cof:ann5b_fn->ann5b_fn)`] CBDANN5B_SPAN_MOD_UNIPOTENT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CBDANN5B_SHIFT_COMPOSE_IN_SPAN THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring)) (dg:ann5b_gl) y IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    REWRITE_TAC[o_THM; cbd_ann_shift] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:ann5b_fn`; `cbd_ann_shift_elt (k:A ring) a`;
      `dg:ann5b_gl`; `cof:ann5b_fn->ann5b_fn`] CBDANN5B_SPAN_PRINCIPAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`x:ann5b_gl`; `y:ann5b_gl`])] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "kf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(x:ann5b_gl) (y:ann5b_gl).
      --Cx(&1) *
      Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x) rpow md) *
      Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow (--md)) *
      cnj((cof:ann5b_fn->ann5b_fn) (cbd_horocycle k f y) x)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:ann5b_gl` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDANN5B_MOD_UNIPOTENT_CMUL THEN
    MP_TAC(ISPECL
     [`k:A ring`; `md:real`; `f:ann5b_fn`; `cof:ann5b_fn->ann5b_fn`]
     CBDANN5B_SPAN_FLAT_MOD_UNIPOTENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:ann5b_gl`; `y:ann5b_gl`] THEN STRIP_TAC THEN
  W(fun gl -> let v = cbdann5_fv gl in
    MP_TAC(ISPECL [v "k"; v "md"; v "f'"; v "x"; v "y"]
      ANN_HOROCYCLE_FLAT)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "kf" (MP_TAC o SPECL [`y:ann5b_gl`; `x:ann5b_gl`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "g6" (MP_TAC o SPEC `y:ann5b_gl`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:ann5b_fn`; `dg:ann5b_gl`; `cof:ann5b_fn->ann5b_fn`]
   CBDANN5B_SPAN_LEFT_PRINCIPAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`x:ann5b_gl`; `y:ann5b_gl`])] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(cof:ann5b_fn->ann5b_fn) (cbd_horocycle (k:A ring) f y)
      (ring_matrix_mul (adele_ring k)
         (group_inv (general_linear_group(adele_ring k)) dg) x) =
    cof (cbd_horocycle k f y)
      (ring_matrix_mul (adele_ring k) (cbd_ann_shift_elt k a) x)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `dg:ann5b_gl`; `x:ann5b_gl`]
      CBDANN5B_MUL_INV_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:ann5b_fn`; `cbd_ann_shift_elt (k:A ring) a`;
      `dg:ann5b_gl`; `cof:ann5b_fn->ann5b_fn`] CBDANN5B_SPAN_PRINCIPAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`y:ann5b_gl`;
      `ring_matrix_mul (adele_ring (k:A ring))
         (group_inv (general_linear_group(adele_ring k)) dg)
         (x:ann5b_gl)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[CNJ_SUB] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type        *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ann5b_gl";;
remove_type_abbrev "ann5b_fn";;
remove_type_abbrev "ann5b_ff";;
the_interface := cbd_ann_companion_kernel_saved_interface;;
type_invention_error := cbd_ann_companion_kernel_saved_tie;;
