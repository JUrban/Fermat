(* ========================================================================= *)
(* Conductor exponents of local multiplicative characters and the level of   *)
(* local additive characters, for an abstract local field (k, nv, p0): nv    *)
(* the absolute value on k and p0 a uniformizer, 0 < nv p0 < 1, and for the  *)
(* completion K_p of a number field K at a prime p.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 19 theorems of this file is kept.    *)

needs "FLT/tatelocal_psi.ml";;

(* The level of an additive character psi: the greatest n with psi = 1 on    *)
(* the ball nv x <= inv(nv p0) zpow n.                                       *)

let additive_character_level = new_definition
 `additive_character_level (k:A ring,nv:A->real,p0:A) (psi:A->complex) =
     @n:int. (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
                  ==> psi x = Cx(&1)) /\
             (!m. (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow m
                       ==> psi x = Cx(&1))
                  ==> m <= n)`;;

(* C3: a nontrivial additive character that is 1 on some ball is 1 on the    *)
(* ball of its level and not 1 on the next larger ball.                      *)

let ADDITIVE_CHARACTER_LEVEL_TRIVIAL_AND_NONTRIVIAL =
  let TC_INTMAX = prove
   (`!P:int->bool. (?n. P n) /\ (?N. !m. P m ==> m < N)
                   ==> ?L. P L /\ !m. P m ==> m <= L`,
    GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n0:int`)
                               (X_CHOOSE_TAC `N:int`)) THEN
    MP_TAC(SPEC `\d. (P:int->bool)(n0 + &d)` num_MAX) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[INT_ADD_RID];
        EXISTS_TAC `num_of_int(abs(N - n0))` THEN X_GEN_TAC `d:num` THEN
        DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
        SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n0 + &d:int`) THEN ASM_REWRITE_TAC[] THEN
        INT_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `n0 + &d:int` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `m:int` THEN DISCH_TAC THEN ASM_CASES_TAC `m <= n0:int` THENL
       [UNDISCH_TAC `m <= n0:int` THEN INT_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int(m - n0)`) THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
                     INT_ARITH `~(m <= n0) ==> &0 <= m - n0:int`;
                     INT_ARITH `n0 + (m - n0):int = m`] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
                     INT_ARITH `~(m <= n0) ==> &0 <= m - n0:int`] THEN
        INT_ARITH_TAC]]) in
  prove
   (`!(k:A ring) (nv:A->real) p0 (psi:A->complex).
        p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
        (?n. !x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
                 ==> psi x = Cx(&1)) /\
        (?x. x IN ring_carrier k /\ ~(psi x = Cx(&1)))
        ==> (!x. x IN ring_carrier k /\
                 nv x <= inv(nv p0) zpow additive_character_level (k,nv,p0) psi
                 ==> psi x = Cx(&1)) /\
            (?x. x IN ring_carrier k /\
                 nv x <= inv(nv p0) zpow
                         (additive_character_level (k,nv,p0) psi + &1) /\
                 ~(psi x = Cx(&1)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `&1 < inv((nv:A->real) p0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INV_1_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`inv((nv:A->real) p0)`; `(nv:A->real) x0`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier k /\
         (nv:A->real) x <= inv(nv p0)
         zpow additive_character_level (k,nv,p0) psi
         ==> (psi:A->complex) x = Cx(&1)) /\
    (!m. (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow m
              ==> psi x = Cx(&1))
         ==> m <= additive_character_level (k,nv,p0) psi)`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[additive_character_level] THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPEC `\n:int. !x. x IN ring_carrier k /\
                     (nv:A->real) x <= inv(nv p0) zpow n
                     ==> (psi:A->complex) x = Cx(&1)`
            TC_INTMAX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `&N:int` THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((psi:A->complex) x0 = Cx(&1))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv((nv:A->real) p0) zpow &N` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_ZPOW_NUM; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC
        `additive_character_level (k,nv,p0) (psi:A->complex) + &1`) THEN
      REWRITE_TAC[INT_ARITH `~(l + &1 <= l:int)`] THEN MESON_TAC[]]]);;
