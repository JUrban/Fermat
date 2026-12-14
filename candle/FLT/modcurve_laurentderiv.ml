(* ========================================================================= *)
(* The formal derivative of Laurent series over a field k: the coefficient i *)
(* of laurent_deriv k z is (i +                                              *)
(* 1) c_(i+1). The Leibniz rule; the residue of g Df when f g = 1 and f has  *)
(* leading coefficient 1 at m is m; in characteristic q, for a uniformizer   *)
(* s (leading coefficient 1 at 1) and v the inverse of s^q, the residue of   *)
(* w v is the coefficient q - 1 of w when w has no negative terms.           *)
(* Over Laurent series in characteristic q (q odd), if x and y satisfy a     *)
(* Weierstrass equation, x has leading coefficient 1 at -2, y has leading    *)
(* coefficient -1 at -3 and w (2y + a1 x + a3) = Dx, then the coefficient q  *)
(* - 1 of w is the Hasse invariant.                                          *)
(* ========================================================================= *)

needs "FLT/modcurve_laurent.ml";;
needs "FLT/eclegendrevr.ml";;

(* ------------------------------------------------------------------------- *)
(* The derivative, its coefficients (LAURENT_DERIV) and the coefficients of  *)
(* t D z (LAURENT_TD, the operator t D multiplies the coefficient i by i).   *)
(* ------------------------------------------------------------------------- *)

let laurent_deriv = new_definition
 `laurent_deriv (k:A ring) z =
        laurent_of k (\i. ring_mul k (ring_of_int k (i + &1))
                                     (laurent_coeff k (i + &1) z))`;;

let LAURENT_DERIV = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> laurent_deriv k z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i (laurent_deriv k z) =
                ring_mul k (ring_of_int k (i + &1))
                           (laurent_coeff k (i + &1) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\i. ring_mul (k:A ring) (ring_of_int k (i + &1))
                  (laurent_coeff k (i + &1) z)`;
    `b - &1:int`] LAURENT_OF) THEN
  REWRITE_TAC[laurent_deriv] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `i:int` THEN BETA_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_INT; LAURENT_COEFF_IN_CARRIER];
    DISCH_TAC THEN
    SUBGOAL_THEN `laurent_coeff k (i + &1) z = ring_0 (k:A ring)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]]]);;

let LAURENT_TD = prove
 (`!(k:A ring) z.
        field k /\ z IN ring_carrier(laurent_field k)
        ==> ring_mul (laurent_field k) (ring_pow (laurent_field k) (laurent_t
          k) 1)
                     (laurent_deriv k z) IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i
                  (ring_mul (laurent_field k)
                     (ring_pow (laurent_field k) (laurent_t k) 1)
                     (laurent_deriv k z)) =
                ring_mul k (ring_of_int k i) (laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN
  ASM_SIMP_TAC[LAURENT_DERIV; RING_MUL; LAURENT_COEFF_MUL_T_POW] THEN
  DISCH_THEN(K ALL_TAC) THEN GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `(i - &1) + &1:int = i`]);;

(* ------------------------------------------------------------------------- *)
(* The Leibniz rule, via the Leibniz rule for t D (local lemma               *)
(* LAURENT_TD_MUL, the pattern of LAURENT_THETA_DERIVATION in                *)
(* FLT/modcurve_diffqexp.ml) and cancelling t.                               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_DERIV_MUL =
  let LAURENT_TD_MUL = prove
   (`!(k:A ring) x y.
          field k /\ x IN ring_carrier(laurent_field k) /\
          y IN ring_carrier(laurent_field k)
          ==> ring_mul (laurent_field k) (ring_pow (laurent_field k) (laurent_t
            k) 1)
                (laurent_deriv k (ring_mul (laurent_field k) x y)) =
              ring_add (laurent_field k)
                (ring_mul (laurent_field k) x
                   (ring_mul (laurent_field k)
                      (ring_pow (laurent_field k) (laurent_t k) 1)
                      (laurent_deriv k y)))
                (ring_mul (laurent_field k) y
                   (ring_mul (laurent_field k)
                      (ring_pow (laurent_field k) (laurent_t k) 1)
                      (laurent_deriv k x)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFF_BOUNDED) THEN
      MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFF_BOUNDED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
      DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN
      ABBREV_TAC `n = num_of_int(abs b1 + abs b2)` THEN
      SUBGOAL_THEN
       `!j. j < --(&n) ==> laurent_coeff k j x = ring_0 (k:A ring) /\
                           laurent_coeff k j y = ring_0 k`
      ASSUME_TAC THENL
       [EXPAND_TAC "n" THEN
        SIMP_TAC[INT_OF_NUM_OF_INT;
                 INT_ARITH `!a b:int. &0 <= abs a + abs b`] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
      ASM_SIMP_TAC[LAURENT_TD; RING_MUL; RING_ADD] THEN
      X_GEN_TAC `i:int` THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field k) y (ring_mul (laurent_field k) (ring_pow
         (laurent_field k) (laurent_t k) 1) (laurent_deriv k x)) =
        ring_mul (laurent_field k) (ring_mul (laurent_field (k:A ring))
          (ring_pow (laurent_field k) (laurent_t k) 1) (laurent_deriv k x)) y`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[LAURENT_TD]; ALL_TAC] THEN
      ASM_SIMP_TAC[LAURENT_COEFF_ADD; RING_MUL; LAURENT_TD] THEN
      MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
        `y:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
        LAURENT_COEFF_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
        `ring_mul (laurent_field k) (ring_pow (laurent_field k) (laurent_t k)
          1) (laurent_deriv k (y:((1->num)->A)#((1->num)->A)->bool))`; `n:num`;
        `i:int`] LAURENT_COEFF_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ring_mul (laurent_field k) (ring_pow (laurent_field k) (laurent_t k)
          1) (laurent_deriv k (x:((1->num)->A)#((1->num)->A)->bool))`;
        `y:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
        LAURENT_COEFF_MUL) THEN
      ASM_SIMP_TAC[LAURENT_TD; RING_MUL_RZERO; RING_OF_INT] THEN
      REPEAT(DISCH_THEN(K ALL_TAC)) THEN
      ASM_SIMP_TAC[GSYM RING_SUM_ADD; GSYM RING_SUM_LMUL; FINITE_INT_SEG;
                   RING_MUL; RING_OF_INT; LAURENT_COEFF_IN_CARRIER] THEN
      MP_TAC(ISPECL [`k:A ring`;
       `\a. ring_mul (k:A ring) (laurent_coeff k a
         (x:((1->num)->A)#((1->num)->A)->bool))
            (ring_mul k (ring_of_int k (i - a)) (laurent_coeff k (i - a)
              (y:((1->num)->A)#((1->num)->A)->bool)))`;
       `\a. ring_mul k (ring_mul k (ring_of_int k a) (laurent_coeff k a
         (x:((1->num)->A)#((1->num)->A)->bool)))
            (laurent_coeff (k:A ring) (i - a)
              (y:((1->num)->A)#((1->num)->A)->bool))`;
       `{j:int | --(&n) <= j /\ j <= i + &n}`] RING_SUM_ADD) THEN
      REWRITE_TAC[FINITE_INT_SEG] THEN ANTS_TAC THENL
       [X_GEN_TAC `a:int` THEN DISCH_TAC THEN CONJ_TAC THEN
        REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[RING_OF_INT; LAURENT_COEFF_IN_CARRIER];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      REWRITE_TAC[RING_OF_INT_SUB] THEN
      SUBGOAL_THEN
       `ring_of_int k i IN ring_carrier k /\
        ring_of_int k j IN ring_carrier k /\
        laurent_coeff k j (x:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier
          k
          /\
        laurent_coeff k (i - j) (y:((1->num)->A)#((1->num)->A)->bool) IN
          ring_carrier (k:A ring)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_OF_INT; LAURENT_COEFF_IN_CARRIER]; ALL_TAC] THEN
      RING_TAC) in
  prove
   (`!(k:A ring) f g.
          field k /\ f IN ring_carrier(laurent_field k) /\
          g IN ring_carrier(laurent_field k)
          ==> laurent_deriv k (ring_mul (laurent_field k) f g) =
              ring_add (laurent_field k)
                (ring_mul (laurent_field k) (laurent_deriv k f) g)
                (ring_mul (laurent_field k) f (laurent_deriv k g))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_deriv k f IN ring_carrier(laurent_field k) /\
      laurent_deriv k g IN ring_carrier(laurent_field (k:A ring))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_DERIV]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    EXISTS_TAC `ring_pow (laurent_field (k:A ring)) (laurent_t k) 1` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_DERIV; RING_MUL; RING_ADD;
                 LAURENT_TD_MUL] THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` (prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !t f g x y. t IN ring_carrier r /\ f IN ring_carrier r /\
                    g IN ring_carrier r /\ x IN ring_carrier r /\
                    y IN ring_carrier r
                    ==> ring_add r (ring_mul r f (ring_mul r t y))
                                   (ring_mul r g (ring_mul r t x)) =
                        ring_mul r t (ring_add r (ring_mul r x g)
                                                 (ring_mul r f y))`,
      REPEAT STRIP_TAC THEN RING_TAC))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The residue of the logarithmic derivative: if f has leading               *)
(* coefficient 1 at m and f g = 1 then the coefficient -1 of g Df is m.      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_NEG1_INV_MUL_DERIV =
  let LDV_SUM_DELTA0 = prove
   (`!(k:A ring) (a:int->A) (b:int->A) (m:int) (n:num).
          (!j. j < --m ==> a j = ring_0 k) /\ (!j. j < m ==> b j = ring_0 k) /\
          abs m <= &n /\ (!j. a j IN ring_carrier k) /\ (!j. b j IN
            ring_carrier k)
          ==> ring_sum k {j | --(&n) <= j /\ j <= &0 + &n}
                (\j. ring_mul k (a j) (b (&0 - j))) =
              ring_mul k (a (--m)) (b m)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (k:A ring) {j:int | --(&(n:num)) <= j /\ j <= &0 + &n}
       (\j:int. if j = --(m:int) then ring_mul k ((a:int->A) (--m)) ((b:int->A)
         m)
                else ring_0 (k:A ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[INT_ARITH `&0 - --m:int = m`];
        ASM_CASES_TAC `j < --m:int` THENL
         [ASM_SIMP_TAC[RING_MUL_LZERO];
          SUBGOAL_THEN `(b:int->A) (&0 - j) = ring_0 k`
           (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO]) THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC]];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      SUBGOAL_THEN `--(&n) <= --m /\ --m <= &0 + &n:int`
       (fun th -> ASM_SIMP_TAC[th; IN_ELIM_THM; RING_MUL]) THEN
      ASM_INT_ARITH_TAC]) in
  prove
   (`!(k:A ring) f g (m:int).
          field k /\ f IN ring_carrier(laurent_field k) /\
          g IN ring_carrier(laurent_field k) /\
          laurent_coeff k m f = ring_1 k /\
          (!n. n < m ==> laurent_coeff k n f = ring_0 k) /\
          ring_mul (laurent_field k) f g = ring_1(laurent_field k)
          ==> laurent_coeff k (--(&1))
                (ring_mul (laurent_field k) g (laurent_deriv k f)) =
              ring_of_int k m`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `laurent_deriv k f IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_DERIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(f = ring_0(laurent_field k)) /\ ~(g = ring_0(laurent_field (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul (laurent_field k) f g = ring_1(laurent_field (k:A ring))` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ord (k:A ring) f = m` ASSUME_TAC THENL
     [MATCH_MP_TAC LRF_ORD_UNIQUE THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ord (k:A ring) g = --m` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `f:((1->num)->A)#((1->num)->A)->bool`;
                     `g:((1->num)->A)#((1->num)->A)->bool`] LAURENT_ORD_MUL)
                       THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `laurent_ord (k:A ring) (ring_1(laurent_field k)) = &0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC LRF_ORD_UNIQUE THEN
        MP_TAC(ISPECL [`k:A ring`; `0`] LAURENT_COEFF_T_POW) THEN
        ASM_REWRITE_TAC[RING_POW_0] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[FIELD_NONTRIVIAL];
          GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[INT_LT_REFL]];
        INT_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `g:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_mul (laurent_field (k:A ring)) g (laurent_deriv k f)`; `1`;
        `&0:int`]
      LAURENT_COEFF_MUL_T_POW) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[INT_ARITH `&0 - &1:int = --(&1)`] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field (k:A ring)) (ring_pow (laurent_field k)
       (laurent_t k) 1)
        (ring_mul (laurent_field k) g (laurent_deriv k f)) =
      ring_mul (laurent_field k) g
        (ring_mul (laurent_field k) (ring_pow (laurent_field k) (laurent_t k) 1)
           (laurent_deriv k f))`
    SUBST1_TAC THENL
     [MP_TAC(ISPEC `laurent_field (k:A ring)` (prove
       (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
          !t g d. t IN ring_carrier r /\ g IN ring_carrier r /\
                  d IN ring_carrier r
                  ==> ring_mul r t (ring_mul r g d) =
                      ring_mul r g (ring_mul r t d)`,
        REPEAT STRIP_TAC THEN RING_TAC))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `n = num_of_int(abs m)` THEN
    SUBGOAL_THEN `abs(m:int) <= &(n:num)` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `g:((1->num)->A)#((1->num)->A)->bool`;
      `ring_mul (laurent_field (k:A ring)) (ring_pow (laurent_field k)
        (laurent_t k) 1)
         (laurent_deriv k (f:((1->num)->A)#((1->num)->A)->bool))`;
      `n:num`; `&0:int`] LAURENT_COEFF_MUL) THEN
    ASM_SIMP_TAC[LAURENT_TD] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
        SUBGOAL_THEN `laurent_coeff k j f = ring_0 (k:A ring)` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
          ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `g:((1->num)->A)#((1->num)->A)->bool`;
      `f:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `&0:int`]
      LAURENT_COEFF_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) g f = ring_1(laurent_field (k:A ring))`
    SUBST1_TAC THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `0`; `&0:int`] LAURENT_COEFF_T_POW) THEN
    ASM_REWRITE_TAC[RING_POW_0] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\j. laurent_coeff (k:A ring) j (g:((1->num)->A)#((1->num)->A)->bool)`;
      `\j. laurent_coeff (k:A ring) j (f:((1->num)->A)#((1->num)->A)->bool)`;
      `m:int`; `n:num`] LDV_SUM_DELTA0) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\j. laurent_coeff (k:A ring) j (g:((1->num)->A)#((1->num)->A)->bool)`;
      `\j. ring_mul (k:A ring) (ring_of_int k j)
             (laurent_coeff k j (f:((1->num)->A)#((1->num)->A)->bool))`;
      `m:int`; `n:num`] LDV_SUM_DELTA0) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_MUL; RING_OF_INT;
                   RING_MUL_RZERO];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `laurent_coeff (k:A ring) (--m) g IN ring_carrier k`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID; RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The residue against the inverse q-th power of a uniformizer in            *)
(* characteristic q: s^q has coefficients 1 at q and 0 below 2q otherwise    *)
(* (local lemma LDV_POW_CHAR_UNIF), so v = 1 / s^q has coefficients [i =     *)
(* -q] for i < 0 (local lemma LDV_INV_POW) and the coefficient -1 of w v     *)
(* is the coefficient q - 1 of w.                                            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_NEG1_MUL_INV_POW_UNIFORMIZER =
  let LDV_SUM_DELTA = prove
   (`!(k:A ring) (a:int->A) (b:int->A) (i:int) (m:int) (n:num).
          (!j. --(&n) <= j /\ j <= i + &n /\ ~(j = m)
               ==> ring_mul k (a j) (b (i - j)) = ring_0 k) /\
          --(&n) <= m /\ m <= i + &n /\
          a m IN ring_carrier k /\ b (i - m) IN ring_carrier k
          ==> ring_sum k {j | --(&n) <= j /\ j <= i + &n}
                (\j. ring_mul k (a j) (b (i - j))) =
              ring_mul k (a m) (b (i - m))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (k:A ring) {j:int | --(&n:int) <= j /\ j <= (i:int) +
      &(n:num)}
       (\j:int. if j = (m:int) then ring_mul k ((a:int->A) m) ((b:int->A) (i -
         m))
                else ring_0 (k:A ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN BETA_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL]]) in
  let LDV_POW_CHAR_UNIF = prove
   (`!(k:A ring) q s.
          field k /\ prime q /\ ring_char k = q /\
          s IN ring_carrier(laurent_field k) /\
          laurent_coeff k (&1) s = ring_1 k /\
          (!n. n < &1 ==> laurent_coeff k n s = ring_0 k)
          ==> laurent_coeff k (&q) (ring_pow (laurent_field k) s q) = ring_1 k
            /\
              (!i. i < &q \/ (&q < i /\ i < &2 * &q)
                   ==> laurent_coeff k i (ring_pow (laurent_field k) s q) =
                       ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_POW_CHAR] THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_DIVIDES_REFL] THEN
      ASM_SIMP_TAC[INT_DIV_REFL; INT_OF_NUM_EQ; RING_POW_ONE];
      X_GEN_TAC `i:int` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` SUBST_ALL_TAC o
          REWRITE_RULE[int_divides]) THEN
        ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
        SUBGOAL_THEN `laurent_coeff k d s = ring_0 (k:A ring)` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          SUBGOAL_THEN `&0 < &q:int` ASSUME_TAC THENL
           [ASM_SIMP_TAC[INT_OF_NUM_LT; LE_1]; ALL_TAC] THEN
          UNDISCH_TAC `&q * d < &q:int` THEN
          ASM_SIMP_TAC[INT_ARITH `&q * d < &q <=> &q * d < &q * &1:int`;
                       INT_LT_LMUL_EQ];
          ASM_SIMP_TAC[RING_POW_ZERO]];
        FIRST_X_ASSUM(X_CHOOSE_THEN `d:int` SUBST_ALL_TAC o
          REWRITE_RULE[int_divides]) THEN
        SUBGOAL_THEN `&0 < &q:int` ASSUME_TAC THENL
         [ASM_SIMP_TAC[INT_OF_NUM_LT; LE_1]; ALL_TAC] THEN
        SUBGOAL_THEN `&1 < d /\ d < &2:int` MP_TAC THENL
         [UNDISCH_TAC `&q * d < &2 * &q:int` THEN
          UNDISCH_TAC `&q < &q * d:int` THEN REWRITE_TAC[IMP_IMP] THEN
          ONCE_REWRITE_TAC[INT_ARITH `&2 * &q:int = &q * &2`] THEN
          GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV)
            [GSYM INT_MUL_RID] THEN
          ASM_SIMP_TAC[INT_LT_LMUL_EQ];
          INT_ARITH_TAC]]]) in
  let LDV_INV_POW = prove
   (`!(k:A ring) q (s:((1->num)->A)#((1->num)->A)->bool) v.
          field k /\ prime q /\ ring_char k = q /\
          s IN ring_carrier(laurent_field k) /\
          v IN ring_carrier(laurent_field k) /\
          laurent_coeff k (&1) s = ring_1 k /\
          (!n. n < &1 ==> laurent_coeff k n s = ring_0 k) /\
          ring_mul (laurent_field k) (ring_pow (laurent_field k) s q) v =
          ring_1(laurent_field k)
          ==> (!i. i < --(&q) ==> laurent_coeff k i v = ring_0 k) /\
              (!n. &0 <= n /\ n < &q
                   ==> laurent_coeff k (n - &q) v =
                       (if n = &0 then ring_1 k else ring_0 k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `s:((1->num)->A)#((1->num)->A)->bool`]
      LDV_POW_CHAR_UNIF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) s q IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_pow (laurent_field k) s q = ring_0(laurent_field k)) /\
      ~(v = ring_0(laurent_field (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul (laurent_field k) (ring_pow (laurent_field k) s q) v =
        ring_1(laurent_field (k:A ring))` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ord (k:A ring) (ring_pow (laurent_field k) s q) = &q`
    ASSUME_TAC THENL
     [MATCH_MP_TAC LRF_ORD_UNIQUE THEN CONJ_TAC THENL
       [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ord (k:A ring) v = --(&q)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_pow (laurent_field (k:A ring)) s q`;
                     `v:((1->num)->A)#((1->num)->A)->bool`] LAURENT_ORD_MUL)
                       THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `laurent_ord k (ring_1(laurent_field (k:A ring))) = &0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC LRF_ORD_UNIQUE THEN
        MP_TAC(ISPECL [`k:A ring`; `0`] LAURENT_COEFF_T_POW) THEN
        ASM_REWRITE_TAC[RING_POW_0] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        CONJ_TAC THENL
         [ASM_MESON_TAC[FIELD_NONTRIVIAL];
          GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[INT_LT_REFL]];
        INT_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `n:int` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow (laurent_field (k:A ring)) s q`;
      `v:((1->num)->A)#((1->num)->A)->bool`; `q:num`; `n:int`]
      LAURENT_COEFF_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `j:int` THEN
      DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `0`; `n:int`] LAURENT_COEFF_T_POW) THEN
    ASM_REWRITE_TAC[RING_POW_0] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\j. laurent_coeff (k:A ring) j (ring_pow (laurent_field k) s q)`;
      `\j. laurent_coeff (k:A ring) j (v:((1->num)->A)#((1->num)->A)->bool)`;
      `n:int`; `&q:int`; `q:num`] LDV_SUM_DELTA) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `j:int` THEN STRIP_TAC THEN
        ASM_CASES_TAC `j < &2 * &q:int` THENL
         [SUBGOAL_THEN
           `laurent_coeff k j (ring_pow (laurent_field k) s q) = ring_0 (k:A
             ring)`
          SUBST1_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
            ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER]];
          SUBGOAL_THEN `laurent_coeff k (n - j) v = ring_0 (k:A ring)`
          SUBST1_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
            ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]]];
        ASM_INT_ARITH_TAC;
        ASM_INT_ARITH_TAC;
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_LID; LAURENT_COEFF_IN_CARRIER] THEN MESON_TAC[]) in
  prove
   (`!(k:A ring) q (w:((1->num)->A)#((1->num)->A)->bool) s v.
          field k /\ prime q /\ ring_char k = q /\
          w IN ring_carrier(laurent_field k) /\
          s IN ring_carrier(laurent_field k) /\
          v IN ring_carrier(laurent_field k) /\
          (!n. n < &0 ==> laurent_coeff k n w = ring_0 k) /\
          laurent_coeff k (&1) s = ring_1 k /\
          (!n. n < &1 ==> laurent_coeff k n s = ring_0 k) /\
          ring_mul (laurent_field k) (ring_pow (laurent_field k) s q) v =
          ring_1(laurent_field k)
          ==> laurent_coeff k (--(&1)) (ring_mul (laurent_field k) w v) =
              laurent_coeff k (&q - &1) w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&2 <= &q:int` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_OF_NUM_LE; PRIME_GE_2]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `s:((1->num)->A)#((1->num)->A)->bool`;
      `v:((1->num)->A)#((1->num)->A)->bool`] LDV_INV_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vlow")) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`;
      `v:((1->num)->A)#((1->num)->A)->bool`; `q:num`; `--(&1):int`]
      LAURENT_COEFF_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `j:int` THEN
      DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\j. laurent_coeff (k:A ring) j (w:((1->num)->A)#((1->num)->A)->bool)`;
      `\j. laurent_coeff (k:A ring) j (v:((1->num)->A)#((1->num)->A)->bool)`;
      `--(&1):int`; `&q - &1:int`; `q:num`] LDV_SUM_DELTA) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `j:int` THEN STRIP_TAC THEN
        ASM_CASES_TAC `j < &0:int` THENL
         [SUBGOAL_THEN `laurent_coeff k j w = ring_0 (k:A ring)` SUBST1_TAC
           THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER]];
          SUBGOAL_THEN `laurent_coeff k (--(&1) - j) v = ring_0 (k:A ring)`
          SUBST1_TAC THENL
           [ASM_CASES_TAC `--(&1) - j < --(&q):int` THENL
             [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              USE_THEN "vlow" (MP_TAC o SPEC `--(&1) - j + &q:int`) THEN
              REWRITE_TAC[INT_ARITH `(x + y) - y:int = x`] THEN
              ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
              SUBGOAL_THEN `~(--(&1) - j + &q = &0:int)` ASSUME_TAC THENL
               [ASM_INT_ARITH_TAC; ASM_REWRITE_TAC[]]];
            ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]]];
        ASM_INT_ARITH_TAC;
        ASM_INT_ARITH_TAC;
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_ARITH `--(&1) - (&q - &1):int = &0 - &q`] THEN
    USE_THEN "vlow" (MP_TAC o SPEC `&0:int`) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; REWRITE_TAC[] THEN DISCH_THEN
      SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; LAURENT_COEFF_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient q - 1 of the invariant differential is the Hasse          *)
(* invariant.                                                                *)
(* With u = 2y + a1 x + a3, u^2 is the Hasse cubic F at x (local lemma       *)
(* LDV_USQ), so u^(q-1) = F(x)^((q-1)/2) (LDV_POW_HALF), a sum of the        *)
(* coefficients of the polynomial F^((q-1)/2) times powers of x (LDV_GDEG,   *)
(* LDV_EVALG); s = -2x/u is a uniformizer and v = 1/s^q (LDV_SV), so         *)
(* LAURENT_COEFF_NEG1_MUL_INV_POW_UNIFORMIZER turns the residue of w v into  *)
(* the coefficient q - 1 of w (w has no negative terms, LDV_LOW), and the    *)
(* residue of each term picks the coefficient q - 1 of that polynomial       *)
(* (LDV_RESSUM), which is the Hasse invariant.                               *)
(* ------------------------------------------------------------------------- *)

let EC_COEFF_INVARIANT_DIFFERENTIAL_HASSE =
  let LDV_SUM_DELTA = prove
   (`!(k:A ring) (a:int->A) (b:int->A) (i:int) (m:int) (n:num).
          (!j. --(&n) <= j /\ j <= i + &n /\ ~(j = m)
               ==> ring_mul k (a j) (b (i - j)) = ring_0 k) /\
          --(&n) <= m /\ m <= i + &n /\
          a m IN ring_carrier k /\ b (i - m) IN ring_carrier k
          ==> ring_sum k {j | --(&n) <= j /\ j <= i + &n}
                (\j. ring_mul k (a j) (b (i - j))) =
              ring_mul k (a m) (b (i - m))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (k:A ring) {j:int | --(&n:int) <= j /\ j <= (i:int) +
        &(n:num)}
       (\j:int. if j = (m:int) then ring_mul k ((a:int->A) m) ((b:int->A) (i -
           m))
                else ring_0 (k:A ring))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN BETA_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_MUL]]) in
  let LDV_DERIV_RES0 = prove
   (`!(k:A ring) h.
          field k /\ h IN ring_carrier(laurent_field k)
          ==> laurent_coeff k (--(&1)) (laurent_deriv k h) = ring_0 k`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_DERIV] THEN
    REWRITE_TAC[INT_ARITH `--(&1) + &1:int = &0`] THEN
    SUBGOAL_THEN `ring_of_int k (&0) = ring_0 (k:A ring)` SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INT_CLAUSES];
      ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER]]) in
  let LDV_DERIV_POW =
    let G0 = prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !c p z d. c IN ring_carrier r /\ p IN ring_carrier r /\
                  z IN ring_carrier r /\ d IN ring_carrier r
                  ==> ring_add r
                       (ring_mul r (ring_mul r (ring_mul r (ring_add r c
                           (ring_1 r))
                          p) d) z)
                       (ring_mul r (ring_mul r p z) d) =
                      ring_mul r (ring_mul r (ring_add r (ring_add r c (ring_1
                          r))
                        (ring_1 r)) (ring_mul r p z)) d`,
      REPEAT STRIP_TAC THEN RING_TAC) in
    prove
   (`!(k:A ring) z.
          field k /\ z IN ring_carrier(laurent_field k)
          ==> !n. laurent_deriv k (ring_pow (laurent_field k) z (n + 1)) =
                  ring_mul (laurent_field k)
                    (ring_mul (laurent_field k)
                       (ring_of_num (laurent_field k) (n + 1))
                       (ring_pow (laurent_field k) z n))
                    (laurent_deriv k z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `laurent_deriv k z IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_DERIV]; ALL_TAC] THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; RING_POW_0; RING_OF_NUM_1] THEN
      ASM_SIMP_TAC[RING_POW_1; RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) z (SUC n + 1) =
      ring_mul (laurent_field k) (ring_pow (laurent_field k) z (n + 1)) z /\
      ring_pow (laurent_field k) z (SUC n) =
      ring_pow (laurent_field (k:A ring)) z (n + 1)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[ADD1] THEN ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]; ALL_TAC]
         THEN
    ASM_SIMP_TAC[LAURENT_DERIV_MUL; RING_POW] THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` (prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !z d n. z IN ring_carrier r /\ d IN ring_carrier r
                ==> ring_add r
                     (ring_mul r (ring_mul r (ring_mul r (ring_of_num r (n + 1))
                        (ring_pow r z n)) d) z)
                     (ring_mul r (ring_pow r z (n + 1)) d) =
                    ring_mul r (ring_mul r (ring_of_num r (SUC n + 1))
                      (ring_pow r z (n + 1))) d`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_OF_NUM_ADD; RING_OF_NUM_1;
          ADD1;
                   ARITH_RULE `SUC n + 1 = (n + 1) + 1`] THEN
      MATCH_MP_TAC G0 THEN ASM_SIMP_TAC[RING_OF_NUM; RING_POW]))) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let LDV_COEFF_CONST_MUL = prove
   (`!(k:A ring) c (h:((1->num)->A)#((1->num)->A)->bool) i.
          field k /\ c IN ring_carrier k /\ h IN ring_carrier(laurent_field k)
          ==> laurent_coeff k i
                (ring_mul (laurent_field k) (laurent_const k c) h) =
              ring_mul k c (laurent_coeff k i h)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_const k c IN ring_carrier(laurent_field (k:A ring)) /\
      (!j. laurent_coeff k j (laurent_const k c) =
           if j = &0 then c else ring_0 k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_CONST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    ABBREV_TAC `N = num_of_int(abs b + abs(i:int))` THEN
    SUBGOAL_THEN `&N = abs b + abs(i:int)` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `!a b:int. &0 <= abs a + abs b`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_const (k:A ring) c`;
      `h:((1->num)->A)#((1->num)->A)->bool`; `N:num`; `i:int`]
      LAURENT_COEFF_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN
      DISCH_TAC THENL
       [SUBGOAL_THEN `~(j = &0:int)` (fun th -> REWRITE_TAC[th]) THEN
        ASM_INT_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\j. laurent_coeff (k:A ring) j (laurent_const k c)`;
      `\j. laurent_coeff (k:A ring) j (h:((1->num)->A)#((1->num)->A)->bool)`;
      `i:int`; `&0:int`; `N:num`] LDV_SUM_DELTA) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `j:int` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER];
        ASM_INT_ARITH_TAC;
        ASM_INT_ARITH_TAC;
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO]) in
  let LDV_RES_POW_DERIV = prove
   (`!(k:A ring) z n.
          field k /\ z IN ring_carrier(laurent_field k) /\
          ~(ring_of_num k (n + 1) = ring_0 k)
          ==> laurent_coeff k (--(&1))
                (ring_mul (laurent_field k) (ring_pow (laurent_field k) z n)
                   (laurent_deriv k z)) = ring_0 k`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow (laurent_field (k:A ring)) z (n + 1)`]
      LDV_DERIV_RES0) THEN
    ASM_SIMP_TAC[RING_POW; LDV_DERIV_POW] THEN
    SUBGOAL_THEN
     `ring_of_num (laurent_field k) (n + 1) =
      laurent_const (k:A ring) (ring_of_num k (n + 1))`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_deriv k z IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_DERIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_OF_NUM;
        LDV_COEFF_CONST_MUL;
                 RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_num (k:A ring) (n + 1)`;
     `laurent_coeff (k:A ring) (--(&1)) (ring_mul (laurent_field k)
        (ring_pow (laurent_field k) z n) (laurent_deriv k z))`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_MUL; RING_POW] THEN
    MESON_TAC[]) in
  let LDV_LCSTEP_TAC thl = W(fun (_,w) ->
    let isc n t = try fst(dest_const(fst(strip_comb t))) = n with _ -> false in
    let lca t = isc "laurent_coeff" t && length(snd(strip_comb t)) = 3 &&
                isc "ring_add" (last(snd(strip_comb t))) in
    let lcm t = isc "laurent_coeff" t && length(snd(strip_comb t)) = 3 &&
                (let z = last(snd(strip_comb t)) in isc "ring_mul" z &&
                 length(snd(strip_comb z)) = 3 &&
                 isc "laurent_const" (el 1 (snd(strip_comb z)))) in
    let t = find_term (fun t -> lca t || lcm t) w in
    let k,i,z = match snd(strip_comb t) with
      [k0;i0;z0] -> k0,i0,z0 | _ -> failwith "LDV_LCSTEP_TAC" in
    let a,b = match snd(strip_comb z) with
      [_;a0;b0] -> a0,b0 | _ -> failwith "LDV_LCSTEP_TAC" in
    (if lca t then MP_TAC(ISPECL [k;a;b;i] LAURENT_COEFF_ADD)
     else MP_TAC(ISPECL [k;rand a;b;i] LDV_COEFF_CONST_MUL)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC thl; DISCH_THEN SUBST1_TAC]) in
  let LDV_LOW = prove
   (`!(k:A ring) (a:((1->num)->A)#((1->num)->A)->bool) b c (m:int) (n:int).
          field k /\ a IN ring_carrier(laurent_field k) /\
          b IN ring_carrier(laurent_field k) /\
          ring_mul (laurent_field k) a b = c /\
          ~(laurent_coeff k m b = ring_0 k) /\
          (!i. i < m ==> laurent_coeff k i b = ring_0 k) /\
          (!i. i < n ==> laurent_coeff k i c = ring_0 k)
          ==> (!i. i < n - m ==> laurent_coeff k i a = ring_0 k) /\
              ring_mul k (laurent_coeff k (n - m) a) (laurent_coeff k m b) =
              laurent_coeff k n c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_THEN
     `ring_mul (laurent_field k) a b = (c:((1->num)->A)#((1->num)->A)->bool)`
     (SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN
     `!i. laurent_coeff k i (ring_0(laurent_field k)) = ring_0 (k:A ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_0; COND_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(b = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(laurent_coeff k m b = ring_0 (k:A ring))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ord (k:A ring) (b:((1->num)->A)#((1->num)->A)->bool)
        = (m:int)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `b:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_ORD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM INT_LE_ANTISYM] THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < n - m ==> laurent_coeff k i a = ring_0 (k:A ring)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i0:int` THEN DISCH_TAC THEN
      ASM_CASES_TAC `laurent_coeff k i0 a = ring_0 (k:A ring)` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(a = ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(laurent_coeff k i0 a = ring_0 (k:A ring))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `laurent_ord (k:A ring)
          (a:((1->num)->A)#((1->num)->A)->bool) <= (i0:int)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `a:((1->num)->A)#((1->num)->A)->bool`]
          LAURENT_ORD) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `a:((1->num)->A)#((1->num)->A)->bool`;
                     `b:((1->num)->A)#((1->num)->A)->bool`] LAURENT_ORD_MUL)
                         THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
       [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
      SUBGOAL_THEN
       `~(ring_mul (laurent_field k) a b =
          ring_0(laurent_field (k:A ring)))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                       `a:((1->num)->A)#((1->num)->A)->bool`;
                       `b:((1->num)->A)#((1->num)->A)->bool`]
          INTEGRAL_DOMAIN_MUL_EQ_0) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
       `ring_mul (laurent_field k) a (b:((1->num)->A)#((1->num)->A)->bool)`]
        LAURENT_ORD) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `N = num_of_int(abs(n - m) + abs m)` THEN
    SUBGOAL_THEN `&N = abs(n - m) + abs(m:int)` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:((1->num)->A)#((1->num)->A)->bool`;
                   `b:((1->num)->A)#((1->num)->A)->bool`; `N:num`; `n:int`]
      LAURENT_COEFF_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`; `\j. laurent_coeff k j (a:((1->num)->A)#((1->num)->A)->bool)`;
      `\j. laurent_coeff k j (b:((1->num)->A)#((1->num)->A)->bool)`;
      `n:int`; `n - m:int`; `N:num`] LDV_SUM_DELTA)) THEN
    REWRITE_TAC[INT_ARITH `(n:int) - (n - m) = m`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN
    REPEAT CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC] THEN
    X_GEN_TAC `j:int` THEN STRIP_TAC THEN
    SUBGOAL_THEN `j < n - m \/ n - m < (j:int)` MP_TAC THENL
     [ASM_ARITH_TAC; STRIP_TAC] THENL
     [ASM_SIMP_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO;
         LAURENT_COEFF_IN_CARRIER];
      SUBGOAL_THEN `laurent_coeff k (n - j) b = ring_0 (k:A ring)` SUBST1_TAC
          THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]]]) in
  let LDV_UC = prove
   (`!(k:A ring) a1 a3 (x:((1->num)->A)#((1->num)->A)->bool) y.
          field k /\ a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
          x IN ring_carrier(laurent_field k) /\
          y IN ring_carrier(laurent_field k) /\
          (!n. n < --(&2) ==> laurent_coeff k n x = ring_0 k) /\
          laurent_coeff k (--(&3)) y = ring_neg k (ring_1 k) /\
          (!n. n < --(&3) ==> laurent_coeff k n y = ring_0 k)
          ==> laurent_coeff k (--(&3))
               (ring_add (laurent_field k)
                 (ring_add (laurent_field k)
                   (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 2)
                     y)
                   (ring_mul (laurent_field k) (laurent_const k a1) x))
                 (laurent_const k a3)) = ring_neg k (ring_of_num k 2) /\
              (!n. n < --(&3)
                   ==> laurent_coeff k n
                        (ring_add (laurent_field k)
                          (ring_add (laurent_field k)
                            (ring_mul (laurent_field k)
                              (ring_of_num (laurent_field k) 2) y)
                            (ring_mul (laurent_field k) (laurent_const k a1) x))
                          (laurent_const k a3)) = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_num (laurent_field k) 2 = laurent_const (k:A ring) (ring_of_num k
         2)`
    SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. laurent_coeff k n
           (ring_add (laurent_field k)
             (ring_add (laurent_field k)
               (ring_mul (laurent_field k) (laurent_const k (ring_of_num k 2))
                   y)
               (ring_mul (laurent_field k) (laurent_const k a1) x))
             (laurent_const k a3)) =
          ring_add k
           (ring_add k (ring_mul k (ring_of_num k 2) (laurent_coeff k n y))
                       (ring_mul k a1 (laurent_coeff k n x)))
           (if n = &0 then a3 else ring_0 (k:A ring))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      REPEAT(LDV_LCSTEP_TAC[RING_ADD; RING_MUL; RING_OF_NUM]) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[INT_ARITH `--(&3):int < --(&2)`;
                   INT_ARITH `~(--(&3):int = &0)`] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL; RING_OF_NUM;
                   RING_NEG; RING_1; RING_0; RING_MUL_RNEG; RING_MUL_RID];
      X_GEN_TAC `n:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[INT_ARITH `(n:int) < --(&3) ==> n < --(&2)`;
                   INT_ARITH `(n:int) < --(&3) ==> ~(n = &0)`] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL; RING_OF_NUM;
                   RING_0; LAURENT_COEFF_IN_CARRIER]]) in
  let LDV_DXC = prove
   (`!(k:A ring) (x:((1->num)->A)#((1->num)->A)->bool).
          field k /\ x IN ring_carrier(laurent_field k) /\
          laurent_coeff k (--(&2)) x = ring_1 k /\
          (!n. n < --(&2) ==> laurent_coeff k n x = ring_0 k)
          ==> laurent_coeff k (--(&3)) (laurent_deriv k x) =
              ring_of_int k (--(&2)) /\
              (!n. n < --(&3)
                   ==> laurent_coeff k n (laurent_deriv k x) = ring_0 k)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_DERIV] THENL
     [REWRITE_TAC[INT_ARITH `--(&3) + &1:int = --(&2)`] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_OF_INT];
      ASM_SIMP_TAC[INT_ARITH `(n:int) < --(&3) ==> n + &1 < --(&2)`] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]]) in
  let LDV_TWO_NZ = prove
   (`!(k:A ring) q.
          field k /\ prime q /\ ring_char k = q /\ ~(q = 2)
          ==> ~(ring_of_num k 2 = ring_0 k) /\
              ~(ring_of_int k (--(&2)) = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; RING_OF_INT_EQ_0; INT_DIVIDES_RNEG;
                    GSYM num_divides] THEN
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM num_divides]) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC) in
  let LDV_FROB2 = prove
   (`!(k:A ring) q.
          field k /\ prime q /\ ring_char k = q /\ ~(q = 2)
          ==> ring_pow k (ring_neg k (ring_of_num k 2)) q =
              ring_neg k (ring_of_num k 2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~EVEN q` ASSUME_TAC THENL
     [REWRITE_TAC[NOT_EVEN] THEN ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_NEG; RING_OF_NUM] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EXP; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`2`; `q:num`] FERMAT_LITTLE_PRIME) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_2; DIVIDES_2]; ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP q = 2 * 2 EXP (q - 1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      CONV_TAC NUMBER_RULE]) in
  let LDV_DINV =
    let G0 = prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !X x d1 d2. X IN ring_carrier r /\ x IN ring_carrier r /\
           d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
           ring_mul r X x = ring_1 r /\
           ring_add r (ring_mul r d2 x) (ring_mul r X d1) = ring_0 r
           ==> ring_mul r (ring_pow r X 2) d1 = ring_neg r d2`,
      RING_TAC) in
    prove
   (`!(k:A ring) (x:((1->num)->A)#((1->num)->A)->bool) X.
          field k /\ x IN ring_carrier(laurent_field k) /\
          X IN ring_carrier(laurent_field k) /\
          ring_mul (laurent_field k) X x = ring_1(laurent_field k)
          ==> ring_mul (laurent_field k) (ring_pow (laurent_field k) X 2)
                (laurent_deriv k x) =
              ring_neg (laurent_field k) (laurent_deriv k X)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC G0 THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[LAURENT_DERIV] THEN
    MP_TAC(ISPECL [`k:A ring`; `X:((1->num)->A)#((1->num)->A)->bool`;
                   `x:((1->num)->A)#((1->num)->A)->bool`] LAURENT_DERIV_MUL)
                       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[LAURENT_DERIV; RING_1; RING_0] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN X_GEN_TAC `i:int` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
                                      GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)])
                                          THEN
    ASM_SIMP_TAC[RING_0; RING_1; COND_ID] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT] THEN
    SUBGOAL_THEN `ring_of_int k (&0) = ring_0 (k:A ring)` SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INT_CLAUSES]; ASM_SIMP_TAC[RING_MUL_LZERO; RING_1]])
         in
  let LDV_RES_HIGH =
    let G2 = prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !A B C d. A IN ring_carrier r /\ B IN ring_carrier r /\
           C IN ring_carrier r /\ d IN ring_carrier r /\
           ring_mul r B A = ring_1 r
           ==> ring_mul r (ring_mul r C A) (ring_mul r B d) = ring_mul r C d`,
      RING_TAC) in
    prove
   (`!(k:A ring) q (x:((1->num)->A)#((1->num)->A)->bool) X n.
          field k /\ ring_char k = q /\
          x IN ring_carrier(laurent_field k) /\
          X IN ring_carrier(laurent_field k) /\
          ring_mul (laurent_field k) X x = ring_1(laurent_field k) /\
          n + 1 < q
          ==> laurent_coeff k (--(&1))
                (ring_mul (laurent_field k) (ring_pow (laurent_field k) x (n +
                    q))
                  (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
                     (laurent_deriv k x))) = ring_0 k`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (ring_pow (laurent_field k) x (n + q))
        (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
           (laurent_deriv k x)) =
      ring_mul (laurent_field k) (ring_pow (laurent_field k) x n)
        (laurent_deriv (k:A ring) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ADD] THEN MATCH_MP_TAC G2 THEN
      ASM_SIMP_TAC[RING_POW; LAURENT_DERIV; GSYM RING_MUL_POW; RING_POW_ONE];
      MATCH_MP_TAC LDV_RES_POW_DERIV THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]) in
  let LDV_RES_MID =
    let G1 = prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !A B X d. A IN ring_carrier r /\ B IN ring_carrier r /\
           X IN ring_carrier r /\ d IN ring_carrier r /\
           ring_mul r B A = ring_1 r
           ==> ring_mul r A (ring_mul r (ring_mul r B X) d) = ring_mul r X d`,
      RING_TAC) in
    prove
   (`!(k:A ring) q (x:((1->num)->A)#((1->num)->A)->bool) X.
          field k /\ 1 <= q /\
          x IN ring_carrier(laurent_field k) /\
          X IN ring_carrier(laurent_field k) /\
          ring_mul (laurent_field k) X x = ring_1(laurent_field k) /\
          laurent_coeff k (--(&2)) x = ring_1 k /\
          (!n. n < --(&2) ==> laurent_coeff k n x = ring_0 k)
          ==> laurent_coeff k (--(&1))
                (ring_mul (laurent_field k) (ring_pow (laurent_field k) x (q -
                    1))
                  (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
                     (laurent_deriv k x))) = ring_of_int k (--(&2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) X q =
      ring_mul (laurent_field k) (ring_pow (laurent_field k) X (q - 1))
        (X:((1->num)->A)#((1->num)->A)->bool)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                     `X:((1->num)->A)#((1->num)->A)->bool`; `q - 1`; `1`]
        RING_POW_ADD) THEN
      ASM_SIMP_TAC[SUB_ADD; RING_POW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (ring_pow (laurent_field k) x (q - 1))
        (ring_mul (laurent_field k)
          (ring_mul (laurent_field k) (ring_pow (laurent_field k) X (q - 1)) X)
          (laurent_deriv k x)) =
      ring_mul (laurent_field k) X (laurent_deriv (k:A ring) x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC G1 THEN
      ASM_SIMP_TAC[RING_POW; LAURENT_DERIV; GSYM RING_MUL_POW; RING_POW_ONE];
      MATCH_MP_TAC LAURENT_COEFF_NEG1_INV_MUL_DERIV THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_MUL_SYM]]) in
  let LDV_RES_LOW =
    let G3 = prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !A B C E d. A IN ring_carrier r /\ B IN ring_carrier r /\
           C IN ring_carrier r /\ E IN ring_carrier r /\ d IN ring_carrier r /\
           ring_mul r B A = ring_1 r
           ==> ring_mul r A (ring_mul r (ring_mul r B (ring_mul r C E)) d) =
               ring_mul r C (ring_mul r E d)`,
      RING_TAC) in
    prove
   (`!(k:A ring) q (x:((1->num)->A)#((1->num)->A)->bool) X j n.
          field k /\ ring_char k = q /\
          x IN ring_carrier(laurent_field k) /\
          X IN ring_carrier(laurent_field k) /\
          ring_mul (laurent_field k) X x = ring_1(laurent_field k) /\
          q = j + n + 2
          ==> laurent_coeff k (--(&1))
                (ring_mul (laurent_field k) (ring_pow (laurent_field k) x j)
                  (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
                     (laurent_deriv k x))) = ring_0 k`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (ring_pow (laurent_field k) x j)
        (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
           (laurent_deriv k x)) =
      ring_mul (laurent_field k) (ring_pow (laurent_field k) X n)
        (ring_mul (laurent_field k) (ring_pow (laurent_field k) X 2)
           (laurent_deriv (k:A ring) x))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW_ADD] THEN
      MATCH_MP_TAC G3 THEN
      ASM_SIMP_TAC[RING_POW; LAURENT_DERIV; GSYM RING_MUL_POW; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LDV_DINV; RING_MUL_RNEG; RING_POW; LAURENT_DERIV;
                 LAURENT_COEFF_NEG; RING_MUL] THEN
    SUBGOAL_THEN
     `laurent_coeff k (--(&1))
        (ring_mul (laurent_field k) (ring_pow (laurent_field k) X n)
           (laurent_deriv k X)) = ring_0 (k:A ring)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC LDV_RES_POW_DERIV THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_NEG_0]]) in
  let LDV_RES_TERM = prove
   (`!(k:A ring) q (x:((1->num)->A)#((1->num)->A)->bool) X j.
          field k /\ prime q /\ ring_char k = q /\
          x IN ring_carrier(laurent_field k) /\
          X IN ring_carrier(laurent_field k) /\
          ring_mul (laurent_field k) X x = ring_1(laurent_field k) /\
          laurent_coeff k (--(&2)) x = ring_1 k /\
          (!n. n < --(&2) ==> laurent_coeff k n x = ring_0 k) /\
          j <= 2 * q - 2
          ==> laurent_coeff k (--(&1))
                (ring_mul (laurent_field k) (ring_pow (laurent_field k) x j)
                  (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
                     (laurent_deriv k x))) =
              if j = q - 1 then ring_of_int k (--(&2)) else ring_0 k`,
    REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC LDV_RES_MID THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(q:num) <= (j:num)` THENL
     [SUBGOAL_THEN `(j:num) = ((j:num) - (q:num)) + q` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LDV_RES_HIGH THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC LDV_RES_LOW THEN EXISTS_TAC `(q:num) - (j:num) - 2` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]) in
  let LDV_USQ =
    let G0 = prove
     (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
        !x y c1 c2 c3 c4 c6.
           x IN ring_carrier r /\ y IN ring_carrier r /\
           c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
           c3 IN ring_carrier r /\ c4 IN ring_carrier r /\
           c6 IN ring_carrier r /\
           ring_add r (ring_add r (ring_pow r y 2) (ring_mul r (ring_mul r c1
               x) y))
            (ring_mul r c3 y) =
           ring_add r (ring_add r (ring_add r (ring_pow r x 3)
             (ring_mul r c2 (ring_pow r x 2))) (ring_mul r c4 x)) c6
           ==> ring_pow r (ring_add r (ring_add r
                 (ring_mul r (ring_of_num r 2) y) (ring_mul r c1 x)) c3) 2 =
               ring_add r (ring_mul r (ring_of_num r 4) (ring_pow r x 3))
                (ring_add r (ring_mul r (ring_add r (ring_pow r c1 2)
                   (ring_mul r (ring_of_num r 4) c2)) (ring_pow r x 2))
                 (ring_add r (ring_mul r (ring_mul r (ring_of_num r 2)
                    (ring_add r (ring_mul r (ring_of_num r 2) c4)
                       (ring_mul r c1 c3))) x)
                  (ring_add r (ring_pow r c3 2)
                     (ring_mul r (ring_of_num r 4) c6))))`,
      RING_TAC) in
    prove
   (`!(k:A ring) a1 a2 a3 a4 a6 (x:((1->num)->A)#((1->num)->A)->bool) y.
          field k /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k
              /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          x IN ring_carrier(laurent_field k) /\
          y IN ring_carrier(laurent_field k) /\
          ring_add (laurent_field k)
           (ring_add (laurent_field k) (ring_pow (laurent_field k) y 2)
             (ring_mul (laurent_field k)
               (ring_mul (laurent_field k) (laurent_const k a1) x) y))
           (ring_mul (laurent_field k) (laurent_const k a3) y) =
          ring_add (laurent_field k)
           (ring_add (laurent_field k)
             (ring_add (laurent_field k) (ring_pow (laurent_field k) x 3)
               (ring_mul (laurent_field k) (laurent_const k a2)
                 (ring_pow (laurent_field k) x 2)))
             (ring_mul (laurent_field k) (laurent_const k a4) x))
           (laurent_const k a6)
          ==> ring_pow (laurent_field k)
               (ring_add (laurent_field k)
                 (ring_add (laurent_field k)
                   (ring_mul (laurent_field k) (ring_of_num (laurent_field k)
                       2) y)
                   (ring_mul (laurent_field k) (laurent_const k a1) x))
                 (laurent_const k a3)) 2 =
              ring_add (laurent_field k)
               (ring_mul (laurent_field k) (laurent_const k (ring_of_num k 4))
                 (ring_pow (laurent_field k) x 3))
               (ring_add (laurent_field k)
                 (ring_mul (laurent_field k)
                   (laurent_const k (ec_b2(k,a1,a2,a3,a4,a6)))
                   (ring_pow (laurent_field k) x 2))
                 (ring_add (laurent_field k)
                   (ring_mul (laurent_field k)
                     (laurent_const k
                       (ring_mul k (ring_of_num k 2) (ec_b4(k,a1,a2,a3,a4,a6))))
                     x)
                   (laurent_const k (ec_b6(k,a1,a2,a3,a4,a6)))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
      MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_POW th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_OF_NUM; RING_MUL;
      RING_ADD; RING_POW]) THEN
    MATCH_MP_TAC G0 THEN ASM_SIMP_TAC[]) in
  let LDV_POW_HALF = prove
   (`!r (u:B) f q. u IN ring_carrier r /\ ring_pow r u 2 = f /\
                   prime q /\ ~(q = 2)
                   ==> ring_pow r u (q - 1) = ring_pow r f ((q - 1) DIV 2)`,
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
    MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * m) - 1 = 2 * m`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ]) in
  let LDV_EXT_LE = prove
   (`!r r' (h:A->B) x p d.
        ring_homomorphism(r,r') h /\ x one IN ring_carrier r' /\
        p IN ring_carrier (poly_ring r (:1)) /\ poly_deg r p <= d
        ==> poly_extend (r,r') h x p =
            ring_sum r' (0..d)
                        (\i. ring_mul r' (h(coeff i p)) (ring_pow r' (x one)
                            i))`,
    (* Library/ringtheory.ml *)
    ACCEPT_TAC POLY_EXTEND_UNIVARIATE_LE) in
  let LDV_GDEG =
    let MEMB_TAC = REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB
        ORELSE
        MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC
            RING_NEG) THEN
        REPEAT CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_0; RING_1; RING_ADD; RING_SUB; RING_MUL;
          RING_POW; RING_NEG;
        POLY_CONST; POLY_VAR_UNIV] in
    let LPOLY = prove
     (`!(f:A ring) x. x IN ring_carrier(poly_ring f (:1)) ==> ring_polynomial f
         x`,
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN (MESON_TAC[] ORELSE
          SIMP_TAC[])) in
    let LDEG3 = prove
     (`!(f:A ring) c3 c2 c1 c0.
         c3 IN ring_carrier f /\ c2 IN ring_carrier f /\ c1 IN ring_carrier f /\
             c0 IN ring_carrier f
         ==> poly_deg f
              (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_const f c3) (ring_pow
                    (poly_ring f (:1)) (poly_var f one) 3))
                (ring_add (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1)) (poly_const f c2) (ring_pow
                      (poly_ring f (:1)) (poly_var f one) 2))
                  (ring_add (poly_ring f (:1))
                    (ring_mul (poly_ring f (:1)) (poly_const f c1) (poly_var f
                        one))
                    (poly_const f c0)))) <= 3`,
      REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC POLY_DEG_RING_ADD_LE THEN REPEAT CONJ_TAC) THEN
      TRY(MEMB_TAC THEN NO_TAC) THEN
      REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_CONST; LE_0] THEN
      TRY(W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
          POLY_DEG_CONST_VARPOW_LE (lhand w))) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC) THEN
      MP_TAC(ISPECL [`f:A ring`; `poly_const f c1:(1->num)->A`; `poly_var f
          one:(1->num)->A`]
        POLY_DEG_MUL_LE) THEN
      ASM_SIMP_TAC[LPOLY; POLY_CONST; POLY_VAR_UNIV; POLY_DEG_CONST;
          POLY_DEG_VAR] THEN
      COND_CASES_TAC THEN ARITH_TAC) in
    let LPOW3 = prove
     (`!(f:A ring) p m.
         p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p <= 3
         ==> poly_deg f (ring_pow (poly_ring f (:1)) p m) <= 3 * m`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `m * poly_deg f (p:(1->num)->A)`
          THEN
      ASM_SIMP_TAC[POLY_DEG_POW_LE; LPOLY] THEN
      REWRITE_TAC[ARITH_RULE `3 * m = m * 3`; LE_MULT_LCANCEL] THEN
      ASM_REWRITE_TAC[]) in
    prove
     (`!(f:A ring) c3 c2 c1 c0 m.
         c3 IN ring_carrier f /\ c2 IN ring_carrier f /\ c1 IN ring_carrier f /\
         c0 IN ring_carrier f
         ==> poly_deg f
              (ring_pow (poly_ring f (:1))
               (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_const f c3)
                  (ring_pow (poly_ring f (:1)) (poly_var f one) 3))
                (ring_add (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1)) (poly_const f c2)
                    (ring_pow (poly_ring f (:1)) (poly_var f one) 2))
                  (ring_add (poly_ring f (:1))
                    (ring_mul (poly_ring f (:1)) (poly_const f c1)
                      (poly_var f one))
                    (poly_const f c0)))) m) <= 3 * m`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC LPOW3 THEN CONJ_TAC THENL
       [MEMB_TAC; MATCH_MP_TAC LDEG3 THEN ASM_REWRITE_TAC[]]) in
  let LDV_EVALG =
    let MEMB_TAC = REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB
        ORELSE
        MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC
            RING_NEG) THEN
        REPEAT CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_0; RING_1; RING_ADD; RING_SUB; RING_MUL;
          RING_POW; RING_NEG;
        POLY_CONST; POLY_VAR_UNIV] in
    let ADDM_TAC ring ty = W(fun (_,w) ->
      let ts = setify Term.(<=) (find_terms (fun t -> type_of t = ty &&
        (match strip_comb t with (Const(c,_),fr::_::_) ->
           mem c ["ring_add";"ring_sub";"ring_mul";"ring_pow";"ring_neg"] && fr
               =
               ring | _ -> false)) w) in
      MAP_EVERY (fun t -> TRY(SUBGOAL_THEN (vsubst [t,mk_var("x",ty)]
          (mk_comb(mk_comb(mk_const("IN",[ty,aty]),mk_var("x",ty)),
              mk_icomb(`ring_carrier:(B)ring->B->bool`,ring))))
        ASSUME_TAC THENL [MEMB_TAC THEN NO_TAC; ALL_TAC])) ts) in
    let ADDMP = ADDM_TAC `poly_ring (k:A ring) (:1)` `:(1->num)->A` in
    prove
   (`!(k:A ring) c3 c2 c1 c0 m (x:((1->num)->A)#((1->num)->A)->bool) d.
       field k /\ c3 IN ring_carrier k /\ c2 IN ring_carrier k /\
       c1 IN ring_carrier k /\ c0 IN ring_carrier k /\
       x IN ring_carrier(laurent_field k) /\ 3 * m <= d
       ==> ring_pow (laurent_field k)
       (ring_add (laurent_field k) (ring_mul (laurent_field k) (laurent_const k
           c3) (ring_pow (laurent_field k) x 3))
        (ring_add (laurent_field k) (ring_mul (laurent_field k) (laurent_const
            k c2) (ring_pow (laurent_field k) x 2))
          (ring_add (laurent_field k) (ring_mul (laurent_field k)
              (laurent_const k c1) x)
            (laurent_const k c0)))) m =
           ring_sum (laurent_field k) (0..d)
            (\j. ring_mul (laurent_field k) (laurent_const k (coeff j
       (ring_pow (poly_ring k (:1))
       (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const k
           c3) (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
        (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const k
            c2) (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
          (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
              k c1) (poly_var k one))
            (poly_const k c0)))) m)))
                  (ring_pow (laurent_field k) x j))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `poly_extend (k:A ring,laurent_field k) (laurent_const k) (\i:1.
        x:((1->num)->A)#((1->num)->A)->bool)
       (ring_pow (poly_ring k (:1))
       (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
           (k:A ring) (c3:A)) (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
        (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
            (k:A ring) (c2:A)) (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
          (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
              (k:A ring) (c1:A)) (poly_var k one))
            (poly_const (k:A ring) (c0:A))))) m)` THEN
    CONJ_TAC THENL
     [ADDMP THEN
      MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`; `(:1)`;
         `laurent_const (k:A ring)`;
         `(\i:1. x:((1->num)->A)#((1->num)->A)->bool)`]
         RING_HOMOMORPHISM_POLY_EXTEND) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNIV]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
        MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_MUL th;
        POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_ADD; RING_MUL; RING_POW;
        POLY_CONST; POLY_VAR_UNIV]);
      MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`;
         `laurent_const (k:A ring)`;
         `(\i:1. x:((1->num)->A)#((1->num)->A)->bool)`;
         `(ring_pow (poly_ring k (:1))
       (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
           (k:A ring) (c3:A)) (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
        (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
            (k:A ring) (c2:A)) (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
          (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1)) (poly_const
              (k:A ring) (c1:A)) (poly_var k one))
            (poly_const (k:A ring) (c0:A))))) m)`; `d:num`] LDV_EXT_LE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN CONJ_TAC THENL [MEMB_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `3 * m` THEN
        ASM_SIMP_TAC[LDV_GDEG];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]) in
  let LDV_SVRING = prove
   (`!r:(((1->num)->A)#((1->num)->A)->bool)ring.
       !u w h d p xq bq iuq uq up.
         u IN ring_carrier r /\ w IN ring_carrier r /\ h IN ring_carrier r /\
         d IN ring_carrier r /\ p IN ring_carrier r /\ xq IN ring_carrier r /\
         bq IN ring_carrier r /\ iuq IN ring_carrier r /\
         uq IN ring_carrier r /\ up IN ring_carrier r /\
         ring_mul r p h = ring_1 r /\ ring_mul r xq bq = ring_1 r /\
         ring_mul r iuq uq = ring_1 r /\ uq = ring_mul r u up /\
         ring_mul r w u = d
         ==> ring_mul r (ring_mul r p (ring_mul r xq iuq))
               (ring_mul r uq (ring_mul r bq h)) = ring_1 r /\
             ring_mul r w (ring_mul r uq (ring_mul r bq h)) =
             ring_mul r h (ring_mul r up (ring_mul r bq d))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN RING_TAC) in
  let LDV_SV =
    let G1 = prove
     (`!r:A ring a b e. a IN ring_carrier r /\ b IN ring_carrier r /\
          e IN ring_carrier r /\ ring_mul r b e = ring_1 r /\ ring_mul r a b = b
          ==> a = ring_1 r`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `a = ring_mul r (ring_mul r a b) (e:A)` SUBST1_TAC THENL
       [UNDISCH_TAC `ring_mul r b e = ring_1 (r:A ring)` THEN
        POP_ASSUM(K ALL_TAC) THEN RING_TAC;
        ASM_REWRITE_TAC[]]) in
    prove
   (`!(k:A ring) q a1 a3 (x:((1->num)->A)#((1->num)->A)->bool) y w X.
       field k /\ prime q /\ ring_char k = q /\ ~(q = 2) /\
       a1 IN ring_carrier k /\ a3 IN ring_carrier k /\
       x IN ring_carrier(laurent_field k) /\ y IN ring_carrier(laurent_field k)
           /\
       w IN ring_carrier(laurent_field k) /\ X IN ring_carrier(laurent_field k)
           /\
       ring_mul (laurent_field k) X x = ring_1(laurent_field k) /\
       laurent_coeff k (--(&2)) x = ring_1 k /\
       (!n. n < --(&2) ==> laurent_coeff k n x = ring_0 k) /\
       laurent_coeff k (--(&3)) y = ring_neg k (ring_1 k) /\
       (!n. n < --(&3) ==> laurent_coeff k n y = ring_0 k) /\
       ring_mul (laurent_field k) w
        (ring_add (laurent_field k) (ring_add (laurent_field k) (ring_mul
            (laurent_field k) (ring_of_num (laurent_field k) 2) y)
          (ring_mul (laurent_field k) (laurent_const k a1) x)) (laurent_const k
              a3)) = laurent_deriv k x
       ==> ?s v. s IN ring_carrier(laurent_field k) /\
                 v IN ring_carrier(laurent_field k) /\
                 laurent_coeff k (&1) s = ring_1 k /\
                 (!n. n < &1 ==> laurent_coeff k n s = ring_0 k) /\
                 ring_mul (laurent_field k) (ring_pow (laurent_field k) s q) v =
                 ring_1(laurent_field k) /\
                 ring_mul (laurent_field k) w v =
                 ring_mul (laurent_field k)
                  (laurent_const k (ring_inv k (ring_neg k (ring_of_num k 2))))
                  (ring_mul (laurent_field k)
                    (ring_pow (laurent_field k)
                      (ring_add (laurent_field k) (ring_add (laurent_field k)
                          (ring_mul (laurent_field k) (ring_of_num
                              (laurent_field k) 2) y)
          (ring_mul (laurent_field k) (laurent_const k a1) x)) (laurent_const k
              a3)) (q - 1))
                    (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
                      (laurent_deriv k x)))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `(u:((1->num)->A)#((1->num)->A)->bool) = (ring_add
        (laurent_field (k:A ring)) (ring_add (laurent_field k) (ring_mul
            (laurent_field k) (ring_of_num (laurent_field k) 2) y)
          (ring_mul (laurent_field k) (laurent_const k a1) x)) (laurent_const k
              a3))` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`;
        `x:((1->num)->A)#((1->num)->A)->bool`;
            `y:((1->num)->A)#((1->num)->A)->bool`] LDV_UC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] LDV_TWO_NZ) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] LDV_FROB2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ABBREV_TAC `t = ring_neg k (ring_of_num k 2):A` THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier k /\ ~(t = ring_0 k)` STRIP_ASSUME_TAC
        THENL
     [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RING_NEG; RING_OF_NUM; RING_NEG_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:((1->num)->A)#((1->num)->A)->bool) IN
        ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
          CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(u:((1->num)->A)#((1->num)->A)->bool = ring_0(laurent_field
        k))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `laurent_coeff k (--(&3))
          (u:((1->num)->A)#((1->num)->A)->bool) = t` THEN
      ASM_SIMP_TAC[LRF_COEFF_0];
      ALL_TAC] THEN
    ABBREV_TAC `iu = ring_inv (laurent_field k)
        (u:((1->num)->A)#((1->num)->A)->bool)` THEN
    SUBGOAL_THEN `(iu:((1->num)->A)#((1->num)->A)->bool) IN
        ring_carrier(laurent_field k) /\
                  ring_mul (laurent_field k) iu u = ring_1(laurent_field k)`
      STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "iu" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
    ABBREV_TAC `C = laurent_const k (t:A)` THEN
    ABBREV_TAC `h = laurent_const k (ring_inv k (t:A))` THEN
    SUBGOAL_THEN `(C:((1->num)->A)#((1->num)->A)->bool) IN
        ring_carrier(laurent_field k) /\
                  (h:((1->num)->A)#((1->num)->A)->bool) IN
                      ring_carrier(laurent_field k)`
      STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["C"; "h"] THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (laurent_field k) C
        (ring_mul (laurent_field k) x (iu:((1->num)->A)#((1->num)->A)->bool))`;
      `ring_mul (laurent_field k) (ring_pow (laurent_field k)
          (u:((1->num)->A)#((1->num)->A)->bool) q)
        (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q) h)`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `laurent_coeff k (--(&2)) (ring_mul (laurent_field k) C x) = (t:A) /\
        (!n. n < --(&2)
             ==> laurent_coeff k n (ring_mul (laurent_field k) C x) = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "C" THEN
        ASM_SIMP_TAC[LDV_COEFF_CONST_MUL; RING_MUL_RID; RING_MUL_RZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field k)
         (ring_mul (laurent_field k) C (ring_mul (laurent_field k) x iu)) u =
        ring_mul (laurent_field k) C (x:((1->num)->A)#((1->num)->A)->bool)`
            ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL; RING_MUL_RID]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ring_mul (laurent_field k) C (ring_mul (laurent_field k) x
            (iu:((1->num)->A)#((1->num)->A)->bool))`;
        `u:((1->num)->A)#((1->num)->A)->bool`; `ring_mul (laurent_field k) C
            (x:((1->num)->A)#((1->num)->A)->bool)`;
        `--(&3):int`; `--(&2):int`] LDV_LOW) THEN
      ASM_SIMP_TAC[RING_MUL; INT_ARITH `--(&2) - --(&3):int = &1`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC G1 THEN
      EXISTS_TAC `t:A` THEN EXISTS_TAC `ring_inv k (t:A)` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
      MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (ring_pow (laurent_field k)
         (C:((1->num)->A)#((1->num)->A)->bool) q) h =
      ring_1(laurent_field k)` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["C"; "h"] THEN
      FIRST_ASSUM(fun th ->
        let hp = MATCH_MP RING_HOMOMORPHISM_POW th
        and hm = MATCH_MP RING_HOMOMORPHISM_MUL th
        and h1 = MATCH_MP RING_HOMOMORPHISM_1 th in
        SIMP_TAC[GSYM hp; GSYM hm; RING_INV; RING_POW;
                 ASSUME `(t:A) IN ring_carrier k`] THEN
        ASM_SIMP_TAC[FIELD_MUL_RINV; h1]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (laurent_field k) x
        (X:((1->num)->A)#((1->num)->A)->bool) =
                  ring_1(laurent_field k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (ring_pow (laurent_field k)
         (x:((1->num)->A)#((1->num)->A)->bool) q)
        (ring_pow (laurent_field k) X q) = ring_1(laurent_field k) /\
      ring_mul (laurent_field k) (ring_pow (laurent_field k) iu q)
        (ring_pow (laurent_field k) u q) = ring_1(laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) u q =
      ring_mul (laurent_field k) u (ring_pow (laurent_field k)
          (u:((1->num)->A)#((1->num)->A)->bool) (q - 1))`
    ASSUME_TAC THENL
     [MP_TAC(ARITH_RULE `~(q = 0) ==> q = SUC(q - 1)`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      REWRITE_TAC[ring_pow];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `u:((1->num)->A)#((1->num)->A)->bool`;
            `w:((1->num)->A)#((1->num)->A)->bool`;
                `h:((1->num)->A)#((1->num)->A)->bool`;
      `laurent_deriv k (x:((1->num)->A)#((1->num)->A)->bool)`;
      `ring_pow (laurent_field k) (C:((1->num)->A)#((1->num)->A)->bool) q`;
      `ring_pow (laurent_field k) (x:((1->num)->A)#((1->num)->A)->bool) q`;
      `ring_pow (laurent_field k) (X:((1->num)->A)#((1->num)->A)->bool) q`;
      `ring_pow (laurent_field k) (iu:((1->num)->A)#((1->num)->A)->bool) q`;
      `ring_pow (laurent_field k) (u:((1->num)->A)#((1->num)->A)->bool) q`;
      `ring_pow (laurent_field k) (u:((1->num)->A)#((1->num)->A)->bool) (q -
          1)`] LDV_SVRING) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; LAURENT_DERIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL]) in
  let LDV_RESSUM = prove
   (`!(k:A ring) q (x:((1->num)->A)#((1->num)->A)->bool) X (g:num->A).
       field k /\ prime q /\ ring_char k = q /\
       x IN ring_carrier(laurent_field k) /\
       X IN ring_carrier(laurent_field k) /\
       ring_mul (laurent_field k) X x = ring_1(laurent_field k) /\
       laurent_coeff k (--(&2)) x = ring_1 k /\
       (!n. n < --(&2) ==> laurent_coeff k n x = ring_0 k) /\
       (!j. g j IN ring_carrier k)
       ==> laurent_coeff k (--(&1))
            (ring_mul (laurent_field k)
              (ring_sum (laurent_field k) (0..2 * q - 2)
                (\j. ring_mul (laurent_field k) (laurent_const k (g j))
                       (ring_pow (laurent_field k) x j)))
              (ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
                (laurent_deriv k x))) =
           ring_mul k (g (q - 1)) (ring_of_int k (--(&2)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ABBREV_TAC `E = ring_mul (laurent_field k) (ring_pow (laurent_field k) X q)
                      (laurent_deriv k (x:((1->num)->A)#((1->num)->A)->bool))`
                          THEN
    SUBGOAL_THEN `(E:((1->num)->A)#((1->num)->A)->bool) IN
        ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN ASM_SIMP_TAC[RING_MUL; RING_POW; LAURENT_DERIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `\j. ring_mul (laurent_field k) (laurent_const k ((g:num->A) j))
             (ring_pow (laurent_field k) (x:((1->num)->A)#((1->num)->A)->bool)
                 j)`;
      `E:((1->num)->A)#((1->num)->A)->bool`; `0..2 * q - 2`] RING_SUM_RMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW]; ALL_TAC]
        THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `--(&1):int`;
      `\j. ring_mul (laurent_field k)
             (ring_mul (laurent_field k) (laurent_const k ((g:num->A) j))
               (ring_pow (laurent_field k)
                   (x:((1->num)->A)#((1->num)->A)->bool) j)) E`;
      `2 * q - 2`] LAURENT_COEFF_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum k (0..2 * q - 2)
      (\j. if j = q - 1 then ring_mul k ((g:num->A) (q - 1))
                               (ring_of_int k (--(&2)))
           else ring_0 k)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; LDV_COEFF_CONST_MUL;
                   RING_MUL] THEN
      EXPAND_TAC "E" THEN ASM_SIMP_TAC[LDV_RES_TERM] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG; RING_MUL; RING_OF_INT;
                   ARITH_RULE `0 <= q - 1 /\ q - 1 <= 2 * q - 2`]]) in
  let MEMB_TAC = REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB
      ORELSE
      MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC
          RING_NEG) THEN
      REPEAT CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_0; RING_1; RING_ADD; RING_SUB; RING_MUL;
        RING_POW; RING_NEG;
      POLY_CONST; POLY_VAR_UNIV] in
  let LPOLY = prove
   (`!(f:A ring) x. x IN ring_carrier(poly_ring f (:1)) ==> ring_polynomial f
       x`,
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN (MESON_TAC[] ORELSE
        SIMP_TAC[])) in
  let LCO = prove
   (`!(f:A ring) p i. p IN ring_carrier(poly_ring f (:1)) ==> coeff i p IN
       ring_carrier f`,
    MESON_TAC[LPOLY; COEFF_IN_CARRIER; COEFF_IN_CARRIER_ALT;
        RING_POLYNOMIAL_IMP_POWERSERIES]) in
  let G2 = prove
   (`!r (a:A) t i. a IN ring_carrier r /\ t IN ring_carrier r /\
       i IN ring_carrier r /\ ring_mul r i t = ring_1 r
       ==> ring_mul r i (ring_mul r a t) = a`,
    REPEAT STRIP_TAC THEN UNDISCH_TAC `ring_mul r i t = ring_1 (r:A ring)` THEN
    RING_TAC) in
  prove
 (`!(k:A ring) q a1 a2 a3 a4 a6 (x:((1->num)->A)#((1->num)->A)->bool) y w.
        field k /\ prime q /\ ring_char k = q /\ ~(q = 2) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x IN ring_carrier(laurent_field k) /\
        y IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ring_add (laurent_field k)
         (ring_add (laurent_field k) (ring_pow (laurent_field k) y 2)
           (ring_mul (laurent_field k)
             (ring_mul (laurent_field k) (laurent_const k a1) x) y))
         (ring_mul (laurent_field k) (laurent_const k a3) y) =
        ring_add (laurent_field k)
         (ring_add (laurent_field k)
           (ring_add (laurent_field k) (ring_pow (laurent_field k) x 3)
             (ring_mul (laurent_field k) (laurent_const k a2)
               (ring_pow (laurent_field k) x 2)))
           (ring_mul (laurent_field k) (laurent_const k a4) x))
         (laurent_const k a6) /\
        laurent_coeff k (--(&2)) x = ring_1 k /\
        (!n. n < --(&2) ==> laurent_coeff k n x = ring_0 k) /\
        laurent_coeff k (--(&3)) y = ring_neg k (ring_1 k) /\
        (!n. n < --(&3) ==> laurent_coeff k n y = ring_0 k) /\
        ring_mul (laurent_field k) w
         (ring_add (laurent_field k)
           (ring_add (laurent_field k)
             (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 2) y)
             (ring_mul (laurent_field k) (laurent_const k a1) x))
           (laurent_const k a3)) =
        laurent_deriv k x
        ==> laurent_coeff k (&q - &1) w =
            ec_hasse_invariant q (k,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
  SUBGOAL_THEN `~(x:((1->num)->A)#((1->num)->A)->bool = ring_0(laurent_field
      k))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `laurent_coeff k (--(&2))
       (x:((1->num)->A)#((1->num)->A)->bool) = ring_1 k` THEN
    ASM_SIMP_TAC[LRF_COEFF_0] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC]
        THEN
  ABBREV_TAC `X = ring_inv (laurent_field k)
      (x:((1->num)->A)#((1->num)->A)->bool)` THEN
  SUBGOAL_THEN `(X:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(laurent_field k) /\
    ring_mul (laurent_field k) X x = ring_1(laurent_field k)` STRIP_ASSUME_TAC
        THENL
   [EXPAND_TAC "X" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `a1:A`; `a3:A`;
      `x:((1->num)->A)#((1->num)->A)->bool`;
          `y:((1->num)->A)#((1->num)->A)->bool`;
                 `w:((1->num)->A)#((1->num)->A)->bool`;
                     `X:((1->num)->A)#((1->num)->A)->bool`] LDV_SV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:((1->num)->A)#((1->num)->A)->bool` (X_CHOOSE_THEN
      `v:((1->num)->A)#((1->num)->A)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`;
      `x:((1->num)->A)#((1->num)->A)->bool`;
          `y:((1->num)->A)#((1->num)->A)->bool`] LDV_UC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`] LDV_DXC)
      THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] LDV_TWO_NZ) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
  SUBGOAL_THEN `(ring_add (laurent_field k) (ring_add (laurent_field k)
      (ring_mul (laurent_field k) (ring_of_num (laurent_field k) 2)
          (y:((1->num)->A)#((1->num)->A)->bool))
        (ring_mul (laurent_field k) (laurent_const k a1) x)) (laurent_const k
            a3)) IN ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN CONJ_TAC)
       THEN
    ASM_SIMP_TAC[RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`; `(ring_add
      (laurent_field k) (ring_add (laurent_field k) (ring_mul (laurent_field k)
          (ring_of_num (laurent_field k) 2)
              (y:((1->num)->A)#((1->num)->A)->bool))
        (ring_mul (laurent_field k) (laurent_const k a1) x)) (laurent_const k
            a3))`; `laurent_deriv k (x:((1->num)->A)#((1->num)->A)->bool)`;
                 `--(&3):int`; `--(&3):int`] LDV_LOW) THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; INT_SUB_REFL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `w:((1->num)->A)#((1->num)->A)->bool`;
      `s:((1->num)->A)#((1->num)->A)->bool`;
          `v:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_NEG1_MUL_INV_POW_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]
      THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `x:((1->num)->A)#((1->num)->A)->bool`;
                 `y:((1->num)->A)#((1->num)->A)->bool`] LDV_USQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `(ring_add (laurent_field k)
      (ring_add (laurent_field k) (ring_mul (laurent_field k) (ring_of_num
          (laurent_field k) 2) (y:((1->num)->A)#((1->num)->A)->bool))
        (ring_mul (laurent_field k) (laurent_const k a1) x)) (laurent_const k
            a3))`; `(ring_add (laurent_field k) (ring_mul (laurent_field k)
                (laurent_const k (ring_of_num k 4)) (ring_pow (laurent_field k)
                    (x:((1->num)->A)#((1->num)->A)->bool) 3))
      (ring_add (laurent_field k) (ring_mul (laurent_field k) (laurent_const k
          (ec_b2(k,a1,a2,a3,a4,a6))) (ring_pow (laurent_field k) x 2))
        (ring_add (laurent_field k) (ring_mul (laurent_field k) (laurent_const
            k (ring_mul k (ring_of_num k 2) (ec_b4(k,a1,a2,a3,a4,a6)))) x)
          (laurent_const k (ec_b6(k,a1,a2,a3,a4,a6))))))`; `q:num`]
              LDV_POW_HALF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(ring_of_num k 4):A`;
      `(ec_b2(k,a1,a2,a3,a4,a6)):A`; `(ring_mul k (ring_of_num k 2)
          (ec_b4(k,a1,a2,a3,a4,a6))):A`; `(ec_b6(k,a1,a2,a3,a4,a6)):A`;
    `(q - 1) DIV 2`; `x:((1->num)->A)#((1->num)->A)->bool`; `2 * q - 2`]
        LDV_EVALG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_MUL; ec_b2; ec_b4; ec_b6; RING_ADD;
       RING_POW] THEN
    MATCH_MP_TAC(ARITH_RULE `!a. 2 * a <= q - 1 ==> 3 * a <= 2 * q - 2`) THEN
    REWRITE_TAC[DIV_MUL_LE];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `q:num`;
      `x:((1->num)->A)#((1->num)->A)->bool`;
          `X:((1->num)->A)#((1->num)->A)->bool`;
    `\j. coeff j (ring_pow (poly_ring (k:A ring) (:1)) (ring_add (poly_ring
        (k:A ring) (:1)) (ring_mul (poly_ring (k:A ring) (:1)) (poly_const k
            (ring_of_num k 4)) (ring_pow (poly_ring (k:A ring) (:1)) (poly_var
                k one) 3))
      (ring_add (poly_ring (k:A ring) (:1)) (ring_mul (poly_ring (k:A ring)
          (:1)) (poly_const k (ec_b2(k,a1,a2,a3,a4,a6))) (ring_pow (poly_ring
              (k:A ring) (:1)) (poly_var k one) 2))
        (ring_add (poly_ring (k:A ring) (:1)) (ring_mul (poly_ring (k:A ring)
            (:1)) (poly_const k (ring_mul k (ring_of_num k 2)
                (ec_b4(k,a1,a2,a3,a4,a6)))) (poly_var k one))
          (poly_const k (ec_b6(k,a1,a2,a3,a4,a6)))))) ((q - 1) DIV 2))`]
              LDV_RESSUM)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LCO THEN MEMB_TAC THEN REWRITE_TAC[ec_b2; ec_b4;
       ec_b6] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ec_hasse_invariant] THEN
  LDV_LCSTEP_TAC [RING_INV; RING_NEG; RING_OF_NUM; RING_MUL; RING_POW; RING_SUM;
                  LAURENT_DERIV] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC G2 THEN
  ASM_SIMP_TAC[RING_INV; RING_NEG; RING_OF_NUM; FIELD_MUL_LINV; RING_NEG_EQ_0]
      THEN
  MATCH_MP_TAC LCO THEN MEMB_TAC THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_OF_NUM]);;
