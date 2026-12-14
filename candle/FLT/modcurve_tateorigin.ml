(* ========================================================================= *)
(* The Tate curve origin over Laurent series. Over a field k, with L =       *)
(* laurent_field k and t its uniformizer: the coefficients of c t^j / (1 - c *)
(* t^j)^2 and of (c t^j)^2 / (1 - c t^j)^3. With K = laurent_field k (the    *)
(* q-Laurent series) and L2 = laurent_field K: the series                    *)
(* modular_tateoriginx k and modular_tateoriginy k in L2 (the coefficients   *)
(* sit in the field K) and (1 + t) DX = 2 Y + X.                             *)
(* Then the Tate base curve over laurent_field k, the q-adic absolute value  *)
(* laurent_qabs k on laurent_field k with sums of Laurent series for it.     *)
(* Then the toric point on the Tate base curve, the Tate equation of the     *)
(* origin series and, for k a field of characteristic q an odd prime, Hasse  *)
(* invariant 1 for the Tate curve over laurent_field k.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 20 theorems of this file are kept.  *)

needs "FLT/modcurve_laurentderiv.ml";;
needs "FLT/modcurve_tateslots.ml";;
needs "FLT/localfield_topology.ml";;
needs "FLT/padics_state.ml";;
needs "FLT/modcurve_tatecusps.ml";;

(* ------------------------------------------------------------------------- *)
(* Geometric series in t: INT_NONNEG_DIVISION (i = (i div j) j + i rem j),   *)
(* LAURENT_ONE_SUB_SINGLE_MUL_OF (multiplying by 1 - c t^j subtracts the     *)
(* shifted coefficients) and LAURENT_SINGLE_DIV_ONE_SUB_SQ_COEFF (a series   *)
(* with these coefficients is c t^j / (1 - c t^j)^2), then the two           *)
(* quotients.                                                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ONE_SUB_SINGLE_MUL_OF =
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
  let LD5_COEFF_ZMUL = prove
   (`!(k:A ring) (c:A) (j:num) (w:((1->num)->A)#((1->num)->A)->bool) (i:int).
          field k /\ c IN ring_carrier k /\ w IN ring_carrier(laurent_field k)
          ==> laurent_coeff k i
               (ring_mul (laurent_field k)
                 (ring_mul (laurent_field k) (laurent_const k c)
                   (ring_pow (laurent_field k) (laurent_t k) j)) w) =
              ring_mul k c (laurent_coeff k (i - &j) w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_const k c IN ring_carrier(laurent_field (k:A ring)) /\
      laurent_t k IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_CONST; LRF_BASICS]; ALL_TAC]
      THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_MUL; LDV_COEFF_CONST_MUL;
                 LAURENT_COEFF_MUL_T_POW]) in
  let LD5_RING1 = prove
   (`!(r:B ring) x y.
          x IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_mul r (ring_sub r (ring_1 r) x) y =
              ring_sub r y (ring_mul r x y)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  prove
   (`!(k:A ring) (c:A) (j:num) (f:int->A) (g:int->A).
          field k /\ c IN ring_carrier k /\ (!i. f i IN ring_carrier k) /\
          (!i. i < &0 ==> f i = ring_0 k) /\
          (!i. g i = ring_sub k (f i) (ring_mul k c (f (i - &j))))
          ==> ring_mul (laurent_field k)
               (ring_sub (laurent_field k) (ring_1 (laurent_field k))
                 (ring_mul (laurent_field k) (laurent_const k c)
                   (ring_pow (laurent_field k) (laurent_t k) j)))
               (laurent_of k f) =
              laurent_of k g`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:int->A`; `&0:int`] LAURENT_OF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(!i. (g:int->A) i IN ring_carrier k) /\
                  (!i. i < &0 ==> (g:int->A) i = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(i:int) - &j < &0` (fun th -> ASM_SIMP_TAC[th]) THENL
       [POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `g:int->A`; `&0:int`] LAURENT_OF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (laurent_const k c)
        (ring_pow (laurent_field k) (laurent_t k) j) IN
      ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[LAURENT_CONST] THEN
      MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[LRF_BASICS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LD5_RING1] THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ)
      THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[RING_SUB; RING_MUL]; ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN
    REWRITE_TAC[ring_sub] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG; RING_MUL;
                 LD5_COEFF_ZMUL] THEN
    REWRITE_TAC[ring_sub]);;

(* ------------------------------------------------------------------------- *)
(* The Tate origin X and Y: the coefficient n of X is t^-2 + t^-1 for n < 0  *)
(* and, for n >= 0, the q-series with coefficient sum over the divisors e    *)
(* of m of e (binom(e,n) + (-1)^n binom(e+n-1,n)), less 2 sigma(m) for n =   *)
(* 0; Y likewise. Then (1 + t) DX = 2 Y + X, coefficientwise: (n + 1)        *)
(* X_(n+1) + n X_n = 2 Y_n + X_n.                                            *)
(* ------------------------------------------------------------------------- *)

let modular_tateoriginx = new_definition
 `modular_tateoriginx (k:A ring) =
        laurent_of (laurent_field k)
         (\n:int.
            if n = -- &2 \/ n = -- &1 then ring_1 (laurent_field k)
            else if n < &0 then ring_0 (laurent_field k)
            else laurent_of k
                  (\m:int.
                     if &0 < m
                     then ring_sub k
                           (ring_sum k {e | e divides num_of_int m}
                             (\e. ring_mul k (ring_of_num k e)
                                   (ring_add k
                                     (ring_of_num k (binom(e,num_of_int n)))
                                     (ring_mul k
                                       (ring_pow k (ring_neg k (ring_1 k))
                                          (num_of_int n))
                                       (ring_of_num k
                                         (binom((e + num_of_int n) - 1,
                                                num_of_int n)))))))
                           (if n = &0
                            then ring_mul k (ring_of_num k 2)
                                  (ring_sum k {e | e divides num_of_int m}
                                    (\e. ring_of_num k e))
                            else ring_0 k)
                     else ring_0 k))`;;

let modular_tateoriginy = new_definition
 `modular_tateoriginy (k:A ring) =
        laurent_of (laurent_field k)
         (\n:int.
            if n = -- &3 \/ n = -- &1
            then ring_neg (laurent_field k) (ring_1 (laurent_field k))
            else if n = -- &2
            then ring_neg (laurent_field k) (ring_of_num (laurent_field k) 2)
            else if n < &0 then ring_0 (laurent_field k)
            else laurent_of k
                  (\m:int.
                     if &0 < m
                     then ring_add k
                           (ring_sum k {e | e divides num_of_int m}
                             (\e. ring_sub k
                                   (ring_mul k (ring_of_num k (binom(e,2)))
                                     (ring_of_num k (binom(e,num_of_int n))))
                                   (ring_mul k (ring_of_num k (binom(e + 1,2)))
                                     (ring_mul k
                                       (ring_pow k (ring_neg k (ring_1 k))
                                          (num_of_int n))
                                       (ring_of_num k
                                         (binom((e + num_of_int n) - 1,
                                                num_of_int n)))))))
                           (if n = &0
                            then ring_sum k {e | e divides num_of_int m}
                                  (\e. ring_of_num k e)
                            else ring_0 k)
                     else ring_0 k))`;;

let MODULAR_TATEORIGINX_DERIV =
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
  let LD5_COEFF_ZMUL = prove
   (`!(k:A ring) (c:A) (j:num) (w:((1->num)->A)#((1->num)->A)->bool) (i:int).
          field k /\ c IN ring_carrier k /\ w IN ring_carrier(laurent_field k)
          ==> laurent_coeff k i
               (ring_mul (laurent_field k)
                 (ring_mul (laurent_field k) (laurent_const k c)
                   (ring_pow (laurent_field k) (laurent_t k) j)) w) =
              ring_mul k c (laurent_coeff k (i - &j) w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_const k c IN ring_carrier(laurent_field (k:A ring)) /\
      laurent_t k IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_CONST; LRF_BASICS]; ALL_TAC]
      THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_MUL; LDV_COEFF_CONST_MUL;
                 LAURENT_COEFF_MUL_T_POW]) in
  let LD5_BINOM_SUC2 = prove
   (`!n. binom(SUC n,2) = n + binom(n,2)`,
    GEN_TAC THEN REWRITE_TAC[ARITH_RULE `2 = SUC 1`; binom; BINOM_1] THEN
    ARITH_TAC) in
  let LD5_COEFF_INTMUL = prove
   (`!(k:A ring) (a:int) (z:((1->num)->A)#((1->num)->A)->bool) (i:int).
          field k /\ z IN ring_carrier(laurent_field k)
          ==> laurent_coeff k i
               (ring_mul (laurent_field k) (ring_of_int (laurent_field k) a) z)
                 =
              ring_mul k (ring_of_int k a) (laurent_coeff k i z)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_int (laurent_field k) a =
                  laurent_const k (ring_of_int k a:A)` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`; `laurent_const (k:A
       ring)`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      ASM_SIMP_TAC[LAURENT_CONST] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM
        th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k a:A`; `0`;
                   `z:((1->num)->A)#((1->num)->A)->bool`; `i:int`]
                     LD5_COEFF_ZMUL) THEN
    ASM_SIMP_TAC[RING_OF_INT; ring_pow; RING_MUL_RID; LAURENT_CONST;
      INT_SUB_RZERO]) in
  let LD5_LOF_POS = prove
   (`!(k:A ring) (f:int->A).
          field k /\ (!m. &0 < m ==> f m IN ring_carrier k)
          ==> laurent_of k (\m. if &0 < m then f m else ring_0 k) IN
              ring_carrier(laurent_field k) /\
              !m. laurent_coeff k m
                    (laurent_of k (\m. if &0 < m then f m else ring_0 k)) =
                  (if &0 < m then f m else ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\m:int. if &0 < m then (f:int->A) m else ring_0
      k`;
                   `&1:int`] LAURENT_OF) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `m:int` THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      DISCH_TAC THEN SUBGOAL_THEN `~(&0:int < m)` (fun th -> REWRITE_TAC[th])
        THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC]) in
  let LD5_XC = prove
   (`!(k:A ring).
          field k
          ==> modular_tateoriginx k IN ring_carrier(laurent_field(laurent_field
            k)) /\
              !n. laurent_coeff (laurent_field k) n (modular_tateoriginx k) =
              if n = -- &2 \/ n = -- &1 then ring_1 (laurent_field k)
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_sub k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_mul k (ring_of_num k e)
                                     (ring_add k
                                       (ring_of_num k (binom(e,num_of_int n)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_mul k (ring_of_num k 2)
                                    (ring_sum k {e | e divides num_of_int m}
                                      (\e. ring_of_num k e))
                              else ring_0 k)
                       else ring_0 k)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `\n:int.
              if n = -- &2 \/ n = -- &1 then ring_1 (laurent_field (k:A ring))
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_sub k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_mul k (ring_of_num k e)
                                     (ring_add k
                                       (ring_of_num k (binom(e,num_of_int n)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_mul k (ring_of_num k 2)
                                    (ring_sum k {e | e divides num_of_int m}
                                      (\e. ring_of_num k e))
                              else ring_0 k)
                       else ring_0 k)`; `-- &3:int`] LAURENT_OF) THEN
    REWRITE_TAC[GSYM modular_tateoriginx] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `n:int` THENL
     [REPEAT COND_CASES_TAC THEN ASM_CASES_TAC `n:int = &0` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LD5_LOF_POS; RING_SUB; RING_ADD; RING_SUM; RING_MUL;
                   RING_OF_NUM; RING_NEG; RING_1; RING_0];
      DISCH_TAC THEN
      SUBGOAL_THEN `~(n = -- &3) /\ ~(n = -- &2) /\ ~(n = -- &1) /\ (n:int) <
        &0`
      STRIP_ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ASM_REWRITE_TAC[]]]) in
  let LD5_YC = prove
   (`!(k:A ring).
          field k
          ==> modular_tateoriginy k IN ring_carrier(laurent_field(laurent_field
            k)) /\
              !n. laurent_coeff (laurent_field k) n (modular_tateoriginy k) =
              if n = -- &3 \/ n = -- &1
              then ring_neg (laurent_field k) (ring_1 (laurent_field k))
              else if n = -- &2
              then ring_neg (laurent_field k) (ring_of_num (laurent_field k) 2)
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_add k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_sub k
                                     (ring_mul k (ring_of_num k (binom(e,2)))
                                       (ring_of_num k (binom(e,num_of_int n))))
                                     (ring_mul k (ring_of_num k (binom(e +
                                       1,2)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_sum k {e | e divides num_of_int m}
                                    (\e. ring_of_num k e)
                              else ring_0 k)
                       else ring_0 k)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `\n:int.
              if n = -- &3 \/ n = -- &1
              then ring_neg (laurent_field (k:A ring)) (ring_1 (laurent_field
                k))
              else if n = -- &2
              then ring_neg (laurent_field k) (ring_of_num (laurent_field k) 2)
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_add k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_sub k
                                     (ring_mul k (ring_of_num k (binom(e,2)))
                                       (ring_of_num k (binom(e,num_of_int n))))
                                     (ring_mul k (ring_of_num k (binom(e +
                                       1,2)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_sum k {e | e divides num_of_int m}
                                    (\e. ring_of_num k e)
                              else ring_0 k)
                       else ring_0 k)`; `-- &3:int`] LAURENT_OF) THEN
    REWRITE_TAC[GSYM modular_tateoriginy] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `n:int` THENL
     [REPEAT COND_CASES_TAC THEN ASM_CASES_TAC `n:int = &0` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LD5_LOF_POS; RING_SUB; RING_ADD; RING_SUM; RING_MUL;
                   RING_OF_NUM; RING_NEG; RING_1; RING_0];
      DISCH_TAC THEN
      SUBGOAL_THEN `~(n = -- &3) /\ ~(n = -- &2) /\ ~(n = -- &1) /\ (n:int) <
        &0`
      STRIP_ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ASM_REWRITE_TAC[]]]) in
  let LD5_RING7 = prove
   (`!(r:B ring) y.
          y IN ring_carrier r
          ==> ring_mul r (ring_of_num r 2) y = ring_add r y y`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let LD5_RING8 = prove
   (`!(r:B ring) t d.
          t IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_mul r (ring_add r (ring_1 r) t) d =
              ring_add r d (ring_mul r (ring_pow r t 1) d)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let LD5_C3RED = prove
   (`!(k:A ring).
          field k /\
          (!n. ring_add (laurent_field k)
                (ring_mul (laurent_field k) (ring_of_int (laurent_field k) (n +
                  &1))
                  (laurent_coeff (laurent_field k) (n + &1) (modular_tateoriginx
                    k)))
                (ring_mul (laurent_field k) (ring_of_int (laurent_field k) n)
                  (laurent_coeff (laurent_field k) n (modular_tateoriginx k))) =
               ring_add (laurent_field k)
                (ring_add (laurent_field k)
                  (laurent_coeff (laurent_field k) n (modular_tateoriginy k))
                  (laurent_coeff (laurent_field k) n (modular_tateoriginy k)))
                (laurent_coeff (laurent_field k) n (modular_tateoriginx k)))
          ==> ring_mul (laurent_field(laurent_field k))
               (ring_add (laurent_field(laurent_field k))
                 (ring_1 (laurent_field(laurent_field k)))
                 (laurent_t (laurent_field k)))
               (laurent_deriv (laurent_field k) (modular_tateoriginx k)) =
              ring_add (laurent_field(laurent_field k))
               (ring_mul (laurent_field(laurent_field k))
                 (ring_of_num (laurent_field(laurent_field k)) 2)
                 (modular_tateoriginy k))
               (modular_tateoriginx k)`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring)) /\
                  field(laurent_field(laurent_field(k:A ring)))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_tateoriginx (k:A ring) IN
        ring_carrier(laurent_field(laurent_field k)) /\
      modular_tateoriginy k IN ring_carrier(laurent_field(laurent_field k)) /\
      laurent_t(laurent_field k) IN ring_carrier(laurent_field(laurent_field
        k))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LD5_XC; LD5_YC; LRF_BASICS]; ALL_TAC]
      THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `modular_tateoriginx(k:A ring)`]
      LAURENT_DERIV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LD5_RING7; LD5_RING8] THEN
    MATCH_MP_TAC(ISPEC `laurent_field(k:A ring)` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW] THEN X_GEN_TAC `n:int` THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_MUL_T_POW; RING_POW; RING_MUL;
                 RING_ADD] THEN
    ASM_REWRITE_TAC[INT_ARITH `(n - &1) + &1:int = n`]) in
  let LD5_RING9 = prove
   (`!(r:B ring) x0.
          x0 IN ring_carrier r
          ==> ring_add r (ring_mul r (ring_of_int r (-- &2)) (ring_1 r))
                         (ring_mul r (ring_of_int r (-- &3)) (ring_0 r)) =
              ring_add r (ring_add r (ring_neg r (ring_1 r)) (ring_neg r (ring_1
                r)))
                         (ring_0 r) /\
              ring_add r (ring_mul r (ring_of_int r (-- &1)) (ring_1 r))
                         (ring_mul r (ring_of_int r (-- &2)) (ring_1 r)) =
              ring_add r (ring_add r (ring_neg r (ring_of_num r 2))
                                     (ring_neg r (ring_of_num r 2)))
                         (ring_1 r) /\
              ring_add r (ring_mul r (ring_of_int r (&0)) x0)
                         (ring_mul r (ring_of_int r (-- &1)) (ring_1 r)) =
              ring_add r (ring_add r (ring_neg r (ring_1 r)) (ring_neg r (ring_1
                r)))
                         (ring_1 r)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let LD5_XC_NEG = prove
   (`!(k:A ring).
          field k
          ==> laurent_coeff (laurent_field k) (-- &2) (modular_tateoriginx k) =
              ring_1 (laurent_field k) /\
              laurent_coeff (laurent_field k) (-- &1) (modular_tateoriginx k) =
              ring_1 (laurent_field k) /\
              !i. i < -- &2
                  ==> laurent_coeff (laurent_field k) i (modular_tateoriginx k)
                    =
                      ring_0 (laurent_field k)`,
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LD5_XC] THEN
    CONV_TAC INT_REDUCE_CONV THEN X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = -- &2) /\ ~(i = -- &1) /\ (i:int) < &0`
    STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ASM_REWRITE_TAC[]]) in
  let LD5_YC_NEG = prove
   (`!(k:A ring).
          field k
          ==> laurent_coeff (laurent_field k) (-- &3) (modular_tateoriginy k) =
              ring_neg (laurent_field k) (ring_1 (laurent_field k)) /\
              laurent_coeff (laurent_field k) (-- &2) (modular_tateoriginy k) =
              ring_neg (laurent_field k) (ring_of_num (laurent_field k) 2) /\
              laurent_coeff (laurent_field k) (-- &1) (modular_tateoriginy k) =
              ring_neg (laurent_field k) (ring_1 (laurent_field k)) /\
              !i. i < -- &3
                  ==> laurent_coeff (laurent_field k) i (modular_tateoriginy k)
                    =
                      ring_0 (laurent_field k)`,
    GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[LD5_YC] THEN
    CONV_TAC INT_REDUCE_CONV THEN X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = -- &3) /\ ~(i = -- &2) /\ ~(i = -- &1) /\ (i:int) < &0`
    STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ASM_REWRITE_TAC[]]) in
  let LD5_X3N_NEG = prove
   (`!(k:A ring) n.
          field k /\ n < &0
          ==> ring_add (laurent_field k)
                (ring_mul (laurent_field k) (ring_of_int (laurent_field k) (n +
                  &1))
                  (laurent_coeff (laurent_field k) (n + &1) (modular_tateoriginx
                    k)))
                (ring_mul (laurent_field k) (ring_of_int (laurent_field k) n)
                  (laurent_coeff (laurent_field k) n (modular_tateoriginx k))) =
               ring_add (laurent_field k)
                (ring_add (laurent_field k)
                  (laurent_coeff (laurent_field k) n (modular_tateoriginy k))
                  (laurent_coeff (laurent_field k) n (modular_tateoriginy k)))
                (laurent_coeff (laurent_field k) n (modular_tateoriginx k))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_tateoriginx (k:A ring) IN ring_carrier(laurent_field(laurent_field
       k))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LD5_XC]; ALL_TAC] THEN
    SUBGOAL_THEN `(n:int) < -- &3 \/ n = -- &3 \/ n = -- &2 \/ n = -- &1` MP_TAC
      THENL
     [UNDISCH_TAC `(n:int) < &0` THEN INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
     [SUBGOAL_THEN `n + &1 < -- &2 /\ n < -- &2 /\ (n:int) < -- &3`
      STRIP_ASSUME_TAC THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[LD5_XC_NEG; LD5_YC_NEG; RING_MUL_RZERO; RING_ADD_LZERO;
                   RING_OF_INT; RING_0];
      ALL_TAC; ALL_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC INT_REDUCE_CONV THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `laurent_coeff (laurent_field k) (&0)
                      (modular_tateoriginx (k:A ring))`] LD5_RING9) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; LD5_XC_NEG; LD5_YC_NEG;
                 INT_ARITH `-- &3:int < -- &2`]) in
  let LD5_RING11 = prove
   (`!(r:B ring) e p a a1 b b1 c c1 s.
          e IN ring_carrier r /\ p IN ring_carrier r /\ a IN ring_carrier r /\
          a1 IN ring_carrier r /\ b IN ring_carrier r /\ b1 IN ring_carrier r /\
          c IN ring_carrier r /\ c1 IN ring_carrier r /\ s IN ring_carrier r /\
          ring_add r (ring_mul r (ring_add r p (ring_1 r)) a1) (ring_mul r p a)
            =
          ring_mul r e a /\
          ring_mul r (ring_add r p (ring_1 r)) b1 = ring_mul r (ring_add r e p)
            b /\
          ring_add r (ring_mul r (ring_of_num r 2) c) e = ring_mul r e e /\
          ring_mul r (ring_of_num r 2) c1 = ring_add r (ring_mul r e e) e
          ==> ring_add r
               (ring_mul r (ring_add r p (ring_1 r))
                 (ring_mul r e
                   (ring_add r a1
                     (ring_mul r (ring_mul r (ring_neg r (ring_1 r)) s) b1))))
               (ring_mul r p (ring_mul r e (ring_add r a (ring_mul r s b)))) =
              ring_add r
               (ring_add r
                 (ring_sub r (ring_mul r c a) (ring_mul r c1 (ring_mul r s b)))
                 (ring_sub r (ring_mul r c a) (ring_mul r c1 (ring_mul r s b))))
               (ring_mul r e (ring_add r a (ring_mul r s b)))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_add r
       (ring_mul r e
         (ring_add r (ring_mul r (ring_add r p (ring_1 r)) a1) (ring_mul r p
           a)))
       (ring_mul r (ring_mul r e s)
         (ring_sub r (ring_mul r p b)
           (ring_mul r (ring_add r p (ring_1 r)) b1))):B` THEN
    CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sub r
       (ring_mul r (ring_add r (ring_mul r (ring_of_num r 2) c) e) a)
       (ring_mul r (ring_sub r (ring_mul r (ring_of_num r 2) c1) e)
         (ring_mul r s b)):B` THEN
    CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[]] THEN
    RING_TAC) in
  let LD5_BINOM_FACTS = prove
   (`!e p. 1 <= e
           ==> (p + 1) * binom(e,p + 1) + p * binom(e,p) = e * binom(e,p) /\
               (p + 1) * binom((e + (p + 1)) - 1,p + 1) =
               (e + p) * binom((e + p) - 1,p) /\
               2 * binom(e,2) + e = e * e /\
               2 * binom(e + 1,2) = e * e + e`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `2 * binom(e,2) + e = e * e` ASSUME_TAC THENL
     [MP_TAC(SPECL [`e:num`; `1`] BINOM_BOTTOM_STEP) THEN
      REWRITE_TAC[BINOM_1; ARITH_RULE `1 + 1 = 2`] THEN DISCH_THEN SUBST1_TAC
        THEN
      ASM_SIMP_TAC[ARITH_RULE `(e:num) - 1 = e - 1`;
                   ARITH_RULE `((e:num) - 1) * e + e = ((e - 1) + 1) * e`;
                   SUB_ADD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[BINOM_BOTTOM_STEP] THEN ASM_CASES_TAC `(p:num) <= e` THENL
       [ASM_SIMP_TAC[GSYM RIGHT_ADD_DISTRIB; SUB_ADD];
        ASM_SIMP_TAC[BINOM_LT; MULT_CLAUSES; ADD_CLAUSES;
                     ARITH_RULE `~((p:num) <= e) ==> e < p`]];
      MP_TAC(SPECL [`((e:num) + p) - 1`; `p:num`] BINOM_TOP_STEP) THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= (e:num) ==> ((e + p) - 1) + 1 = e + p`;
                   ARITH_RULE `((e:num) + p) - p = e`] THEN
      DISCH_TAC THEN
      REWRITE_TAC[ARITH_RULE `((e:num) + (p + 1)) - 1 = e + p`;
                  BINOM_BOTTOM_STEP] THEN
      ASM_REWRITE_TAC[ARITH_RULE `((e:num) + p) - p = e`];
      REWRITE_TAC[GSYM ADD1; LD5_BINOM_SUC2] THEN ASM_ARITH_TAC]) in
  let LD5_X3E = prove
   (`!(k:A ring) e p.
          1 <= e
          ==> ring_add k
               (ring_mul k (ring_of_int k (&p + &1))
                 (ring_mul k (ring_of_num k e)
                  (ring_add k (ring_of_num k (binom(e,p + 1)))
                    (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) (p + 1))
                      (ring_of_num k (binom((e + p + 1) - 1,p + 1)))))))
               (ring_mul k (ring_of_int k (&p))
                 (ring_mul k (ring_of_num k e)
                  (ring_add k (ring_of_num k (binom(e,p)))
                    (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                      (ring_of_num k (binom((e + p) - 1,p))))))) =
              ring_add k
               (ring_add k
                 (ring_sub k
                  (ring_mul k (ring_of_num k (binom(e,2))) (ring_of_num k
                    (binom(e,p))))
                  (ring_mul k (ring_of_num k (binom(e + 1,2)))
                    (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                      (ring_of_num k (binom((e + p) - 1,p))))))
                 (ring_sub k
                  (ring_mul k (ring_of_num k (binom(e,2))) (ring_of_num k
                    (binom(e,p))))
                  (ring_mul k (ring_of_num k (binom(e + 1,2)))
                    (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                      (ring_of_num k (binom((e + p) - 1,p)))))))
               (ring_mul k (ring_of_num k e)
                  (ring_add k (ring_of_num k (binom(e,p)))
                    (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                      (ring_of_num k (binom((e + p) - 1,p))))))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[INT_OF_NUM_ADD; RING_OF_INT_OF_NUM; RING_OF_NUM_ADD;
      RING_OF_NUM_1] THEN
    SUBGOAL_THEN
     `ring_pow k (ring_neg k (ring_1 k)) (p + 1) =
      ring_mul k (ring_neg k (ring_1 k)) (ring_pow k (ring_neg k (ring_1 k))
        p):A`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM ADD1; ring_pow]; ALL_TAC] THEN
    MP_TAC(SPECL [`e:num`; `p:num`] LD5_BINOM_FACTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o AP_TERM `ring_of_num (k:A
      ring)`)
                                   (CONJUNCTS th)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_ADD; RING_OF_NUM_MUL;
      RING_OF_NUM_1]) THEN
    MATCH_MP_TAC LD5_RING11 THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_POW; RING_NEG; RING_1]) in
  let LD5_LOF_LIN2 = prove
   (`!(k:A ring) (a:int) (b:int) (f:int->A) (g:int->A).
          field k /\ (!m. &0 < m ==> f m IN ring_carrier k) /\
          (!m. &0 < m ==> g m IN ring_carrier k)
          ==> ring_add (laurent_field k)
               (ring_mul (laurent_field k) (ring_of_int (laurent_field k) a)
                 (laurent_of k (\m. if &0 < m then f m else ring_0 k)))
               (ring_mul (laurent_field k) (ring_of_int (laurent_field k) b)
                 (laurent_of k (\m. if &0 < m then g m else ring_0 k))) =
              laurent_of k
               (\m. if &0 < m
                    then ring_add k (ring_mul k (ring_of_int k a) (f m))
                           (ring_mul k (ring_of_int k b) (g m))
                    else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:int->A`] LD5_LOF_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:int->A`] LD5_LOF_POS) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\m:int. ring_add k (ring_mul k (ring_of_int k (a:int)) ((f:int->A) m))
                          (ring_mul k (ring_of_int k (b:int)) ((g:int->A) m))`]
      LD5_LOF_POS) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT; LAURENT_COEFF_ADD;
                 LD5_COEFF_INTMUL] THEN
    X_GEN_TAC `i:int` THEN ASM_CASES_TAC `&0 < (i:int)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_OF_INT; RING_0]) in
  let LD5_LOF_ADD3 = prove
   (`!(k:A ring) (f:int->A) (g:int->A).
          field k /\ (!m. &0 < m ==> f m IN ring_carrier k) /\
          (!m. &0 < m ==> g m IN ring_carrier k)
          ==> ring_add (laurent_field k)
               (ring_add (laurent_field k)
                 (laurent_of k (\m. if &0 < m then f m else ring_0 k))
                 (laurent_of k (\m. if &0 < m then f m else ring_0 k)))
               (laurent_of k (\m. if &0 < m then g m else ring_0 k)) =
              laurent_of k
               (\m. if &0 < m then ring_add k (ring_add k (f m) (f m)) (g m)
                    else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:int->A`] LD5_LOF_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:int->A`] LD5_LOF_POS) THEN
    MP_TAC(ISPECL [`k:A ring`;
      `\m:int. ring_add k (ring_add k ((f:int->A) m) (f m)) ((g:int->A) m)`]
      LD5_LOF_POS) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[RING_ADD; LAURENT_COEFF_ADD] THEN
    X_GEN_TAC `i:int` THEN ASM_CASES_TAC `&0 < (i:int)` THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]) in
  let LD5_COND_IN = prove
   (`!(b:bool) (x:A) (y:A) (s:A->bool).
          x IN s /\ y IN s ==> (if b then x else y) IN s`,
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN MESON_TAC[]) in
  let LD5_RING12 = prove
   (`!(r:B ring) a b s1 s0 y s c.
          a IN ring_carrier r /\ b IN ring_carrier r /\ s1 IN ring_carrier r /\
          s0 IN ring_carrier r /\ y IN ring_carrier r /\ s IN ring_carrier r /\
          (c ==> b = ring_0 r) /\
          ring_add r (ring_mul r a s1) (ring_mul r b s0) =
          ring_add r (ring_add r y y) s0
          ==> ring_add r (ring_mul r a (ring_sub r s1 (ring_0 r)))
               (ring_mul r b
                 (ring_sub r s0
                   (if c then ring_mul r (ring_of_num r 2) s else ring_0 r))) =
              ring_add r
               (ring_add r (ring_add r y (if c then s else ring_0 r))
                           (ring_add r y (if c then s else ring_0 r)))
               (ring_sub r s0
                 (if c then ring_mul r (ring_of_num r 2) s else ring_0 r))`,
    REPEAT GEN_TAC THEN ASM_CASES_TAC `c:bool` THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      TRANS_TAC EQ_TRANS
       `ring_add r (ring_mul r a s1) (ring_mul r (ring_0 r) s0):B` THEN
      CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `ring_add r (ring_mul r a s1) (ring_mul r b s0):B` THEN
      CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC]]) in
  let LD5_SUMLIN = prove
   (`!(k:A ring) (D:num->bool) a b (f1:num->A) (f0:num->A) (y:num->A).
          FINITE D /\ a IN ring_carrier k /\ b IN ring_carrier k /\
          (!e. e IN D
               ==> f1 e IN ring_carrier k /\ f0 e IN ring_carrier k /\
                   y e IN ring_carrier k) /\
          (!e. e IN D
               ==> ring_add k (ring_mul k a (f1 e)) (ring_mul k b (f0 e)) =
                   ring_add k (ring_add k (y e) (y e)) (f0 e))
          ==> ring_add k (ring_mul k a (ring_sum k D f1))
                         (ring_mul k b (ring_sum k D f0)) =
              ring_add k (ring_add k (ring_sum k D y) (ring_sum k D y))
                         (ring_sum k D f0)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) (D:num->bool)
       (\e. ring_add k (ring_mul k (a:A) ((f1:num->A) e))
                       (ring_mul k (b:A) ((f0:num->A) e)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_ADD; RING_MUL; RING_SUM_LMUL];
      TRANS_TAC EQ_TRANS
       `ring_sum (k:A ring) (D:num->bool)
         (\e. ring_add k (ring_add k ((y:num->A) e) (y e)) ((f0:num->A) e))`
           THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_SUM_ADD; RING_ADD]]]) in
  let LD5_RC_TAC =
    REPEAT(CONJ_TAC ORELSE
           FIRST (map MATCH_ACCEPT_TAC
                   [RING_0; RING_1; RING_OF_NUM; RING_OF_INT; RING_SUM]) ORELSE
           FIRST (map MATCH_MP_TAC
                   [RING_MUL; RING_ADD; RING_SUB; RING_NEG; RING_POW])) in
  let LD5_X3S = prove
   (`!(k:A ring) (p:num) (m:int).
          &0 < m
          ==> ring_add k
               (ring_mul k (ring_of_int k (&(p + 1)))
                 (ring_sum k {e | e divides num_of_int m}
                   (\a. ring_mul k (ring_of_num k a)
                         (ring_add k (ring_of_num k (binom(a,p + 1)))
                           (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) (p +
                             1))
                             (ring_of_num k (binom((a + p + 1) - 1,p + 1))))))))
               (ring_mul k (ring_of_int k (&p))
                 (ring_sum k {e | e divides num_of_int m}
                   (\a. ring_mul k (ring_of_num k a)
                         (ring_add k (ring_of_num k (binom(a,p)))
                           (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                             (ring_of_num k (binom((a + p) - 1,p)))))))) =
              ring_add k
               (ring_add k
                 (ring_sum k {e | e divides num_of_int m}
                   (\a. ring_sub k
                         (ring_mul k (ring_of_num k (binom(a,2)))
                           (ring_of_num k (binom(a,p))))
                         (ring_mul k (ring_of_num k (binom(a + 1,2)))
                           (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                             (ring_of_num k (binom((a + p) - 1,p)))))))
                 (ring_sum k {e | e divides num_of_int m}
                   (\a. ring_sub k
                         (ring_mul k (ring_of_num k (binom(a,2)))
                           (ring_of_num k (binom(a,p))))
                         (ring_mul k (ring_of_num k (binom(a + 1,2)))
                           (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                             (ring_of_num k (binom((a + p) - 1,p))))))))
               (ring_sum k {e | e divides num_of_int m}
                 (\a. ring_mul k (ring_of_num k a)
                       (ring_add k (ring_of_num k (binom(a,p)))
                         (ring_mul k (ring_pow k (ring_neg k (ring_1 k)) p)
                           (ring_of_num k (binom((a + p) - 1,p)))))))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `D = {e | e divides num_of_int m}` THEN
    SUBGOAL_THEN `FINITE(D:num->bool) /\ !e. e IN D ==> 1 <= e`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN SUBGOAL_THEN `~(num_of_int m = 0)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_LT_IMP_LE] THEN
        ASM_INT_ARITH_TAC;
        ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN
        ASM_MESON_TAC[DIVIDES_ZERO; ARITH_RULE `1 <= e <=> ~(e = 0)`]];
      ALL_TAC] THEN
    MATCH_MP_TAC LD5_SUMLIN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [LD5_RC_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [LD5_RC_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN BETA_TAC THEN LD5_RC_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `e:num`; `p:num`] LD5_X3E) THEN
    ASM_SIMP_TAC[INT_OF_NUM_ADD]) in
  let LD5_X3N_POS = prove
   (`!(k:A ring) (p:num). field k ==> ring_add (laurent_field k)
                (ring_mul (laurent_field k) (ring_of_int (laurent_field k) ((&p)
                  + &1))
                  (laurent_coeff (laurent_field k) ((&p) + &1)
                    (modular_tateoriginx k)))
                (ring_mul (laurent_field k) (ring_of_int (laurent_field k) (&p))
                  (laurent_coeff (laurent_field k) (&p) (modular_tateoriginx
                    k))) =
               ring_add (laurent_field k)
                (ring_add (laurent_field k)
                  (laurent_coeff (laurent_field k) (&p) (modular_tateoriginy k))
                  (laurent_coeff (laurent_field k) (&p) (modular_tateoriginy
                    k)))
                (laurent_coeff (laurent_field k) (&p) (modular_tateoriginx k))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN `!q. ~(&q:int = -- &1) /\ ~(&q:int = -- &2) /\ ~(&q:int = --
      &3) /\
                      ~(&q:int < &0)` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(SPEC `q:num` INT_POS) THEN INT_ARITH_TAC; ALL_TAC]
       THEN
    REWRITE_TAC[INT_OF_NUM_ADD] THEN
    ASM_SIMP_TAC[LD5_XC; LD5_YC; NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ; ADD_EQ_0;
                 ARITH_EQ] THEN
    W(fun (asl,w) ->
      MP_TAC(PART_MATCH (lhs o rand) LD5_LOF_LIN2 (lhs w)) THEN
      MP_TAC(PART_MATCH (lhs o rand) LD5_LOF_ADD3 (rhs w))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LD5_COND_IN; RING_SUB; RING_SUM; RING_MUL; RING_ADD;
                   RING_OF_NUM; RING_POW; RING_NEG; RING_1; RING_0;
                     RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LD5_COND_IN; RING_SUB; RING_SUM; RING_MUL; RING_ADD;
                   RING_OF_NUM; RING_POW; RING_NEG; RING_1; RING_0;
                     RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LD5_RING12 THEN ASM_SIMP_TAC[LD5_X3S] THEN
    REPEAT CONJ_TAC THEN LD5_RC_TAC THEN
    SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0]) in
  prove
   (`!(k:A ring).
          field k
          ==> ring_mul (laurent_field(laurent_field k))
               (ring_add (laurent_field(laurent_field k))
                 (ring_1 (laurent_field(laurent_field k)))
                 (laurent_t (laurent_field k)))
               (laurent_deriv (laurent_field k) (modular_tateoriginx k)) =
              ring_add (laurent_field(laurent_field k))
               (ring_mul (laurent_field(laurent_field k))
                 (ring_of_num (laurent_field(laurent_field k)) 2)
                 (modular_tateoriginy k))
               (modular_tateoriginx k)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LD5_C3RED THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:int` THEN ASM_CASES_TAC `(n:int) < &0` THENL
     [ASM_SIMP_TAC[LD5_X3N_NEG];
      SUBGOAL_THEN `(n:int) = &(num_of_int n)` SUBST1_TAC THENL
       [MP_TAC(ISPEC `n:int` INT_OF_NUM_OF_INT) THEN ASM_INT_ARITH_TAC;
        ASM_SIMP_TAC[LD5_X3N_POS]]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate base curve: over a field k and for p nonzero, a point (x,y) of   *)
(* laurent_field k lies on modular_tatebase k p (the Tate curve in q^p,      *)
(* FLT/modcurve_tateslots.ml) iff its Weierstrass equation holds.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_EQUATION_TATEBASE_IFF =
  let lofi = prove
   (`!(k:A ring) (f:(num->num)->int).
       field k ==> laurent_ofint k f IN ring_carrier(laurent_field k)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_ofint] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LAURENT_FIELD) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
      THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                RING_OF_INT] THEN
    GEN_TAC THEN MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
    REWRITE_TAC[INFINITE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{one}` THEN REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN
    MESON_TAC[one]) in
  prove
   (`!(k:A ring) (p:num) x y.
        field k /\ ~(p = 0)
        ==> (ec_curve (modular_tatebase k p) (SOME(x,y)) <=>
             x IN ring_carrier(laurent_field k) /\
             y IN ring_carrier(laurent_field k) /\
             ring_add (laurent_field k) (ring_pow (laurent_field k) y 2)
               (ring_mul (laurent_field k) x y) =
             ring_add (laurent_field k)
               (ring_add (laurent_field k) (ring_pow (laurent_field k) x 3)
                 (ring_mul (laurent_field k)
                   (laurent_qexpand k p (laurent_ofint k modular_tatea4)) x))
               (laurent_qexpand k p (laurent_ofint k modular_tatea6)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand k p (ring_1(laurent_field k)) =
      ring_1(laurent_field (k:A ring)) /\
      laurent_qexpand k p (ring_0(laurent_field k)) = ring_0(laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_0(laurent_field k) = laurent_const k (ring_0 (k:A
       ring))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM LAURENT_CONST_1; LAURENT_QEXPAND_CONST; RING_0; RING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[modular_tatebase; ec_curve] THEN
    MAP_EVERY ABBREV_TAC
     [`a = laurent_qexpand k p (laurent_ofint (k:A ring) modular_tatea4)`;
      `b = laurent_qexpand k p (laurent_ofint (k:A ring) modular_tatea6)`] THEN
    SUBGOAL_THEN `a IN ring_carrier(laurent_field (k:A ring)) /\
                  b IN ring_carrier(laurent_field k)` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN ASM_SIMP_TAC[LAURENT_QEXPAND; lofi];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p /\ q ==> (r <=> s)) ==> (p /\ q /\ r <=> p /\ q /\
      s)`) THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_ADD_LZERO;
                 RING_MUL; RING_POW; RING_ADD; RING_ADD_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The q-adic absolute value on Laurent series: laurent_qabs k z = 2^-(ord   *)
(* z) (and 0 at 0). General Laurent-field facts: laurent_qabs is a           *)
(* nonarchimedean absolute value, the ring characteristic of laurent_field   *)
(* k is that of k, coefficients of differences, laurent_qabs z < 2^-n when   *)
(* the coefficients below n vanish, and laurent_field k is complete for      *)
(* laurent_qabs k.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_CHAR_LAURENT_FIELD = prove
 (`!k:A ring. field k ==> ring_char(laurent_field k) = ring_char k`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
  EXISTS_TAC `laurent_const (k:A ring)` THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[LAURENT_CONST] THEN
  ASM_MESON_TAC[LAURENT_FIELD; field; TRIVIAL_RING_10]);;

(* ------------------------------------------------------------------------- *)
(* The toric point modular_toricpoint k p c is on the Tate base curve over   *)
(* laurent_field k, for k a field of characteristic 0, p > 0 and c in k not  *)
(* 0 or 1. Helper MODULAR_TORICPOINT_LOW (both coordinates of the toric      *)
(* point are Laurent series with no negative coefficients), also used for    *)
(* the origin below.                                                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TORICPOINT_LOW =
  let LDT2_EMB = prove
   (`!(k:A ring) s.
          field k /\ s IN ring_carrier(powser_ring k (:1))
          ==> laurent_embed k s IN ring_carrier(laurent_field k) /\
              !i. i < &0 ==> laurent_coeff k i (laurent_embed k s) = ring_0 k`,
    REPEAT STRIP_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP LAURENT_FIELD) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_COEFF_EMBED; GSYM INT_NOT_LT]]) in
  prove
   (`!(k:A ring) p c.
          field k /\ c IN ring_carrier k
          ==> (FST(modular_toricpoint k p c) IN ring_carrier(laurent_field k) /\
               (!i. i < &0
                    ==> laurent_coeff k i (FST(modular_toricpoint k p c)) =
                        ring_0 k)) /\
              (SND(modular_toricpoint k p c) IN ring_carrier(laurent_field k) /\
               (!i. i < &0
                    ==> laurent_coeff k i (SND(modular_toricpoint k p c)) =
                        ring_0 k))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[MODULAR_TORICPOINT_FST; MODULAR_TORICPOINT_SND] THEN
    CONJ_TAC THEN MATCH_MP_TAC LDT2_EMB THEN
    ASM_REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV;
                    ring_powerseries; FINITE_MONOMIAL_VARS_1; INFINITE] THEN
    GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_SUM; RING_POW; RING_1; RING_MUL;
                 RING_OF_NUM; RING_0; RING_ADD; RING_INV]);;

let MODULAR_TORICPOINT_EQUATION = prove
 (`!(k:A ring) (p:num) (c:A).
    field k /\ ring_char k = 0 /\ ~(p = 0) /\ c IN ring_carrier k /\
    ~(c = ring_0 k) /\ ~(c = ring_1 k)
    ==> ec_curve (modular_tatebase k p) (SOME(modular_toricpoint k p c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `c:A`; `0`]
    MODULAR_TATEPOINT_IN_POINTS) THEN
  ASM_REWRITE_TAC[modular_tatepoint; LT_NZ; IN; modular_tatebase] THEN
  MATCH_ACCEPT_TAC EC_POINTS_IMP_CURVE);;

(* ------------------------------------------------------------------------- *)
(* The origin series modular_tateoriginx k and modular_tateoriginy k satisfy *)
(* the Tate equation over L2 = laurent_field (laurent_field k), k a field.   *)
(* Helpers LAURENT_OF_POS (a Laurent series given by its positive            *)
(* coefficients), MODULAR_TATEORIGINX_COEFF and MODULAR_TATEORIGINY_COEFF    *)
(* (carrier and coefficients of the origin series) and                       *)
(* LAURENT_OFINT_CARRIER, also used for the Hasse invariant below.           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_OF_POS = prove
   (`!(k:A ring) (f:int->A).
          field k /\ (!m. &0 < m ==> f m IN ring_carrier k)
          ==> laurent_of k (\m. if &0 < m then f m else ring_0 k) IN
              ring_carrier(laurent_field k) /\
              !m. laurent_coeff k m
                    (laurent_of k (\m. if &0 < m then f m else ring_0 k)) =
                  (if &0 < m then f m else ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `\m:int. if &0 < m then (f:int->A) m else ring_0
      k`;
                   `&1:int`] LAURENT_OF) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `m:int` THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      DISCH_TAC THEN SUBGOAL_THEN `~(&0:int < m)` (fun th -> REWRITE_TAC[th])
        THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

let MODULAR_TATEORIGINX_COEFF = prove
   (`!(k:A ring).
          field k
          ==> modular_tateoriginx k IN ring_carrier(laurent_field(laurent_field
            k)) /\
              !n. laurent_coeff (laurent_field k) n (modular_tateoriginx k) =
              if n = -- &2 \/ n = -- &1 then ring_1 (laurent_field k)
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_sub k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_mul k (ring_of_num k e)
                                     (ring_add k
                                       (ring_of_num k (binom(e,num_of_int n)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_mul k (ring_of_num k 2)
                                    (ring_sum k {e | e divides num_of_int m}
                                      (\e. ring_of_num k e))
                              else ring_0 k)
                       else ring_0 k)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `\n:int.
              if n = -- &2 \/ n = -- &1 then ring_1 (laurent_field (k:A ring))
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_sub k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_mul k (ring_of_num k e)
                                     (ring_add k
                                       (ring_of_num k (binom(e,num_of_int n)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_mul k (ring_of_num k 2)
                                    (ring_sum k {e | e divides num_of_int m}
                                      (\e. ring_of_num k e))
                              else ring_0 k)
                       else ring_0 k)`; `-- &3:int`] LAURENT_OF) THEN
    REWRITE_TAC[GSYM modular_tateoriginx] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `n:int` THENL
     [REPEAT COND_CASES_TAC THEN ASM_CASES_TAC `n:int = &0` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LAURENT_OF_POS; RING_SUB; RING_ADD; RING_SUM; RING_MUL;
                   RING_OF_NUM; RING_NEG; RING_1; RING_0];
      DISCH_TAC THEN
      SUBGOAL_THEN `~(n = -- &3) /\ ~(n = -- &2) /\ ~(n = -- &1) /\ (n:int) <
        &0`
      STRIP_ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

let MODULAR_TATEORIGINY_COEFF = prove
   (`!(k:A ring).
          field k
          ==> modular_tateoriginy k IN ring_carrier(laurent_field(laurent_field
            k)) /\
              !n. laurent_coeff (laurent_field k) n (modular_tateoriginy k) =
              if n = -- &3 \/ n = -- &1
              then ring_neg (laurent_field k) (ring_1 (laurent_field k))
              else if n = -- &2
              then ring_neg (laurent_field k) (ring_of_num (laurent_field k) 2)
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_add k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_sub k
                                     (ring_mul k (ring_of_num k (binom(e,2)))
                                       (ring_of_num k (binom(e,num_of_int n))))
                                     (ring_mul k (ring_of_num k (binom(e +
                                       1,2)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_sum k {e | e divides num_of_int m}
                                    (\e. ring_of_num k e)
                              else ring_0 k)
                       else ring_0 k)`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `\n:int.
              if n = -- &3 \/ n = -- &1
              then ring_neg (laurent_field (k:A ring)) (ring_1 (laurent_field
                k))
              else if n = -- &2
              then ring_neg (laurent_field k) (ring_of_num (laurent_field k) 2)
              else if n < &0 then ring_0 (laurent_field k)
              else laurent_of k
                    (\m:int.
                       if &0 < m
                       then ring_add k
                             (ring_sum k {e | e divides num_of_int m}
                               (\e. ring_sub k
                                     (ring_mul k (ring_of_num k (binom(e,2)))
                                       (ring_of_num k (binom(e,num_of_int n))))
                                     (ring_mul k (ring_of_num k (binom(e +
                                       1,2)))
                                       (ring_mul k
                                         (ring_pow k (ring_neg k (ring_1 k))
                                            (num_of_int n))
                                         (ring_of_num k
                                           (binom((e + num_of_int n) - 1,
                                                  num_of_int n)))))))
                             (if n = &0
                              then ring_sum k {e | e divides num_of_int m}
                                    (\e. ring_of_num k e)
                              else ring_0 k)
                       else ring_0 k)`; `-- &3:int`] LAURENT_OF) THEN
    REWRITE_TAC[GSYM modular_tateoriginy] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `n:int` THENL
     [REPEAT COND_CASES_TAC THEN ASM_CASES_TAC `n:int = &0` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[LAURENT_OF_POS; RING_SUB; RING_ADD; RING_SUM; RING_MUL;
                   RING_OF_NUM; RING_NEG; RING_1; RING_0];
      DISCH_TAC THEN
      SUBGOAL_THEN `~(n = -- &3) /\ ~(n = -- &2) /\ ~(n = -- &1) /\ (n:int) <
        &0`
      STRIP_ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

let LAURENT_OFINT_CARRIER = prove(`!(k:A ring) a. field k ==> laurent_ofint k
  a IN ring_carrier(laurent_field k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\m:1->num. ring_of_int k ((a:(num->num)->int) (\i. if i = 0
    then m one else 0))) IN
                ring_carrier(powser_ring (k:A ring) (:1))` ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
  REWRITE_TAC[laurent_ofint] THEN ASM_SIMP_TAC[LRF_EMBED]);;

let MODULAR_TATEORIGIN_EQUATION =
  let LDT2T_C0 = prove
   (`!(k:A ring) i. field k ==> laurent_coeff k i (ring_0(laurent_field k)) =
     ring_0 k`,
    (* FLT/laurentfield.ml *)
    ACCEPT_TAC LRF_COEFF_0) in
  let LDT2T_CSUM = prove
   (`!(k:A ring) (f:B->((1->num)->A)#((1->num)->A)->bool) i s.
       field k /\ FINITE s /\
       (!a. a IN s ==> f a IN ring_carrier(laurent_field k))
       ==> laurent_coeff k i (ring_sum (laurent_field k) s f) =
           ring_sum k s (\a. laurent_coeff k i (f a))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; LDT2T_C0] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; LAURENT_COEFF_ADD; RING_SUM;
                 LAURENT_COEFF_IN_CARRIER]) in
  let LDT2T_MUL = prove
   (`!(k:A ring) (n:num) x y (xi:int->int->int) (yi:int->int->int).
       field k /\
       x IN ring_carrier(laurent_field(laurent_field k)) /\
       y IN ring_carrier(laurent_field(laurent_field k)) /\
       (!i j. laurent_coeff k j (laurent_coeff (laurent_field k) i x) =
              ring_of_int k (xi i j)) /\
       (!i j. laurent_coeff k j (laurent_coeff (laurent_field k) i y) =
              ring_of_int k (yi i j)) /\
       (!i j. i < --(&n) \/ j < --(&n) ==> xi i j = &0) /\
       (!i j. i < --(&n) \/ j < --(&n) ==> yi i j = &0)
       ==> !i j. laurent_coeff k j (laurent_coeff (laurent_field k) i
                   (ring_mul (laurent_field(laurent_field k)) x y)) =
                 ring_of_int k
                  (isum {a:int | --(&n) <= a /\ a <= i + &n}
                    (\a. isum {b:int | --(&n) <= b /\ b <= j + &n}
                       (\b. xi a b * yi (i - a) (j - b))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < --(&n)
          ==> laurent_coeff (laurent_field k) i x =
              ring_0(laurent_field(k:A ring)) /\
              laurent_coeff (laurent_field k) i y = ring_0(laurent_field k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
      ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_0; LDT2T_C0; RING_OF_INT_0];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
      `x:((1->num)->((1->num)->A)#((1->num)->A)->bool)#((1->num)->((1->num)->
        A)#((1->num)->A)->bool)->bool`;
                   `y:((1->num)->((1->num)->A)#((1->num)->A)->bool)#((1->num)->
                     ((1->num)->A)#((1->num)->A)->bool)->bool`; `n:num`;
                       `i:int`]
           LAURENT_COEFF_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_CSUM o lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_INT_SEG; RING_MUL; LAURENT_COEFF_IN_CARRIER] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT_ISUM; FINITE_INT_SEG; RING_OF_INT_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_coeff (laurent_field k) a
      (x:((1->num)->((1->num)->A)#((1->num)->A)->bool)#((1->num)->((1->num)->
        A)#((1->num)->A)->bool)->bool)`;
                   `laurent_coeff (laurent_field k) (i - a)
                     (y:((1->num)->((1->num)->A)#((1->num)->A)->bool)#((1->
                       num)->((1->num)->A)#((1->num)->A)->bool)->bool)`;
                         `n:num`; `j:int`]
           LAURENT_COEFF_MUL) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_OF_INT_0]) in
  let LDT2T_ADD = prove
   (`!(k:A ring) x y (xi:int->int->int) (yi:int->int->int).
       field k /\
       x IN ring_carrier(laurent_field(laurent_field k)) /\
       y IN ring_carrier(laurent_field(laurent_field k)) /\
       (!i j. laurent_coeff k j (laurent_coeff (laurent_field k) i x) =
              ring_of_int k (xi i j)) /\
       (!i j. laurent_coeff k j (laurent_coeff (laurent_field k) i y) =
              ring_of_int k (yi i j))
       ==> !i j. laurent_coeff k j (laurent_coeff (laurent_field k) i
                   (ring_add (laurent_field(laurent_field k)) x y)) =
                 ring_of_int k (xi i j + yi i j)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_IN_CARRIER;
      RING_OF_INT_ADD]) in
  let LDT2T_CBD = prove
   (`!(n:num) (x:int->int->int) (y:int->int->int) i j.
       i < --(&(2 * n)) \/ j < --(&(2 * n))
       ==> isum {a:int | --(&n) <= a /\ a <= i + &n}
             (\a. isum {b:int | --(&n) <= b /\ b <= j + &n}
                (\b. x a b * y (i - a) (j - b))) = &0`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `{a:int | --(&n) <= a /\ a <= i + &n} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
         ASM_INT_ARITH_TAC;
        REWRITE_TAC[ISUM_CLAUSES]];
      SUBGOAL_THEN `{b:int | --(&n) <= b /\ b <= j + &n} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
         ASM_INT_ARITH_TAC;
        REWRITE_TAC[ISUM_CLAUSES; ISUM_0]]]) in
  let LDT2T_SW = prove
   (`!(n:num) (x:int->int->int) (y:int->int->int) i j.
       isum {a:int | --(&n) <= a /\ a <= i + &n}
         (\a. isum {b:int | --(&n) <= b /\ b <= j + &n}
            (\b. x b a * y (j - b) (i - a))) =
       isum {a:int | --(&n) <= a /\ a <= j + &n}
         (\a. isum {b:int | --(&n) <= b /\ b <= i + &n}
            (\b. x a b * y (j - a) (i - b)))`,
    REPEAT GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_INT_SEG] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[])
      in
  let LDT2T_OF2 = prove
   (`!(k:A ring) c i j.
       field k /\ (!i. c i IN ring_carrier(laurent_field k)) /\
       (?b. !i. i < b ==> c i = ring_0(laurent_field k))
       ==> laurent_coeff k j
             (laurent_coeff (laurent_field k) i (laurent_of (laurent_field k)
               c)) =
           laurent_coeff k j (c i)`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `b:int`) THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
      `c:int->((1->num)->A)#((1->num)->A)->bool`; `b:int`]
      LAURENT_OF) THEN
    ASM_SIMP_TAC[]) in
  let LDT2T_C1 = prove
   (`!(k:A ring) i. field k
       ==> laurent_coeff k i (ring_1(laurent_field k)) =
           ring_of_int k (if i = &0 then &1 else &0)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LAURENT_CONST_1 th)]) THEN
    MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_1 k:A`; `i:int`] o CONJUNCT2 o CONJUNCT2)
      THEN
    REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT_0; RING_OF_INT_1]) in
  let LDT2T_OFX = prove
   (`!(k:A ring) f j.
       field k /\ (!m. f m IN ring_carrier k) /\ (!m. m < &1 ==> f m = ring_0 k)
       ==> laurent_of k f IN ring_carrier(laurent_field k) /\
           laurent_coeff k j (laurent_of k f) = f j`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:int->A`; `&1:int`] LAURENT_OF) THEN
    ASM_SIMP_TAC[]) in
  let LDT2T_CAR_TAC =
    REPEAT(CONJ_TAC ORELSE
           FIRST(map MATCH_MP_TAC [RING_ADD; RING_SUB; RING_MUL; RING_POW;
                                   RING_NEG]) ORELSE
           FIRST(map MATCH_ACCEPT_TAC [RING_OF_NUM; RING_1; RING_0; RING_SUM])
             ORELSE
           FIRST_ASSUM ACCEPT_TAC) in
  let LDT2T_OFX_TAC =
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    TRY(LDT2T_CAR_TAC THEN NO_TAC) THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[INT_ARITH `!m:int. &0 < m ==> ~(m < &1)`] in
  let LDT2T_XO = prove
   (`!(k:A ring) i j. field k ==>
       laurent_coeff k j
         (laurent_coeff (laurent_field k) i (modular_tateoriginx k)) =
       ring_of_int k
        (if i = --(&2) \/ i = --(&1) then (if j = &0 then &1 else &0)
         else if i < &0 then &0
         else if &0 < j
         then isum {e | e divides num_of_int j}
                (\e. &e * (&(binom(e,num_of_int i)) +
                           (--(&1)) pow (num_of_int i) *
                           &(binom((e + num_of_int i) - 1,num_of_int i)))) -
              (if i = &0 then &2 * isum {e | e divides num_of_int j} (\e. &e)
               else &0)
         else &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    REWRITE_TAC[modular_tateoriginx] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_OF2 o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1]
         THEN
        W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_OFX o snd) THEN
        ANTS_TAC THENL [LDT2T_OFX_TAC; SIMP_TAC[]];
        EXISTS_TAC `--(&2):int` THEN GEN_TAC THEN DISCH_TAC THEN
        REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
        ASM_SMT_TAC[INT_ARITH `!i:int. i < --(&2) ==> ~(i = --(&2)) /\
                                           ~(i = --(&1)) /\ i < &0`]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `(i:int) = --(&2) \/ (i:int) = --(&1)` THEN
      ASM_REWRITE_TAC[] THEN
    TRY(ASM_SIMP_TAC[LDT2T_C1] THEN NO_TAC) THEN
    ASM_CASES_TAC `(i:int) < &0` THEN ASM_REWRITE_TAC[] THEN
    TRY(ASM_SIMP_TAC[LDT2T_C0; RING_OF_INT_0] THEN NO_TAC) THEN
    W(MP_TAC o PART_MATCH (lhand o rand o rand) LDT2T_OFX o lhand o snd) THEN
    ANTS_TAC THENL [LDT2T_OFX_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `&0 < (j:int)` THEN ASM_REWRITE_TAC[RING_OF_INT_0] THEN
    SUBGOAL_THEN `FINITE {e | e divides num_of_int j}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
        INT_LT_IMP_LE] THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i:int = &0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_INT_SUB; RING_OF_INT_ISUM; RING_OF_INT_MUL;
      RING_OF_INT_ADD; RING_OF_INT_OF_NUM; RING_OF_INT_POW; RING_OF_INT_NEG;
      RING_OF_INT_1; RING_OF_INT_0; RING_OF_NUM_1]) in
  let LDT2T_CN = prove
   (`!(k:A ring) j n. field k
       ==> laurent_coeff k j (ring_of_num (laurent_field k) n) =
           ring_of_int k (if j = &0 then &n else &0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (CONJUNCT1 th))]
        THEN
      MP_TAC(SPECL [`ring_of_num k n:A`; `j:int`] (CONJUNCT2(CONJUNCT2 th))))
        THEN
    REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT_0; RING_OF_INT_OF_NUM]) in
  let LDT2T_YO = prove
   (`!(k:A ring) i j. field k ==>
       laurent_coeff k j
         (laurent_coeff (laurent_field k) i (modular_tateoriginy k)) =
       ring_of_int k
        (if i = --(&3) \/ i = --(&1) then --(if j = &0 then &1 else &0)
         else if i = --(&2) then --(if j = &0 then &2 else &0)
         else if i < &0 then &0
         else if &0 < j
         then isum {e | e divides num_of_int j}
                (\e. &(binom(e,2)) * &(binom(e,num_of_int i)) -
                     &(binom(e + 1,2)) *
                     ((--(&1)) pow (num_of_int i) *
                      &(binom((e + num_of_int i) - 1,num_of_int i)))) +
              (if i = &0 then isum {e | e divides num_of_int j} (\e. &e)
               else &0)
         else &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    REWRITE_TAC[modular_tateoriginy] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_OF2 o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_OF_NUM] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_OFX o snd) THEN
        ANTS_TAC THENL [LDT2T_OFX_TAC; SIMP_TAC[]];
        EXISTS_TAC `--(&3):int` THEN GEN_TAC THEN DISCH_TAC THEN
        REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
        ASM_SMT_TAC[INT_ARITH `!i:int. i < --(&3) ==> ~(i = --(&3)) /\ ~(i =
          --(&2)) /\
                                           ~(i = --(&1)) /\ i < &0`]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `(i:int) = --(&3) \/ (i:int) = --(&1)` THEN
      ASM_REWRITE_TAC[] THEN
    TRY(ASM_SIMP_TAC[LDT2T_C1; LAURENT_COEFF_NEG; RING_1; RING_OF_INT_NEG]
      THEN NO_TAC) THEN
    ASM_CASES_TAC `(i:int) = --(&2)` THEN ASM_REWRITE_TAC[] THEN
    TRY(ASM_SIMP_TAC[LDT2T_CN; LAURENT_COEFF_NEG; RING_OF_NUM;
      RING_OF_INT_NEG] THEN NO_TAC) THEN
    ASM_CASES_TAC `(i:int) < &0` THEN ASM_REWRITE_TAC[] THEN
    TRY(ASM_SIMP_TAC[LDT2T_C0; RING_OF_INT_0] THEN NO_TAC) THEN
    W(MP_TAC o PART_MATCH (lhand o rand o rand) LDT2T_OFX o lhand o snd) THEN
    ANTS_TAC THENL [LDT2T_OFX_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `&0 < (j:int)` THEN ASM_REWRITE_TAC[RING_OF_INT_0] THEN
    SUBGOAL_THEN `FINITE {e | e divides num_of_int j}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN
      REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT;
        INT_LT_IMP_LE] THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i:int = &0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_INT_SUB; RING_OF_INT_ISUM; RING_OF_INT_ADD;
      RING_OF_INT_MUL;
      RING_OF_INT_ADD; RING_OF_INT_OF_NUM; RING_OF_INT_POW; RING_OF_INT_NEG;
      RING_OF_INT_1; RING_OF_INT_0; RING_OF_NUM_1]) in
  let ldt2t_tab th =
    let th1 = UNDISCH(SPEC_ALL th) in
    mk_abs(`i:int`,mk_abs(`j:int`,rand(rand(concl th1)))) in
  let ldt2t_XO = ldt2t_tab LDT2T_XO in
  let ldt2t_YO = ldt2t_tab LDT2T_YO in
  let LDT2T_XOB = prove
   (mk_forall(`i:int`,mk_forall(`j:int`,
     mk_imp(`(i:int) < --(&3) \/ (j:int) < --(&3)`,
            mk_eq(list_mk_comb(ldt2t_XO,[`i:int`;`j:int`]),`&0:int`)))),
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let LDT2T_YOB = prove
   (mk_forall(`i:int`,mk_forall(`j:int`,
     mk_imp(`(i:int) < --(&3) \/ (j:int) < --(&3)`,
            mk_eq(list_mk_comb(ldt2t_YO,[`i:int`;`j:int`]),`&0:int`)))),
    REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let LDT2T_CT = prove
   (`!(k:A ring) z i. field k /\ z IN ring_carrier(laurent_field k) ==>
       laurent_coeff k i (ring_mul (laurent_field k)
          (ring_add (laurent_field k) (ring_1(laurent_field k))
             (ring_pow (laurent_field k) (laurent_t k) 1)) z) =
       ring_add k (laurent_coeff k i z) (laurent_coeff k (i - &1) z)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_1; RING_MUL_LID; RING_MUL;
                 LAURENT_COEFF_ADD; LAURENT_COEFF_MUL_T_POW]) in
  let LDT2T_CP = prove
   (`!(k:A ring). field k ==> !e.
       (!n. laurent_coeff k (&n) (ring_pow (laurent_field k)
          (ring_add (laurent_field k) (ring_1(laurent_field k))
             (ring_pow (laurent_field k) (laurent_t k) 1)) e) =
            ring_of_num k (binom(e,n))) /\
       (!j. j < &0 ==> laurent_coeff k j (ring_pow (laurent_field k)
          (ring_add (laurent_field k) (ring_1(laurent_field k))
             (ring_pow (laurent_field k) (laurent_t k) 1)) e) = ring_0 k)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!n. &(SUC n) - &1:int = &n` ASSUME_TAC THENL
     [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[CONJUNCT1 ring_pow; LDT2T_C1; INT_OF_NUM_EQ] THEN
      CONJ_TAC THENL
       [INDUCT_TAC THEN
        REWRITE_TAC[binom; NOT_SUC; RING_OF_INT_0; RING_OF_INT_1;
                    RING_OF_NUM_0; RING_OF_NUM_1];
        GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[RING_OF_INT_0] THEN ASM_MESON_TAC[INT_LT_REFL]];
      FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)] THEN
    ASM_SIMP_TAC[CONJUNCT2 ring_pow; LDT2T_CT; RING_POW; RING_ADD; RING_1] THEN
    CONJ_TAC THENL
     [INDUCT_TAC THEN
      ASM_SIMP_TAC[INT_ARITH `&0 - &1 < &0:int`; binom; RING_OF_NUM_ADD;
                   RING_ADD_RZERO; RING_OF_NUM];
      GEN_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[INT_ARITH `j < &0 ==> j - &1 < &0:int`; RING_ADD_LZERO;
                   RING_0]]) in
  let LDT2T_UQ = prove
   (`!(k:A ring) (u:int->A) (v:int->A) (h:int->A) (b:int).
       (!j. u j IN ring_carrier k) /\ (!j. v j IN ring_carrier k) /\
       (!j. ring_add k (u j) (u (j - &1)) = h j) /\
       (!j. ring_add k (v j) (v (j - &1)) = h j) /\
       (!j. j < b ==> u j = ring_0 k) /\ (!j. j < b ==> v j = ring_0 k)
       ==> !j:int. u j = v j`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!n (j:int). j < b + &n ==> (u:int->A) j = v j` ASSUME_TAC
      THENL
     [INDUCT_TAC THENL
       [ASM_SIMP_TAC[INT_ADD_RID];
        GEN_TAC THEN REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN DISCH_TAC THEN
        ASM_CASES_TAC `(j:int) < b + &n` THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN `(u:int->A) (j - &1) = v (j - &1)` ASSUME_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC RING_ADD_RCANCEL_IMP THEN
        EXISTS_TAC `k:A ring` THEN EXISTS_TAC `(v:int->A)(j - &1)` THEN
        ASM_MESON_TAC[]];
      X_GEN_TAC `j:int` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `num_of_int(abs(j - b)) + 1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC]) in
  let LDT2T_CU = prove
   (`!(k:A ring). field k ==>
       ring_unit (laurent_field k)
         (ring_add (laurent_field k) (ring_1(laurent_field k))
            (ring_pow (laurent_field k) (laurent_t k) 1)) /\
       laurent_coeff k (&0)
         (ring_add (laurent_field k) (ring_1(laurent_field k))
            (ring_pow (laurent_field k) (laurent_t k) 1)) = ring_1 k`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    ABBREV_TAC `c = ring_add (laurent_field k) (ring_1(laurent_field k))
                   (ring_pow (laurent_field k) (laurent_t (k:A ring)) 1)` THEN
    SUBGOAL_THEN `c IN ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_coeff k (&0) c = ring_1(k:A ring)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_1(laurent_field(k:A ring))`; `&0:int`]
        LDT2T_CT) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID; LDT2T_C1] THEN
      DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[INT_ARITH `~(&0 - &1:int = &0)`; RING_OF_INT_0;
        RING_OF_INT_1] THEN
      SIMP_TAC[RING_ADD_RZERO; RING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(c = ring_0(laurent_field(k:A ring)))` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `laurent_coeff k (&0) c = ring_1(k:A ring)`
       THEN
      ASM_SIMP_TAC[LDT2T_C0] THEN ASM_MESON_TAC[field];
      ASM_SMT_TAC[field; ring_unit]]) in
  let LDT2T_CI = prove
   (`!(k:A ring). field k ==> !e.
       (!n. laurent_coeff k (&n) (ring_pow (laurent_field k)
          (ring_inv (laurent_field k)
            (ring_add (laurent_field k) (ring_1(laurent_field k))
               (ring_pow (laurent_field k) (laurent_t k) 1))) e) =
            ring_of_int k ((--(&1)) pow n * &(binom((e + n) - 1,n)))) /\
       (!j. j < &0 ==> laurent_coeff k j (ring_pow (laurent_field k)
          (ring_inv (laurent_field k)
            (ring_add (laurent_field k) (ring_1(laurent_field k))
               (ring_pow (laurent_field k) (laurent_t k) 1))) e) = ring_0 k)`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LDT2T_CU) THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!z i. z IN ring_carrier(laurent_field k) ==>
       laurent_coeff k i (ring_mul (laurent_field k)
          (ring_add (laurent_field k) (ring_1(laurent_field k))
             (ring_pow (laurent_field k) (laurent_t k) 1)) z) =
       ring_add k (laurent_coeff k i z) (laurent_coeff (k:A ring) (i - &1) z)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LDT2T_CT]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. &(SUC n) - &1:int = &n` ASSUME_TAC THENL
     [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `c = ring_add (laurent_field k) (ring_1(laurent_field k))
                   (ring_pow (laurent_field k) (laurent_t (k:A ring)) 1)` THEN
    SUBGOAL_THEN `c IN ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
    ABBREV_TAC `d = ring_inv (laurent_field(k:A ring)) c` THEN
    SUBGOAL_THEN `d IN ring_carrier(laurent_field(k:A ring)) /\
                  ring_mul (laurent_field k) c d = ring_1(laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[CONJUNCT1 ring_pow; LDT2T_C1; INT_OF_NUM_EQ] THEN
      CONJ_TAC THENL
       [INDUCT_TAC THENL
         [CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[binom; INT_POW;
           INT_MUL_LID];
          REWRITE_TAC[NOT_SUC; ADD_CLAUSES; SUC_SUB1] THEN
          SIMP_TAC[BINOM_LT; LT; INT_MUL_RZERO]];
        GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC[RING_OF_INT_0] THEN ASM_MESON_TAC[INT_LT_REFL]];
      FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) d (SUC e) IN ring_carrier(laurent_field(k:A
       ring)) /\
      ring_mul (laurent_field k) c (ring_pow (laurent_field k) d (SUC e)) =
      ring_pow (laurent_field k) d e`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; CONJUNCT2 ring_pow; RING_MUL_ASSOC; RING_MUL_LID];
      ALL_TAC] THEN
    ABBREV_TAC `w = ring_pow (laurent_field (k:A ring)) d (SUC e)` THEN
    MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    MP_TAC(ISPECL [`k:A ring`; `\j. laurent_coeff k j
      (w:((1->num)->A)#((1->num)->A)->bool)`;
      `\j:int. if j < &0 then ring_0 k
               else ring_of_int (k:A ring) ((--(&1)) pow (num_of_int j) *
                      &(binom((SUC e + num_of_int j) - 1,num_of_int j)))`;
      `\j. laurent_coeff k j (ring_pow (laurent_field k)
        (d:((1->num)->A)#((1->num)->A)->bool) e)`;
      `--abs(b:int)`] LDT2T_UQ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_OF_INT];
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV o
          RAND_CONV) [SYM th]) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `j:int` THEN ASM_CASES_TAC `(j:int) < &0` THENL
         [ASM_SIMP_TAC[INT_ARITH `j < &0 ==> j - &1 < &0:int`; RING_ADD_LZERO;
           RING_0];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP (INT_ARITH `~(j:int < &0) ==> &0 <=
          j`)) THEN
        DISCH_THEN(MP_TAC o MATCH_MP INT_OF_NUM_OF_INT) THEN
        SPEC_TAC(`num_of_int j`,`n:num`) THEN GEN_TAC THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[INT_ARITH `~(&n:int < &0)`; NUM_OF_INT_OF_NUM] THEN
        STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
         [ASM_SIMP_TAC[INT_ARITH `&0 - &1 < &0:int`; binom; RING_ADD_RZERO;
                       RING_OF_INT] THEN
          AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC[binom];
          ASM_REWRITE_TAC[INT_ARITH `~(&n:int < &0)`; NUM_OF_INT_OF_NUM] THEN
          REWRITE_TAC[GSYM RING_OF_INT_ADD] THEN AP_TERM_TAC THEN
          REWRITE_TAC[ARITH_RULE `(SUC e + SUC m) - 1 = SUC(e + m) /\
                                  (SUC e + m) - 1 = e + m /\
                                  (e + SUC m) - 1 = e + m`] THEN
          REWRITE_TAC[binom; GSYM INT_OF_NUM_ADD; INT_POW] THEN INT_ARITH_TAC];
        ASM_MESON_TAC[INT_ARITH `j < --abs b ==> j < b:int`];
        GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        ASM_SMT_TAC[INT_ARITH `!j b:int. j < --abs b ==> j < &0`]];
      DISCH_TAC THEN ASM_REWRITE_TAC[INT_ARITH `~(&n:int < &0)`;
        NUM_OF_INT_OF_NUM] THEN
      SIMP_TAC[]]) in
  let LDT2T_DN = prove
   (`!(r:B ring) a b.
       field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\ ~(b = ring_0 r)
       ==> ring_div r a (ring_neg r b) = ring_neg r (ring_div r a b)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit r (b:B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field; ring_unit]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN `ring_inv r (ring_neg r b) = ring_neg r (ring_inv r (b:B))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_NEG; RING_INV;
        RING_RULE `!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_mul r (ring_neg r x) (ring_neg r y) = ring_mul r x
                     y`] THEN
      ASM_SIMP_TAC[RING_MUL_RINV];
      ASM_SIMP_TAC[RING_INV; RING_RULE
       `!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                  ==> ring_mul r x (ring_neg r y) = ring_neg r (ring_mul r x
                    y)`]]) in
  let LDT2T_CC = prove
   (`!(k:A ring) j. field k ==>
       laurent_coeff k j
         (ring_add (laurent_field k) (ring_1(laurent_field k))
            (ring_pow (laurent_field k) (laurent_t k) 1)) =
       ring_of_int k (if j = &0 \/ j = &1 then &1 else &0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(laurent_field(k:A ring))`; `j:int`]
      LDT2T_CT) THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_ADD; LDT2T_C1] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM RING_OF_INT_ADD] THEN
    AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let LDT2T_CC2 = prove
   (`!(k:A ring) j. field k ==>
       laurent_coeff k j
         (ring_pow (laurent_field k)
           (ring_add (laurent_field k) (ring_1(laurent_field k))
              (ring_pow (laurent_field k) (laurent_t k) 1)) 2) =
       ring_of_int k (if j = &0 \/ j = &2 then &1 else if j = &1 then &2
                      else &0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW_2; RING_ADD; RING_1; LDT2T_CT; LDT2T_CC] THEN
    REWRITE_TAC[GSYM RING_OF_INT_ADD] THEN
    AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let LDT2T_F0 = prove
   (`!(k:A ring) j. field k ==>
       laurent_coeff k j
         (ring_div (laurent_field k)
            (ring_add (laurent_field k) (ring_1(laurent_field k))
               (ring_pow (laurent_field k) (laurent_t k) 1))
            (ring_pow (laurent_field k)
               (ring_sub (laurent_field k) (ring_1(laurent_field k))
                 (ring_add (laurent_field k) (ring_1(laurent_field k))
                    (ring_pow (laurent_field k) (laurent_t k) 1))) 2)) =
       ring_of_int k (if j = --(&2) \/ j = --(&1) then &1 else &0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LRE_ORD_T) THEN
    ASM_SIMP_TAC[RING_RULE `!r x:B. x IN ring_carrier r ==>
      ring_pow r (ring_sub r (ring_1 r) (ring_add r (ring_1 r) x)) 2 =
      ring_pow r x 2`; RING_POW_POW] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[LAURENT_COEFF_MUL_T_POW; RING_ADD; RING_1; LDT2T_CC] THEN
    AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let LDT2T_S0 = prove
   (`!(k:A ring) j. field k ==>
       laurent_coeff k j
         (ring_div (laurent_field k)
            (ring_pow (laurent_field k)
              (ring_add (laurent_field k) (ring_1(laurent_field k))
                 (ring_pow (laurent_field k) (laurent_t k) 1)) 2)
            (ring_pow (laurent_field k)
               (ring_sub (laurent_field k) (ring_1(laurent_field k))
                 (ring_add (laurent_field k) (ring_1(laurent_field k))
                    (ring_pow (laurent_field k) (laurent_t k) 1))) 3)) =
       ring_of_int k (if j = --(&3) \/ j = --(&1) then --(&1)
                      else if j = --(&2) then --(&2) else &0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LRE_ORD_T) THEN
    MP_TAC(ISPECL [`k:A ring`; `3`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE `!r x:B. x IN ring_carrier r ==>
      ring_pow r (ring_sub r (ring_1 r) (ring_add r (ring_1 r) x)) 3 =
      ring_neg r (ring_pow r x 3)`; RING_POW_POW] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[LDT2T_DN; RING_POW; RING_ADD; RING_1; LAURENT_COEFF_NEG;
                 ring_div; RING_MUL; RING_INV] THEN
    REWRITE_TAC[GSYM ring_div] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LAURENT_COEFF_NEG o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW; RING_ADD; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_MUL_T_POW; RING_POW; RING_ADD; RING_1; LDT2T_CC2;
                 GSYM RING_OF_INT_NEG] THEN
    AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let LDT2T_NM = prove
   (`!(k:A ring) z n j. field k /\ z IN ring_carrier(laurent_field k) ==>
       laurent_coeff k j
         (ring_mul (laurent_field k) (ring_of_num (laurent_field k) n) z) =
       ring_mul k (ring_of_num k n) (laurent_coeff k j z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN
    ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_LZERO; LDT2T_C0;
      LAURENT_COEFF_IN_CARRIER;
      ADD1; RING_OF_NUM_ADD; RING_OF_NUM_1; RING_ADD_RDISTRIB; RING_OF_NUM;
        RING_1; RING_MUL_LID;
      LAURENT_COEFF_ADD; RING_MUL]) in
  let LDT2T_TXE = prove
   (`!(k:A ring) e. field k ==>
     (!n. laurent_coeff k (&n) (ring_mul (laurent_field k) (ring_of_num
       (laurent_field k) e)
         (ring_sub (laurent_field k)
           (ring_add (laurent_field k) (ring_pow (laurent_field k) (ring_add
             (laurent_field k) (ring_1(laurent_field k))
               (ring_pow (laurent_field k) (laurent_t k) 1)) e)
              (ring_pow (laurent_field k) (ring_inv (laurent_field k)
                (ring_add (laurent_field k) (ring_1(laurent_field k))
               (ring_pow (laurent_field k) (laurent_t k) 1))) e))
           (ring_of_num (laurent_field k) 2))) =
          ring_of_int k (&e * ((&(binom(e,n)) +
                                --(&1) pow n * &(binom((e + n) - 1,n))) -
                               (if n = 0 then &2 else &0)))) /\
     (!j. j < &0 ==> laurent_coeff k j (ring_mul (laurent_field k)
       (ring_of_num (laurent_field k) e)
         (ring_sub (laurent_field k)
           (ring_add (laurent_field k) (ring_pow (laurent_field k) (ring_add
             (laurent_field k) (ring_1(laurent_field k))
               (ring_pow (laurent_field k) (laurent_t k) 1)) e)
              (ring_pow (laurent_field k) (ring_inv (laurent_field k)
                (ring_add (laurent_field k) (ring_1(laurent_field k))
               (ring_pow (laurent_field k) (laurent_t k) 1))) e))
           (ring_of_num (laurent_field k) 2))) = ring_0 k)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LDT2T_CU) THEN
    SUBGOAL_THEN `ring_add (laurent_field k) (ring_1(laurent_field k))
                    (ring_pow (laurent_field k) (laurent_t k) 1) IN
                      ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) (ring_add (laurent_field k)
       (ring_1(laurent_field k))
                    (ring_pow (laurent_field k) (laurent_t k) 1)) e IN
                      ring_carrier(laurent_field(k:A ring)) /\
      ring_pow (laurent_field k) (ring_inv (laurent_field k) (ring_add
        (laurent_field k) (ring_1(laurent_field k))
                    (ring_pow (laurent_field k) (laurent_t k) 1))) e IN
      ring_carrier(laurent_field k)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN TRY(MATCH_MP_TAC RING_INV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP LDT2T_CP) THEN
    FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP LDT2T_CI) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_NM o lhand o snd) THEN
    (ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_OF_NUM];
      DISCH_THEN SUBST1_TAC]) THEN
    ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_OF_NUM; LAURENT_COEFF_ADD;
      LAURENT_COEFF_NEG; LDT2T_CN; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[GSYM RING_OF_INT_0; GSYM RING_OF_INT_OF_NUM; GSYM
      RING_OF_INT_ADD;
      GSYM RING_OF_INT_NEG; GSYM RING_OF_INT_MUL] THEN
    AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let ldt2t_C = `ring_add (laurent_field (k:A ring)) (ring_1(laurent_field k))
                  (ring_pow (laurent_field k) (laurent_t k) 1)` in
  let LDT2C_TAC =
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC RING_OF_NUM;
      MATCH_ACCEPT_TAC RING_1; MATCH_MP_TAC RING_MUL THEN CONJ_TAC;
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC; MATCH_MP_TAC RING_ADD THEN CONJ_TAC;
      MATCH_MP_TAC RING_POW; MATCH_MP_TAC RING_INV]) in
  let ldt2t_Cin = vsubst [ldt2t_C,`c:((1->num)->A)#((1->num)->A)->bool`]
    `(c:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field(k:A
      ring))` in
  let ldt2t_tx_tm =
    let cv = `c:((1->num)->A)#((1->num)->A)->bool` in
    let l = vsubst [ldt2t_C,cv]
     `laurent_coeff (k:A ring) j (laurent_coeff (laurent_field k) i
        (FST(modular_toricpoint (laurent_field k) 1
               (c:((1->num)->A)#((1->num)->A)->bool))))` in
    mk_forall(`k:A ring`,mk_imp(`field(k:A ring)`,
     list_mk_forall([`i:int`;`j:int`],
      mk_eq(l,mk_comb(`ring_of_int (k:A ring)`,
                      list_mk_comb(ldt2t_XO,[`j:int`;`i:int`])))))) in
  let LDT2T_TX = prove
   (ldt2t_tx_tm,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN ldt2t_Cin ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `1`; ldt2t_C]
      MODULAR_TORICPOINT_LOW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASSUME_TAC(MATCH_MP LDT2T_TXE (ASSUME `field(k:A ring)`)) THEN
    REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    ASM_CASES_TAC `i:int < &0` THENL
     [ASM_SIMP_TAC[LDT2T_C0] THEN
      MATCH_MP_TAC(MESON[RING_OF_INT_0]
        `x = &0 ==> ring_0 k = ring_of_int (k:A ring) x`) THEN
      REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i:int = &0` THENL
     [ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_COEFF_ZERO; LDT2T_F0] THEN
      AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?M. ~((M:num) = 0) /\ (i:int) = &(1 * M)` STRIP_ASSUME_TAC
      THENL
     [EXISTS_TAC `num_of_int i` THEN
      MP_TAC(SPEC `i:int` INT_OF_NUM_OF_INT) THEN
      ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
      REWRITE_TAC[MULT_CLAUSES; GSYM INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `1`; ldt2t_C; `M:num`]
      MODULAR_TORICPOINT_FST_COEFF_MUL) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_CSUM o lhand o snd) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
       REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN
       CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN LDT2C_TAC;
       DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[MULT_CLAUSES; NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ; INT_OF_NUM_LT;
                LT_NZ] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(j:int) < &0` THENL
     [ASM_SIMP_TAC[RING_SUM_0; COND_ID; RING_OF_INT_0]; ALL_TAC] THEN
    SUBGOAL_THEN `?n. (j:int) = &n` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `num_of_int j` THEN
      MP_TAC(SPEC `j:int` INT_OF_NUM_OF_INT) THEN
      ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ;
      INT_ARITH `~(&n:int = -- &2) /\ ~(&n:int = -- &1) /\ ~(&n:int < &0)`] THEN
    ASM_SIMP_TAC[GSYM RING_OF_INT_ISUM; FINITE_DIVISORS] THEN AP_TERM_TAC THEN
    ASM_CASES_TAC `n = 0` THEN
    ASM_SIMP_TAC[INT_SUB_RZERO; INT_SUB_LDISTRIB; ISUM_SUB; FINITE_DIVISORS;
                 ISUM_RMUL] THEN
    REWRITE_TAC[INT_MUL_SYM] THEN
    REWRITE_TAC[ETA_AX; INT_MUL_LZERO; INT_SUB_RZERO]) in
  let LDT2T_B2 = prove
   (`!e. binom(e + 1,2) = binom(e,2) + e`,
    GEN_TAC THEN REWRITE_TAC[GSYM ADD1; ARITH_RULE `2 = SUC 1`; binom;
      BINOM_1]) in
  let ldt2t_Y = vsubst [ldt2t_C,`c:((1->num)->A)#((1->num)->A)->bool`]
    `ring_add (laurent_field (k:A ring))
      (ring_sub (laurent_field k)
        (ring_mul (laurent_field k) (ring_of_num (laurent_field k) (binom(e,2)))
          (ring_sub (laurent_field k)
            (ring_pow (laurent_field k) (c:((1->num)->A)#((1->num)->A)->bool) e)
            (ring_pow (laurent_field k) (ring_inv (laurent_field k) c) e)))
        (ring_mul (laurent_field k) (ring_of_num (laurent_field k) e)
          (ring_pow (laurent_field k) (ring_inv (laurent_field k) c) e)))
      (ring_of_num (laurent_field k) e)` in
  let ldt2t_tye_tm =
    let yv = `y:((1->num)->A)#((1->num)->A)->bool` in
    mk_forall(`k:A ring`,mk_forall(`e:num`,vsubst [ldt2t_Y,yv]
     `field(k:A ring) ==>
      (!n. laurent_coeff k (&n) (y:((1->num)->A)#((1->num)->A)->bool) =
           ring_of_int k (&(binom(e,2)) * &(binom(e,n)) -
             &(binom(e + 1,2)) * (--(&1) pow n * &(binom((e + n) - 1,n))) +
             (if n = 0 then &e else &0))) /\
      (!j. j < &0 ==> laurent_coeff k j y = ring_0 k)`)) in
  let LDT2C2_TAC =
    REPEAT(FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC RING_OF_NUM;
      MATCH_ACCEPT_TAC RING_1; MATCH_MP_TAC RING_MUL THEN CONJ_TAC;
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC; MATCH_MP_TAC RING_ADD THEN CONJ_TAC;
      MATCH_MP_TAC RING_NEG; MATCH_MP_TAC RING_POW; MATCH_MP_TAC RING_INV]) in
  let LDT2O_TAC th =
    W(fun (_,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t)) THEN
    (ANTS_TAC THENL [REPEAT CONJ_TAC THEN LDT2C2_TAC; DISCH_THEN SUBST1_TAC]) in
  let LDT2T_TYE = prove
   (ldt2t_tye_tm,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LDT2T_CU) THEN
    SUBGOAL_THEN ldt2t_Cin ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN (vsubst [ldt2t_C,`c:((1->num)->A)#((1->num)->A)->bool`]
     `ring_pow (laurent_field k) (c:((1->num)->A)#((1->num)->A)->bool) e
        IN ring_carrier(laurent_field(k:A ring)) /\
      ring_pow (laurent_field k) (ring_inv (laurent_field k) c) e IN
        ring_carrier(laurent_field k)`) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN TRY(MATCH_MP_TAC RING_INV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP LDT2T_CP) THEN
    FIRST_ASSUM(MP_TAC o SPEC `e:num` o MATCH_MP LDT2T_CI) THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    REPEAT(FIRST [LDT2O_TAC LAURENT_COEFF_ADD; LDT2O_TAC LAURENT_COEFF_NEG;
                  LDT2O_TAC LDT2T_NM]) THEN
    ASM_SIMP_TAC[LDT2T_CN; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[LDT2T_B2; GSYM INT_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM RING_OF_INT_0; GSYM RING_OF_INT_OF_NUM; GSYM
      RING_OF_INT_ADD;
      GSYM RING_OF_INT_NEG; GSYM RING_OF_INT_MUL] THEN
    AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC) in
  let ldt2t_ty_tm =
    let cv = `c:((1->num)->A)#((1->num)->A)->bool` in
    let l = vsubst [ldt2t_C,cv]
     `laurent_coeff (k:A ring) j (laurent_coeff (laurent_field k) i
        (SND(modular_toricpoint (laurent_field k) 1
               (c:((1->num)->A)#((1->num)->A)->bool))))` in
    mk_forall(`k:A ring`,mk_imp(`field(k:A ring)`,
     list_mk_forall([`i:int`;`j:int`],
      mk_eq(l,mk_comb(`ring_of_int (k:A ring)`,
                      list_mk_comb(ldt2t_YO,[`j:int`;`i:int`])))))) in
  let LDT2T_TY = prove
   (ldt2t_ty_tm,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN ldt2t_Cin ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `1`; ldt2t_C]
      MODULAR_TORICPOINT_LOW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASSUME_TAC(MATCH_MP LDT2T_TYE (ASSUME `field(k:A ring)`)) THEN
    REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
    ASM_CASES_TAC `i:int < &0` THENL
     [ASM_SIMP_TAC[LDT2T_C0] THEN
      MATCH_MP_TAC(MESON[RING_OF_INT_0]
        `x = &0 ==> ring_0 k = ring_of_int (k:A ring) x`) THEN
      REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `i:int = &0` THENL
     [ASM_SIMP_TAC[MODULAR_TORICPOINT_SND_COEFF_ZERO; LDT2T_S0] THEN
      AP_TERM_TAC THEN REPEAT COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `?M. ~((M:num) = 0) /\ (i:int) = &(1 * M)` STRIP_ASSUME_TAC
      THENL
     [EXISTS_TAC `num_of_int i` THEN
      MP_TAC(SPEC `i:int` INT_OF_NUM_OF_INT) THEN
      ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_TAC] THEN
      REWRITE_TAC[MULT_CLAUSES; GSYM INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`; `1`; ldt2t_C; `M:num`]
      MODULAR_TORICPOINT_SND_COEFF_MUL_EQ_SUM_DIVISORS) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LDT2T_CSUM o lhand o snd) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
       REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN
       CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN LDT2C_TAC;
       DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[MULT_CLAUSES; NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ; INT_OF_NUM_LT;
                LT_NZ] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(j:int) < &0` THENL
     [ASM_SIMP_TAC[RING_SUM_0; COND_ID; RING_OF_INT_0; INT_NEG_0]; ALL_TAC] THEN
    SUBGOAL_THEN `?n. (j:int) = &n` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `num_of_int j` THEN
      MP_TAC(SPEC `j:int` INT_OF_NUM_OF_INT) THEN
      ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ;
      INT_ARITH `~(&n:int = -- &3) /\ ~(&n:int = -- &2) /\ ~(&n:int = -- &1) /\
                 ~(&n:int < &0)`] THEN
    ASM_SIMP_TAC[GSYM RING_OF_INT_ISUM; FINITE_DIVISORS] THEN AP_TERM_TAC THEN
    ASM_CASES_TAC `n = 0` THEN
    ASM_SIMP_TAC[ISUM_ADD; ISUM_0; FINITE_DIVISORS; INT_ADD_RID; ETA_AX]) in
  let LDT2T_OC = prove
   (`!(k:A ring) (a:(num->num)->int) i j. field k ==>
       laurent_coeff k j (laurent_coeff (laurent_field k) i
          (laurent_const (laurent_field k) (laurent_ofint k a))) =
       ring_of_int k (if i = &0 /\ &0 <= j
                      then a (\x. if x = 0 then num_of_int j else 0) else &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `(\m:1->num. ring_of_int k ((a:(num->num)->int)
                     (\i. if i = 0 then m one else 0))) IN
                  ring_carrier(powser_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ofint (k:A ring) a IN ring_carrier(laurent_field k)`
      ASSUME_TAC THENL
     [REWRITE_TAC[laurent_ofint] THEN ASM_SIMP_TAC[LRF_EMBED]; ALL_TAC] THEN
    MP_TAC(ISPEC `laurent_field(k:A ring)` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `i:int = &0` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[laurent_ofint] THEN ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COEFF; RING_OF_INT_0; BETA_THM];
      ASM_SIMP_TAC[LDT2T_C0; RING_OF_INT_0]]) in
  let LDT2T_TC = prove
   (`!(k:A ring) (a:(num->num)->int) i j. field k ==>
       laurent_coeff k j (laurent_coeff (laurent_field k) i
          (laurent_qexpand (laurent_field k) 1
             (laurent_ofint (laurent_field k) a))) =
       ring_of_int k (if j = &0 /\ &0 <= i
                      then a (\x. if x = 0 then num_of_int i else 0) else &0)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `(\m:1->num. ring_of_int (laurent_field k)
                     ((a:(num->num)->int) (\i. if i = 0 then m one else 0))) IN
                  ring_carrier(powser_ring (laurent_field(k:A ring)) (:1))`
      ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ofint (laurent_field(k:A ring)) a IN
                  ring_carrier(laurent_field(laurent_field k))` ASSUME_TAC THENL
     [REWRITE_TAC[laurent_ofint] THEN ASM_SIMP_TAC[LRF_EMBED]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1] THEN REWRITE_TAC[laurent_ofint] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN
    MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o GSYM o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COEFF; BETA_THM] THENL
     [ASM_SIMP_TAC[RING_OF_INT] THEN
      ASM_CASES_TAC `j:int = &0` THEN ASM_REWRITE_TAC[RING_OF_INT_0];
      ASM_SIMP_TAC[LDT2T_C0; RING_OF_INT_0]]) in
  let LDT2T_CNZ = prove
   (mk_forall(`k:A ring`,mk_imp(`field(k:A ring)`,
      vsubst [ldt2t_C,`c:((1->num)->A)#((1->num)->A)->bool`]
      `(c:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field(k:A
        ring)) /\
       ~(c = ring_0(laurent_field k)) /\ ~(c = ring_1(laurent_field k))`)),
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`] LRF_T_POW) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 (k:A ring) = ring_0 k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    CONJ_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `laurent_coeff (k:A ring) (&0)` th) THEN
                         MP_TAC(AP_TERM `laurent_coeff (k:A ring) (&1)` th))
                           THEN
    ASM_SIMP_TAC[LDT2T_CC; LDT2T_C0; LDT2T_C1] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; RING_OF_INT_0; RING_OF_INT_1] THEN
    ASM_MESON_TAC[]) in
  let ldt2q_L2 = "(laurent_field (laurent_field (k:A ring)))" in
  let ldt2q_cv n x y = ("(isum {a | --(&" ^ string_of_int (n) ^ ") <= a /\\ a <= i + &" ^ string_of_int (n) ^ "} (\\a. isum {b | --(&" ^ string_of_int (n) ^ ") <= b \
      /\\ b <= j + &" ^ string_of_int (n) ^ "} (\\b. " ^ (x) ^ " a b * " ^ (y) ^ " (i - a) (j - b))))") in
  let ldt2q_lam s = "(\\i j. " ^ s ^ ")" in
  let ldt2q_tab z t = ("(!i j. laurent_coeff k j (laurent_coeff (laurent_field k) i " ^ (z) ^ ") = \
      ring_of_int k (" ^ (t) ^ " i j))") in
  let ldt2q_bd n t = ("(!i j. i < --(&" ^ string_of_int (n) ^ ") \\/ j < --(&" ^ string_of_int (n) ^ ") ==> (" ^ (t) ^ ":int->int->int) i j = &0)") in
  let ldt2q_Gs = String.concat " "
    ["!k x y a4 a6 xi yi ai bi. field (k:A ring) /\\ x IN ring_carrier";
      ldt2q_L2; "/\\ y IN ring_carrier"; ldt2q_L2;
     "/\\ a4 IN ring_carrier"; ldt2q_L2; "/\\ a6 IN ring_carrier"; ldt2q_L2;
       "/\\"; ldt2q_tab "x" "xi"; "/\\";
     ldt2q_tab "y" "yi"; "/\\"; ldt2q_tab "a4" "ai"; "/\\"; ldt2q_tab "a6"
       "bi"; "/\\"; ldt2q_bd 3 "xi"; "/\\";
     ldt2q_bd 3 "yi"; "/\\"; ldt2q_bd 3 "ai";
       "==> !i j. laurent_coeff k j (laurent_coeff (laurent_field k) i \
         (ring_add";
     ldt2q_L2; "(ring_pow"; ldt2q_L2; "y 2) (ring_mul"; ldt2q_L2;
       "x y))) = ring_of_int k ("; ldt2q_cv 3 "yi" "yi"; "+";
     ldt2q_cv 3 "xi" "yi";
       ") /\\ laurent_coeff k j (laurent_coeff (laurent_field k) i (ring_add";
         ldt2q_L2;
     "(ring_add"; ldt2q_L2; "(ring_pow"; ldt2q_L2; "x 3) (ring_mul"; ldt2q_L2;
       "a4 x)) a6)) = ring_of_int k ((";
     ldt2q_cv 6 "xi" (ldt2q_lam (ldt2q_cv 3 "xi" "xi")); "+"; ldt2q_cv 3 "ai"
       "xi"; ") + bi i j)"] in
  let ldt2q_fv s (asl,w) = find (fun v -> name_of v = s)
    (frees w @ itlist (fun (_,th) acc -> frees (concl th) @ acc) asl []) in
  let ldt2q_rm = `ring_mul (laurent_field (laurent_field (k:A ring)))` in
  let ldt2q_ra = `ring_add (laurent_field (laurent_field (k:A ring)))` in
  let ldt2q_m2 f a b g = mk_comb(mk_comb(f,a g),b g) in
  let ldt2q_v s g = ldt2q_fv s g in
  let LDT2Q_MUL n xa ya ta tb : tactic = fun g ->
    (MP_TAC(BETA_RULE(ISPECL [`k:A ring`; mk_small_numeral n; xa g; ya g;
      parse_term ta; parse_term tb] LDT2T_MUL)) THEN
     ANTS_TAC THENL [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
       ASM_SIMP_TAC[RING_MUL; RING_ADD]; DISCH_TAC]) g in
  let LDT2Q_ADD xa ya ta tb : tactic = fun g ->
    (MP_TAC(BETA_RULE(ISPECL [`k:A ring`; xa g; ya g; parse_term ta;
      parse_term tb] LDT2T_ADD)) THEN
     ANTS_TAC THENL [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
       ASM_SIMP_TAC[RING_MUL; RING_ADD]; DISCH_TAC]) g in
  let ldt2q_ti = "(xi:int->int->int)" and ldt2q_tj = "(yi:int->int->int)" and
    ldt2q_ta = "(ai:int->int->int)" in
  let LDT2T_EQT = prove(parse_term ldt2q_Gs,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (parse_term (ldt2q_bd 6 "xi")) ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN UNDISCH_TAC (parse_term (ldt2q_bd 3
       "xi")) THEN
      DISCH_THEN MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
        ALL_TAC] THEN
    ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (ISPECL
      [`3`;`xi:int->int->int`;`xi:int->int->int`] LDT2T_CBD)) THEN
    SUBGOAL_THEN (parse_term (String.concat " " ["ring_pow"; ldt2q_L2;
      "y 2 = ring_mul"; ldt2q_L2; "y y /\\ ring_pow";
      ldt2q_L2; "x 3 = ring_mul"; ldt2q_L2; "x (ring_mul"; ldt2q_L2; "x x)"]))
        (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW_2]; REWRITE_TAC[num_CONV `3`;
       ring_pow] THEN ASM_SIMP_TAC[RING_POW_2]];
      ALL_TAC] THEN
    LDT2Q_MUL 3 (ldt2q_v "y") (ldt2q_v "y") ldt2q_tj ldt2q_tj THEN
    LDT2Q_MUL 3 (ldt2q_v "x") (ldt2q_v "y") ldt2q_ti ldt2q_tj THEN
    LDT2Q_MUL 3 (ldt2q_v "x") (ldt2q_v "x") ldt2q_ti ldt2q_ti THEN
    LDT2Q_MUL 6 (ldt2q_v "x") (ldt2q_m2 ldt2q_rm (ldt2q_v "x") (ldt2q_v "x"))
      ldt2q_ti (ldt2q_lam (ldt2q_cv 3 ldt2q_ti ldt2q_ti)) THEN
    LDT2Q_MUL 3 (ldt2q_v "a4") (ldt2q_v "x") ldt2q_ta ldt2q_ti THEN
    LDT2Q_ADD (ldt2q_m2 ldt2q_rm (ldt2q_v "y") (ldt2q_v "y")) (ldt2q_m2
      ldt2q_rm (ldt2q_v "x") (ldt2q_v "y"))
      (ldt2q_lam (ldt2q_cv 3 ldt2q_tj ldt2q_tj)) (ldt2q_lam (ldt2q_cv 3
        ldt2q_ti ldt2q_tj)) THEN
    LDT2Q_ADD (ldt2q_m2 ldt2q_rm (ldt2q_v "x") (ldt2q_m2 ldt2q_rm (ldt2q_v
      "x") (ldt2q_v "x"))) (ldt2q_m2 ldt2q_rm (ldt2q_v "a4") (ldt2q_v "x"))
      (ldt2q_lam (ldt2q_cv 6 ldt2q_ti (ldt2q_lam (ldt2q_cv 3 ldt2q_ti
        ldt2q_ti)))) (ldt2q_lam (ldt2q_cv 3 ldt2q_ta ldt2q_ti)) THEN
    LDT2Q_ADD (ldt2q_m2 ldt2q_ra (ldt2q_m2 ldt2q_rm (ldt2q_v "x") (ldt2q_m2
      ldt2q_rm (ldt2q_v "x") (ldt2q_v "x")))
               (ldt2q_m2 ldt2q_rm (ldt2q_v "a4") (ldt2q_v "x"))) (ldt2q_v "a6")
      (ldt2q_lam (ldt2q_cv 6 ldt2q_ti (ldt2q_lam (ldt2q_cv 3 ldt2q_ti
        ldt2q_ti)) ^ " + " ^ ldt2q_cv 3 ldt2q_ta ldt2q_ti))
      "(bi:int->int->int)" THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[]) in
  let ldt2q_FRR = FIELD_REAL_RING in
  let ldt2q_fF = CONJUNCT1 (MP (ISPEC `real_ring` LAURENT_FIELD) ldt2q_FRR) in
  let ldt2q_chF = TRANS (MP (ISPEC `real_ring` RING_CHAR_LAURENT_FIELD)
    ldt2q_FRR) REAL_RING_CHAR in
  let ldt2q_p1 = ARITH_RULE `~(1 = 0)` in
  let ldt2q_cnz = MP (ISPEC `real_ring` LDT2T_CNZ) ldt2q_FRR in
  let ldt2q_c = lhand (concl (CONJUNCT1 ldt2q_cnz)) in
  let ldt2q_T2 = MP (ISPECL [`laurent_field real_ring`; `1`; ldt2q_c]
    MODULAR_TORICPOINT_EQUATION)
    (CONJ ldt2q_fF (CONJ ldt2q_chF (CONJ ldt2q_p1 ldt2q_cnz))) in
  let ldt2q_tp = rand (rand (concl ldt2q_T2)) in
  let ldt2q_ftp = mk_icomb(`FST:A#B->A`, ldt2q_tp) and ldt2q_stp =
    mk_icomb(`SND:A#B->B`, ldt2q_tp) in
  let ldt2q_E = EQ_MP (REWRITE_RULE[PAIR] (MP (ISPECL [`laurent_field
    real_ring`; `1`; ldt2q_ftp; ldt2q_stp]
    MODULAR_EQUATION_TATEBASE_IFF) (CONJ ldt2q_fF ldt2q_p1))) ldt2q_T2 in
  let ldt2q_sw t =
    let i = `i:int` and j = `j:int` in list_mk_abs([i;j],
      list_mk_comb(t,[j;i])) in
  let ldt2q_A4O = `\(i:int) (j:int). if i = &0 /\ &0 <= j then modular_tatea4
    (\x. if x = 0 then num_of_int j else 0) else &0` in
  let ldt2q_A6O = `\(i:int) (j:int). if i = &0 /\ &0 <= j then modular_tatea6
    (\x. if x = 0 then num_of_int j else 0) else &0` in
  let ldt2q_a4s = `laurent_qexpand (laurent_field real_ring) 1 (laurent_ofint
    (laurent_field real_ring) modular_tatea4)` in
  let ldt2q_a6s = `laurent_qexpand (laurent_field real_ring) 1 (laurent_ofint
    (laurent_field real_ring) modular_tatea6)` in
  let ldt2q_qc a = CONJUNCT1 (MP (ISPECL [`laurent_field real_ring`; `1`;
    mk_comb(`laurent_ofint (laurent_field real_ring)`, a)]
    LAURENT_QEXPAND) (CONJ ldt2q_fF (CONJ ldt2q_p1 (MP (ISPECL [`laurent_field
      real_ring`; a] LAURENT_OFINT_CARRIER) ldt2q_fF)))) in
  let ldt2q_c4 = ldt2q_qc `modular_tatea4` and ldt2q_c6 = ldt2q_qc
    `modular_tatea6` in
  let ldt2q_es = BETA_RULE (ISPECL [`real_ring`; ldt2q_ftp; ldt2q_stp;
    ldt2q_a4s; ldt2q_a6s; ldt2q_sw ldt2t_XO; ldt2q_sw ldt2t_YO;
    ldt2q_sw ldt2q_A4O; ldt2q_sw ldt2q_A6O] LDT2T_EQT) in
  let ldt2q_tabs = map (fun th -> BETA_RULE (MP (ISPEC `real_ring` th)
    ldt2q_FRR)) [LDT2T_TX; LDT2T_TY] @
    map (fun a -> GENL [`i:int`;`j:int`] (MP (ISPECL [`real_ring`; a; `i:int`;
      `j:int`] LDT2T_TC) ldt2q_FRR)) [`modular_tatea4`; `modular_tatea6`] in
  let LDT2Q_ANTE = prove(lhand (concl ldt2q_es),
    REWRITE_TAC([ldt2q_FRR; CONJUNCT1 ldt2q_E; CONJUNCT1 (CONJUNCT2 ldt2q_E);
      ldt2q_c4; ldt2q_c6] @ ldt2q_tabs) THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST [MATCH_MP_TAC (BETA_RULE LDT2T_XOB) THEN POP_ASSUM MP_TAC THEN
      INT_ARITH_TAC;
           MATCH_MP_TAC (BETA_RULE LDT2T_YOB) THEN POP_ASSUM MP_TAC THEN
             INT_ARITH_TAC;
           COND_CASES_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
             POP_ASSUM MP_TAC THEN INT_ARITH_TAC]) in
  let ldt2q_es2 = MP ldt2q_es LDT2Q_ANTE in
  let ldt2q_eqn = CONJUNCT2 (CONJUNCT2 ldt2q_E) in
  let ldt2q_lr th =
    let c = concl th in
    let c = if is_imp c then rand c else c in
    match conjuncts (snd (strip_forall c)) with [c1;c2] -> (rand (rhs c1),
      rand (rhs c2)) | _ -> failwith "ldt2q_lr" in
  let ldt2q_ij t = list_mk_forall([`i:int`;`j:int`], t) in
  let ldt2q_d1s =
    let (l,r) = ldt2q_lr ldt2q_es2 in prove(ldt2q_ij (mk_eq(l,r)),
    REPEAT GEN_TAC THEN MP_TAC (SPECL [`i:int`;`j:int`] ldt2q_es2) THEN
      REWRITE_TAC[ldt2q_eqn] THEN
    DISCH_THEN(fun th -> MP_TAC(TRANS (SYM (CONJUNCT1 th)) (CONJUNCT2 th))) THEN
    REWRITE_TAC[RING_OF_INT_EQ; REAL_RING_CHAR; INT_CONG_MOD_0]) in
  let ldt2q_eo = BETA_RULE (ISPECL [`k:A ring`; `modular_tateoriginx (k:A
    ring)`; `modular_tateoriginy (k:A ring)`;
    `laurent_const (laurent_field (k:A ring)) (laurent_ofint k modular_tatea4)`;
    `laurent_const (laurent_field (k:A ring)) (laurent_ofint k modular_tatea6)`;
    ldt2t_XO; ldt2t_YO; ldt2q_A4O; ldt2q_A6O] LDT2T_EQT) in
  let ldt2q_lam33 = vsubst [ldt2t_XO, `xi:int->int->int`] (parse_term
    (ldt2q_lam (ldt2q_cv 3 ldt2q_ti ldt2q_ti))) in
  let ldt2q_sws = map (fun (n,x,y) -> BETA_RULE (ISPECL [mk_small_numeral n;
    x; y] LDT2T_SW))
    [3,ldt2t_YO,ldt2t_YO; 3,ldt2t_XO,ldt2t_YO; 3,ldt2t_XO,ldt2t_XO;
      6,ldt2t_XO,ldt2q_lam33; 3,ldt2q_A4O,ldt2t_XO] in
  let ldt2t_d1 =
    let (l,r) = ldt2q_lr ldt2q_eo in prove(ldt2q_ij (mk_eq(l,r)),
    MP_TAC ldt2q_d1s THEN REWRITE_TAC ldt2q_sws THEN DISCH_TAC THEN REPEAT
      GEN_TAC THEN
    FIRST_X_ASSUM(ACCEPT_TAC o SPECL [`j:int`;`i:int`])) in
  prove
   (`!k:A ring.
          field k
          ==> ring_add (laurent_field (laurent_field k))
               (ring_pow (laurent_field (laurent_field k))
                 (modular_tateoriginy k) 2)
               (ring_mul (laurent_field (laurent_field k))
                 (modular_tateoriginx k)
                 (modular_tateoriginy k)) =
              ring_add (laurent_field (laurent_field k))
               (ring_add (laurent_field (laurent_field k))
                 (ring_pow (laurent_field (laurent_field k))
                   (modular_tateoriginx k) 3)
                 (ring_mul (laurent_field (laurent_field k))
                   (laurent_const (laurent_field k) (laurent_ofint k
                     modular_tatea4))
                   (modular_tateoriginx k)))
               (laurent_const (laurent_field k) (laurent_ofint k
                 modular_tatea6))`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `field (laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `modular_tateoriginx (k:A ring) IN ring_carrier
      (laurent_field (laurent_field k)) /\
                  modular_tateoriginy k IN ring_carrier (laurent_field
                    (laurent_field k))`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_TATEORIGINX_COEFF;
        MODULAR_TATEORIGINY_COEFF]; ALL_TAC] THEN
    SUBGOAL_THEN `laurent_const (laurent_field k) (laurent_ofint k
      modular_tatea4) IN
                    ring_carrier (laurent_field (laurent_field (k:A ring))) /\
                  laurent_const (laurent_field k) (laurent_ofint k
                    modular_tatea6) IN
                    ring_carrier (laurent_field (laurent_field (k:A ring)))`
      STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `laurent_field(k:A ring)` LAURENT_CONST) THEN
       ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_OFINT_CARRIER]; ALL_TAC] THEN
    MP_TAC ldt2q_eo THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             REPEAT GEN_TAC THEN DISCH_TAC THEN
             FIRST [MATCH_MP_TAC (BETA_RULE LDT2T_XOB) THEN POP_ASSUM MP_TAC
               THEN INT_ARITH_TAC;
                    MATCH_MP_TAC (BETA_RULE LDT2T_YOB) THEN POP_ASSUM MP_TAC
                      THEN INT_ARITH_TAC;
                    COND_CASES_TAC THEN REWRITE_TAC[] THEN
                    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC];
             ASM_SIMP_TAC[LDT2T_XO; LDT2T_YO; LDT2T_OC]];
      REWRITE_TAC[ldt2t_d1] THEN DISCH_TAC] THEN
    MATCH_MP_TAC (ISPEC `laurent_field (k:A ring)` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW] THEN X_GEN_TAC `i:int` THEN
    MATCH_MP_TAC (ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; RING_ADD; RING_MUL; RING_POW] THEN
    MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN ASM_SIMP_TAC[RING_ADD;
      RING_MUL; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The Tate curve over the Laurent series in a field of characteristic q, q  *)
(* an odd prime, has Hasse invariant 1. With x, y the origin and w = sum     *)
(* (-1)^i t^i, so that (1 + t) w = 1, the coefficient q - 1 of the           *)
(* invariant differential (EC_COEFF_INVARIANT_DIFFERENTIAL_HASSE) is the     *)
(* Hasse invariant, and it is (-1)^(q - 1) = 1.                              *)
(* ------------------------------------------------------------------------- *)

let EC_HASSE_INVARIANT_TATEPOWSER_MAP =
  let LDT2_ONE_ADD_T_INV = prove
   (`!k:A ring.
       field k
       ==> ring_mul (laurent_field k)
            (ring_add (laurent_field k) (ring_1 (laurent_field k)) (laurent_t
              k))
            (laurent_of k
              (\i:int. if i < &0 then ring_0 k
                       else ring_pow k (ring_neg k (ring_1 k)) (num_of_int
                         i))) =
           ring_1 (laurent_field k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
      THEN
    ABBREV_TAC `f = \i:int. if i < &0 then ring_0 (k:A ring)
                       else ring_pow k (ring_neg k (ring_1 k)) (num_of_int i)`
                         THEN
    ABBREV_TAC `g = \i:int. ring_sub k ((f:int->A) i)
                       (ring_mul k (ring_neg k (ring_1 k)) (f (i - &1)))` THEN
    SUBGOAL_THEN `laurent_const k (ring_neg k (ring_1 k)) =
                  ring_neg (laurent_field k) (ring_1 (laurent_field (k:A
                    ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`; `laurent_const
       (k:A ring)`]
                     RING_HOMOMORPHISM_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_1 (k:A ring)`) THEN
      ASM_SIMP_TAC[RING_1; LAURENT_CONST_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (laurent_field k) (ring_1 (laurent_field k))
       (ring_mul (laurent_field k) (ring_neg (laurent_field k) (ring_1
         (laurent_field k)))
         (laurent_t k)) =
      ring_add (laurent_field k) (ring_1 (laurent_field k)) (laurent_t (k:A
        ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_sub; RING_MUL_LNEG; RING_MUL_LID; RING_NEG_NEG;
       RING_1; RING_NEG;
                   RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i:int. (g:int->A) i = if i = &0 then ring_1 k else ring_0 k`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "g" THEN EXPAND_TAC "f" THEN BETA_TAC THEN
      ASM_CASES_TAC `(i:int) < &0` THENL
       [ASM_SIMP_TAC[INT_ARITH `(i:int) < &0 ==> i - &1 < &0`;
                     INT_ARITH `(i:int) < &0 ==> ~(i = &0)`;
                     RING_MUL_RZERO; RING_SUB_RZERO; RING_0; RING_NEG; RING_1];
        ALL_TAC] THEN
      SUBGOAL_THEN `?n. (i:int) = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
       [EXISTS_TAC `num_of_int i` THEN
        ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `~((i:int) < &0) ==> &0 <=
          i`];
        ALL_TAC] THEN
      STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
       [REWRITE_TAC[INT_LT_REFL; NUM_OF_INT_OF_NUM; ring_pow;
                    INT_ARITH `&0 - &1:int < &0`] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_0; RING_NEG; RING_1];
        ALL_TAC] THEN
      SUBGOAL_THEN `&(SUC n') - &1:int = &n'` SUBST1_TAC THENL
       [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `!n. ~(&n:int < &0)`; NUM_OF_INT_OF_NUM;
        INT_OF_NUM_EQ; NOT_SUC] THEN
      REWRITE_TAC[ring_pow] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[RING_MUL; RING_POW;
        RING_NEG; RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_neg k (ring_1 k):A`; `1:num`; `f:int->A`;
                   `g:int->A`] LAURENT_ONE_SUB_SINGLE_MUL_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_NEG; RING_1];
        EXPAND_TAC "f" THEN GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_POW; RING_NEG; RING_1];
        EXPAND_TAC "f" THEN GEN_TAC THEN BETA_TAC THEN SIMP_TAC[];
        EXPAND_TAC "g" THEN GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `laurent_of k (g:int->A) IN ring_carrier(laurent_field k) /\
                  (!i. laurent_coeff k i (laurent_of k g) = g i)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC LAURENT_OF THEN EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[]
       THEN
      CONJ_TAC THEN GEN_TAC THENL
       [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
        DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        ASM_SMT_TAC[INT_LT_REFL]];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN ASM_SIMP_TAC[RING_1]
      THEN GEN_TAC THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST_1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_1]) in
  prove
   (`!(k:A ring) q.
          field k /\ prime q /\ ring_char k = q /\ ~(q = 2)
          ==> ec_hasse_invariant q (modular_tatelaurent k) =
              ring_1 (laurent_field k)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[modular_tatelaurent] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` LRF_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_TATEORIGINX_COEFF) THEN ASM_REWRITE_TAC[]
      THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_TATEORIGINY_COEFF) THEN ASM_REWRITE_TAC[]
      THEN STRIP_TAC THEN
    MP_TAC(ISPEC `laurent_field (k:A ring)` LDT2_ONE_ADD_T_INV) THEN
      ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `W = laurent_of (laurent_field k)
           (\i:int. if i < &0 then ring_0 (laurent_field (k:A ring))
                    else ring_pow (laurent_field k)
                          (ring_neg (laurent_field k) (ring_1 (laurent_field
                            k)))
                          (num_of_int i))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(W:((1->num)->(((1->num)->A)#((1->num)->A)->bool))#
         ((1->num)->(((1->num)->A)#((1->num)->A)->bool))->bool) IN
      ring_carrier(laurent_field(laurent_field (k:A ring))) /\
      laurent_coeff (laurent_field k) (&q - &1) W = ring_1 (laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "W" THEN
      MP_TAC(ISPECL
       [`laurent_field (k:A ring)`;
        `\i:int. if i < &0 then ring_0 (laurent_field (k:A ring))
                 else ring_pow (laurent_field k)
                       (ring_neg (laurent_field k) (ring_1 (laurent_field k)))
                       (num_of_int i)`; `&0:int`] LAURENT_OF) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_POW; RING_NEG; RING_1];
        ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `q:num` PRIME_ODD) THEN MP_TAC(SPEC `q:num` PRIME_GE_2) THEN
      ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `&q - &1:int = &(q - 1)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[INT_OF_NUM_SUB; ARITH_RULE `2 <= (q:num) ==> 1 <= q`];
        ALL_TAC] THEN
      REWRITE_TAC[INT_ARITH `!n. ~(&n:int < &0)`; NUM_OF_INT_OF_NUM] THEN
      ASM_SIMP_TAC[RING_POW_NEG; RING_1; RING_POW_ONE; EVEN_SUB; ARITH_EVEN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const (laurent_field k) (ring_1 (laurent_field k)) =
      ring_1 (laurent_field(laurent_field (k:A ring))) /\
      laurent_const (laurent_field k) (ring_0 (laurent_field k)) =
      ring_0 (laurent_field(laurent_field (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_CONST_1] THEN
      MP_TAC(ISPECL [`laurent_field (k:A ring)`;
                     `laurent_field(laurent_field (k:A ring))`;
                     `laurent_const (laurent_field (k:A ring))`]
                    RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field(laurent_field k))
       (W:((1->num)->(((1->num)->A)#((1->num)->A)->bool))#
          ((1->num)->(((1->num)->A)#((1->num)->A)->bool))->bool)
       (ring_add (laurent_field(laurent_field k))
         (ring_1 (laurent_field(laurent_field k))) (laurent_t (laurent_field
           k))) =
      ring_1 (laurent_field(laurent_field (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`laurent_field(laurent_field (k:A ring))`;
        `W:((1->num)->(((1->num)->A)#((1->num)->A)->bool))#
           ((1->num)->(((1->num)->A)#((1->num)->A)->bool))->bool`;
        `ring_add (laurent_field(laurent_field k))
          (ring_1 (laurent_field(laurent_field k)))
          (laurent_t (laurent_field (k:A ring)))`] RING_MUL_SYM) THEN
      ASM_SIMP_TAC[RING_ADD; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field(laurent_field k))
       (W:((1->num)->(((1->num)->A)#((1->num)->A)->bool))#
          ((1->num)->(((1->num)->A)#((1->num)->A)->bool))->bool)
       (ring_add (laurent_field(laurent_field k))
         (ring_mul (laurent_field(laurent_field k))
           (ring_of_num (laurent_field(laurent_field k)) 2)
             (modular_tateoriginy k))
         (modular_tateoriginx k)) =
      laurent_deriv (laurent_field k) (modular_tateoriginx (k:A ring))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(MATCH_MP MODULAR_TATEORIGINX_DERIV
                    (ASSUME `field(k:A ring)`))] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_ADD; RING_1; RING_MUL_LID;
        LAURENT_DERIV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`; `q:num`; `ring_1 (laurent_field (k:A ring))`;
      `ring_0 (laurent_field (k:A ring))`; `ring_0 (laurent_field (k:A ring))`;
      `laurent_ofint (k:A ring) modular_tatea4`;
      `laurent_ofint (k:A ring) modular_tatea6`;
      `modular_tateoriginx (k:A ring)`; `modular_tateoriginy (k:A ring)`;
      `W:((1->num)->(((1->num)->A)#((1->num)->A)->bool))#
         ((1->num)->(((1->num)->A)#((1->num)->A)->bool))->bool`]
     EC_COEFF_INVARIANT_DIFFERENTIAL_HASSE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_0; LAURENT_OFINT_CARRIER;
       RING_CHAR_LAURENT_FIELD;
                   RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_POW;
                   RING_MUL; RING_ADD; RING_OF_NUM; MODULAR_TATEORIGIN_EQUATION;
                   INT_ARITH `!n:int. n < --(&2)
                              ==> ~(n = --(&2)) /\ ~(n = --(&1)) /\ n < &0`;
                   INT_ARITH `!n:int. n < --(&3)
                              ==> ~(n = --(&3)) /\ ~(n = --(&1)) /\
                                  ~(n = --(&2)) /\ n < &0`] THEN
      MATCH_MP_TAC RING_ADD_RZERO THEN
      REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
        CONJ_TAC) THEN
      TRY(MATCH_MP_TAC RING_POW) THEN ASM_SIMP_TAC[LAURENT_OFINT_CARRIER];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;
