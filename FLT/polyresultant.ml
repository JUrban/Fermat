(* ========================================================================= *)
(* Resultants of X^n - 1.                                                    *)
(* ========================================================================= *)

needs "Library/ring_det.ml";;

(* ------------------------------------------------------------------------- *)
(* The resultant of X^n - 1 and a split polynomial of even degree            *)
(* ------------------------------------------------------------------------- *)

let POLY_RESULTANT_X_POW_SUB_1_ROOTS =
 let xpow_poly = prove
 (`!r:A ring k. ring_polynomial r
     (ring_pow (poly_ring r (:1)) (poly_var r one) k:(1->num)->A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_POLYNOMIAL] THEN MATCH_MP_TAC RING_POW
    THEN
  REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]) in
 let xpow_eval = prove
 (`!r:A ring k y. y IN ring_carrier r
     ==> poly_eval r (ring_pow (poly_ring r (:1)) (poly_var r one)
       k:(1->num)->A) y =
         ring_pow r y k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_EVAL_POW; RING_POLYNOMIAL_VAR;
    POLY_EVAL_VAR]) in
 let xpow_sub1 = prove
 (`!r:A ring m.
     poly_sub r (ring_pow (poly_ring r (:1)) (poly_var r one) m)
       (poly_const r (ring_1 r)) IN ring_carrier(poly_ring r (:1)) /\
     !y. y IN ring_carrier r
         ==> poly_eval r (poly_sub r (ring_pow (poly_ring r (:1)) (poly_var r
           one) m)
                (poly_const r (ring_1 r))) y = ring_sub r (ring_pow r y m)
                  (ring_1 r)`,
  (REPEAT GEN_TAC THEN CONJ_TAC) THENL
   [ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_SUB;
     RING_POLYNOMIAL_CONST; RING_1;
  xpow_poly];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_CONST; RING_1;
      xpow_eval; xpow_poly;
  RING_POLYNOMIAL_CONST]]) in
 prove(`!(r:A ring) p n (x:num->A).
     (!i. i < poly_deg r p ==> x i IN ring_carrier r) /\
     EVEN(poly_deg r p) /\
     p = ring_product (poly_ring r (:1)) {i | i < poly_deg r p}
           (\i. poly_sub r (poly_var r one) (poly_const r (x i)))
     ==> poly_resultant r
           (poly_sub r (ring_pow (poly_ring r (:1)) (poly_var r one) n)
                       (poly_const r (ring_1 r))) p =
         ring_product r {i | i < poly_deg r p}
           (\i. ring_sub r (ring_1 r) (ring_pow r (x i) n))`,
  REPEAT GEN_TAC THEN ASSUME_TAC(ISPEC `r:A ring` xpow_sub1) THEN
  (STRIP_TAC) THEN
  (SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring r (:1))` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th -> let c = concl th in
      if is_eq c && is_var(lhs c) then SUBST1_TAC th else NO_TAC) THEN
    REWRITE_TAC[RING_PRODUCT];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`;
   `poly_sub r (ring_pow (poly_ring r (:1)) (poly_var r one) n)
               (poly_const r (ring_1 r)):(1->num)->A`;
   `ring_1 r:A`; `x:num->A`] POLY_RESULTANT_ROOTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(SPEC `n:num` th)));
      REWRITE_TAC[RING_1];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> let c = concl th in
        if is_eq c && is_var(lhs c) then GEN_REWRITE_TAC LAND_CONV [th]
        else NO_TAC) THEN
      REWRITE_TAC[POLY_CONST_1; POLY_RING_CLAUSES] THEN CONV_TAC SYM_CONV THEN
      SIMP_TAC[POLY_MUL_LID; RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL;
               RING_PRODUCT]];
    DISCH_TAC]) THEN
  (FIRST_X_ASSUM(fun th -> let c = concl th in
    if is_eq c && is_var(lhs c) then ALL_TAC else NO_TAC) THEN
  ONCE_REWRITE_TAC[POLY_RESULTANT_SYM] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW_NEG; RING_1; EVEN_MULT; RING_POW_ONE; RING_MUL_LID;
               RING_PRODUCT]) THEN
  (TRANS_TAC EQ_TRANS
   `ring_product r {i | i < poly_deg r (p:(1->num)->A)}
      (\i. ring_mul r (ring_neg r (ring_1 r))
             (ring_sub r (ring_1 r) (ring_pow r ((x:num->A) i) n)))`) THEN
  CONJ_TAC THENL
  [(MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_pow r ((x:num->A) i) n IN ring_carrier r` MP_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      SPEC_TAC(`ring_pow r ((x:num->A) i) n`,`z:A`) THEN CONV_TAC RING_RULE]);
   (ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; RING_PRODUCT_CONST;
     RING_NEG;
                 RING_1; CARD_NUMSEG_LT; RING_POW_NEG; RING_POW_ONE;
                   RING_MUL_LID;
                 RING_PRODUCT]) THEN
   (MP_TAC(ISPECL [`r:A ring`; `(\i:num. ring_neg r (ring_1 r)):num->A`;
   `(\i. ring_sub r (ring_1 r) (ring_pow r ((x:num->A) i) n))`;
   `{i:num | i < poly_deg r (p:(1->num)->A)}`] RING_PRODUCT_MUL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1; RING_SUB; RING_POW];
    DISCH_THEN SUBST1_TAC]) THEN
   (ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG_LT; RING_NEG; RING_1;
     CARD_NUMSEG_LT;
  RING_POW_NEG; RING_POW_ONE; RING_MUL_LID; RING_PRODUCT])]);;

(* ------------------------------------------------------------------------- *)
(* For monic P in Z[X] and a prime l not dividing P(0) such that             *)
(* Res(X^n-1,P) <> 0 for all n > 0, there are m0 > 0 and c with index_l      *)
(* |Res(X^(m0*j*l^k)-1,P)| = deg(P)*k + c for all k and all j > 0 prime to l *)
(* ------------------------------------------------------------------------- *)

let INT_POLY_RESULTANT_X_POW_SUB1_FACTORIZATION_LINEAR =
  let mc219_t2 = prove
   (`!(r:A ring) x y z. x IN ring_carrier r /\ y IN ring_carrier r /\
       ring_add r x y = z ==> x = ring_sub r z y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    RING_TAC) in
  let mc219_mulR = prove
   (`!r:A ring. poly_mul r = ring_mul (poly_ring r (:1))`,
    REWRITE_TAC[POLY_RING_CLAUSES]) in
  let mc219_prc3 = prove
   (`!r:A ring. ring_add (poly_ring r (:1)) = poly_add r /\
                ring_sub (poly_ring r (:1)) = poly_sub r /\
                ring_mul (poly_ring r (:1)) = poly_mul r /\
                ring_0 (poly_ring r (:1)) = poly_0 r`,
    REWRITE_TAC[POLY_RING_CLAUSES]) in
  let mc219_l1a_setup =
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
     [ASM_MESON_TAC[integral_domain]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p:(1->num)->A = poly_0 r)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[monic; COEFF_POLY_0]) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. poly_pow r (poly_var r one) j IN
                      ring_carrier(poly_ring r (:1)):((1->num)->A)->bool`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!j q. q IN ring_carrier(poly_ring r (:1))
       ==> poly_mul r (poly_pow r (poly_var r one) j) q IN
           ring_carrier(poly_ring r (:1)):((1->num)->A)->bool`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR];
      ALL_TAC] THEN
    REWRITE_TAC[poly_resultant] THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_deg r (f:(1->num)->A)`;
                   `poly_deg r (p:(1->num)->A)`; `f:(1->num)->A`;
                   `p:(1->num)->A`] RING_DET_SYLVESTER) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    ABBREV_TAC `e = poly_deg r (f:(1->num)->A)` THEN
    ABBREV_TAC `d = poly_deg r (p:(1->num)->A)` THEN
    MATCH_MP_TAC RING_DET_COEFF_BASIS THEN
    EXISTS_TAC `\k:num. if k < (e:num)
         then poly_mul r (poly_pow r (poly_var r one) ((e - 1) - k))
                         (p:(1->num)->A)
         else poly_pow r (poly_var r one) (((e + d) - 1) - k)` THEN
    REWRITE_TAC[] in
  let mc219_l1a_A =
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[RING_0; RING_1] THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    REWRITE_TAC[RING_POLYNOMIAL] THEN ASM_SIMP_TAC[POLY_DIV; POLY_REM] in
  let mc219_l1a_B =
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `((e + d) - 1) - k = d + ((e - 1) - k)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_DEG_VARPOW_MUL; RING_POLYNOMIAL; COEFF_POLY_VARPOW_MUL;
        RING_POLYNOMIAL_IMP_POWERSERIES; LE_REFL; ADD_SUB;
        ARITH_RULE `~((d:num) + k < k)`] THEN
      ASM_MESON_TAC[monic];
      ASM_SIMP_TAC[POLY_DEG_VAR_POW; COEFF_POLY_VARPOW; LE_REFL]] in
  let mc219_l1a_C2 =
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (poly_ring r (:1)) {k | k < e + d}
       (\k. if k = i - d
            then poly_mul r (poly_pow r (poly_var r one) (((e + d) - 1) - i))
                            (p:(1->num)->A)
            else ring_0 (poly_ring r (:1)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[ARITH_RULE `(i:num) < e + d ==> i - d < e + d`];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
       [SUBGOAL_THEN `i - d < (e:num) /\ (e - 1) - (i - d) = ((e + d) - 1) - i`
        STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[POLY_CONST_1; POLY_MUL_LID;
          RING_POLYNOMIAL_IMP_POWERSERIES;
          RING_POLYNOMIAL];
        REWRITE_TAC[POLY_CONST_0] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[POLY_MUL_0; RING_POLYNOMIAL; POLY_RING_CLAUSES]]] in
  let mc219_c1p1 =
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(!a b. a IN ring_carrier(poly_ring r (:1)) /\
                         b IN ring_carrier(poly_ring r (:1))
                         ==> poly_mul r a b IN
                             ring_carrier(poly_ring r (:1))) /\
                  (!c. c IN ring_carrier r
                       ==> poly_const r c IN
                           ring_carrier(poly_ring r (:1):((1->num)->A)ring))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST]; ALL_TAC] THEN
    ABBREV_TAC `G = poly_mul r (poly_pow r (poly_var r one) ((d - 1) - i))
                               (f:(1->num)->A)` THEN
    SUBGOAL_THEN `G IN ring_carrier(poly_ring r (:1)):((1->num)->A)->bool`
    ASSUME_TAC THENL [EXPAND_TAC "G" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:(1->num)->A`; `p:(1->num)->A`]
      POLY_DIV_REM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[monic; RING_UNIT_1]; ALL_TAC] THEN
    ABBREV_TAC `Q = poly_div r G (p:(1->num)->A)` THEN
    ABBREV_TAC `R0 = poly_rem r G (p:(1->num)->A)` THEN
    ASM_REWRITE_TAC[mc219_prc3] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) in
  let mc219_c1p2 =
    SUBGOAL_THEN `poly_deg r (Q:(1->num)->A) < e \/ Q = poly_0 r`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `Q:(1->num)->A = poly_0 r` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `Q:(1->num)->A`; `p:(1->num)->A`]
        POLY_DEG_MUL) THEN ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_TAC THEN
      SUBGOAL_THEN `poly_mul r Q p = poly_sub r G (R0:(1->num)->A)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`poly_ring r (:1):((1->num)->A)ring`;
          `poly_mul r Q (p:(1->num)->A)`; `R0:(1->num)->A`; `G:(1->num)->A`]
          mc219_t2) THEN
        REWRITE_TAC[mc219_prc3] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `poly_deg r (R0:(1->num)->A) < d` ASSUME_TAC THENL
       [ASM_SMT_TAC[POLY_DEG_0; ARITH_RULE `(i:num) < d ==> 0 < d`];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:(1->num)->A`; `R0:(1->num)->A`]
        POLY_DEG_SUB_LE) THEN
      MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `one`; `(d - 1) - (i:num)`]
        POLY_DEG_VARPOW_MUL) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
      FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
             rand(concl th) = `poly_sub r G (R0:(1->num)->A)`)) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] in
  let mc219_c1p3 =
    TRANS_TAC EQ_TRANS `poly_add r (poly_mul r Q p) (R0:(1->num)->A)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_NUMSEG_LT_ADD; mc219_prc3] THEN
    BINOP_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_sum (poly_ring r (:1)) {k | k < e}
         (\k. ring_mul (poly_ring r (:1))
                (poly_mul r (poly_const r (coeff ((e - 1) - k) (Q:(1->num)->A)))
                            (poly_pow r (poly_var r one) ((e - 1) - k))) p)`
                              THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COEFF_IN_CARRIER_ALT;
                       RING_POLYNOMIAL];
          DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[mc219_prc3] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC POLY_EXPAND_REV THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[mc219_mulR] THEN
        ASM_SIMP_TAC[GSYM mc219_mulR; RING_MUL_ASSOC; COEFF_IN_CARRIER_ALT;
                     RING_POLYNOMIAL]];
      REWRITE_TAC[ARITH_RULE `~((e:num) + k < e)`;
                  ARITH_RULE `((e + d) - 1) - (e + k) = (d - 1) - (k:num)`] THEN
      MATCH_MP_TAC POLY_EXPAND_REV THEN ASM_REWRITE_TAC[]] in
  let MC219_L1A = prove
   (`!(r:A ring) f p.
        integral_domain r /\
        f IN ring_carrier(poly_ring r (:1)) /\
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p
        ==> poly_resultant r f p =
            ring_det r {i | i < poly_deg r f + poly_deg r p}
             (\i k. if i < poly_deg r p
                    then if k < poly_deg r f
                         then coeff ((poly_deg r f - 1) - k)
                                (poly_div r (poly_mul r (poly_pow r (poly_var r
                                  one)
                                   ((poly_deg r p - 1) - i)) f) p)
                         else coeff (((poly_deg r f + poly_deg r p) - 1) - k)
                                (poly_rem r (poly_mul r (poly_pow r (poly_var r
                                  one)
                                   ((poly_deg r p - 1) - i)) f) p)
                    else if k = i - poly_deg r p then ring_1 r else ring_0 r)`,
    mc219_l1a_setup THEN REPEAT CONJ_TAC THENL
     [mc219_l1a_A; mc219_l1a_B;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [mc219_c1p1 THEN mc219_c1p2 THEN mc219_c1p3; mc219_l1a_C2]]) in
  let mc219_l1b_s1 =
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC `M = \i k. if i < d then if k < e then (U:num->num->A) i k
                           else V i k
                           else if k = i - d then ring_1 r else ring_0 r` THEN
    ABBREV_TAC `sg = \k:num. if k < d then k + e
                             else if k < e + d then k - d else k` THEN
    SUBGOAL_THEN `(sg:num->num) permutes {i | i < e + d}` ASSUME_TAC THENL
     [MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
      EXISTS_TAC `\k:num. if k < e then k + d
                          else if k < e + d then k - e else k` THEN
      EXPAND_TAC "sg" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THEN X_GEN_TAC `k:num` THEN REPEAT COND_CASES_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!i k. (M:num->num->A) i k IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "M" THEN REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < e + d}`; `M:num->num->A`;
                   `sg:num->num`] RING_DET_PERMUTE_COLUMNS) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] in
  let mc219_l1b_s2a =
    SUBGOAL_THEN `ring_det r {i | i < e + d} (\i j. (M:num->num->A) i (sg j)) =
                  ring_det r {i | i < d} (\i k. V i (k + e))` SUBST1_TAC THENL
     [SUBGOAL_THEN `{i:num | i < e + d} =
                    {i | d <= i /\ i < e + d} UNION {i | i < d}` SUBST1_TAC
                      THENL
       [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN ARITH_TAC;
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_BLOCK_TRIANGULAR o
        lhand o snd) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < e + d}` THEN
          REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
          REWRITE_TAC[FINITE_NUMSEG_LT];
          REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                      NOT_IN_EMPTY] THEN ARITH_TAC;
          ASM_REWRITE_TAC[];
          MAP_EVERY EXPAND_TAC ["M"; "sg"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
          REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
          ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `ring_det r {i | d <= i /\ i < e + d}
                      (\i j. (M:num->num->A) i (sg j)) = ring_1 r`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `ring_det r {i:num | d <= i /\ i < e + d}
                       (\i j. if i = j then ring_1 r else ring_0 r:A)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXPAND_TAC ["M"; "sg"] THEN REPEAT STRIP_TAC THEN
          REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
          MATCH_MP_TAC RING_DET_I THEN
          SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; GSYM CONJ_ASSOC] THEN
          MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `{i:num | i < e + d}` THEN
          REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC(MESON[RING_MUL_LID]
       `(x:A) IN ring_carrier r /\ x = y ==> ring_mul r (ring_1 r) x = y`) THEN
      CONJ_TAC THENL [REWRITE_TAC[RING_DET];
                      ALL_TAC] THEN
      MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXPAND_TAC ["M"; "sg"] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `~((j:num) + e < e)`];
      ALL_TAC] in
  let mc219_l1b_s2b =
    REWRITE_TAC[ring_sign] THEN COND_CASES_TAC THEN
    DISCH_THEN SUBST1_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
    (SUBGOAL_THEN `ring_det r {i:num | i < e + d} (M:num->num->A) IN
                  ring_carrier r` MP_TAC THENL
     [REWRITE_TAC[RING_DET]; ALL_TAC]) THEN
    SPEC_TAC(`ring_det r {i:num | i < e + d} (M:num->num->A)`,`x:A`) THEN
    RING_TAC in
  let mc219_l1b_s2 = mc219_l1b_s2a THEN mc219_l1b_s2b in
  let MC219_L1B = prove
   (`!(r:A ring) e d (U:num->num->A) V.
        (!i k. U i k IN ring_carrier r /\ V i k IN ring_carrier r)
        ==> ring_det r {i | i < e + d}
             (\i k. if i < d then if k < e then U i k else V i k
                    else if k = i - d then ring_1 r else ring_0 r) =
            ring_det r {i | i < d} (\i k. V i (k + e)) \/
            ring_det r {i | i < e + d}
             (\i k. if i < d then if k < e then U i k else V i k
                    else if k = i - d then ring_1 r else ring_0 r) =
            ring_neg r (ring_det r {i | i < d} (\i k. V i (k + e)))`,
    mc219_l1b_s1 THEN mc219_l1b_s2) in
  let MC220_L1C = prove
   (`!(r:A ring) d (W:num->num->A).
        ring_det r {i | i < d} (\i k. W ((d - 1) - i) ((d - 1) - k)) =
        ring_det r {i | i < d} W`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `\x:num. (d - 1) - x`; `{i:num | i < d}`;
                   `W:num->num->A`] RING_DET_REINDEX) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_ARITH_TAC;
      DISCH_TAC THEN EXISTS_TAC `(d - 1) - y:num` THEN ASM_ARITH_TAC]) in
  let MC220_L1 = prove
   (`!(r:A ring) f p.
        integral_domain r /\
        f IN ring_carrier(poly_ring r (:1)) /\
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p
        ==> poly_resultant r f p =
            ring_det r {i | i < poly_deg r p}
             (\i t. coeff t (poly_rem r
                     (poly_mul r (poly_pow r (poly_var r one) i) f) p)) \/
            poly_resultant r f p =
            ring_neg r (ring_det r {i | i < poly_deg r p}
             (\i t. coeff t (poly_rem r
                     (poly_mul r (poly_pow r (poly_var r one) i) f) p)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP MC219_L1A) THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `!n. poly_mul (r:A ring) (poly_pow r (poly_var r one) n)
                     (f:(1->num)->A) IN ring_carrier(poly_ring r (:1))`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[mc219_mulR] THEN MATCH_MP_TAC RING_MUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      MATCH_MP_TAC RING_POLYNOMIAL_POW THEN REWRITE_TAC[RING_POLYNOMIAL_VAR];
      ALL_TAC] THEN
    ABBREV_TAC `e = poly_deg r (f:(1->num)->A)` THEN
    ABBREV_TAC `d = poly_deg r (p:(1->num)->A)` THEN
    MP_TAC(ISPECL [`r:A ring`; `e:num`; `d:num`;
      `\(i:num) (k:num). coeff ((e - 1) - k)
         (poly_div r (poly_mul r (poly_pow r (poly_var r one) ((d - 1) - i))
           (f:(1->num)->A)) p):A`;
      `\(i:num) (k:num). coeff (((e + d) - 1) - k)
         (poly_rem r (poly_mul r (poly_pow r (poly_var r one) ((d - 1) - i))
           (f:(1->num)->A)) p):A`] MC219_L1B) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
      REWRITE_TAC[RING_POLYNOMIAL] THEN
      (MATCH_MP_TAC POLY_DIV ORELSE MATCH_MP_TAC POLY_REM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `((e + d) - 1) - (k + e) = (d - 1) - (k:num)`] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `d:num`;
      `\(i:num) (t:num). coeff t (poly_rem r (poly_mul r
         (poly_pow r (poly_var r one) i) (f:(1->num)->A)) p):A`] MC220_L1C))
           THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC) in
  let MC220_QU = prove
   (`!(r:A ring) p f u.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\
        f IN ring_carrier(poly_ring r (:1)) /\
        u IN ring_carrier(poly_ring r (:1)) /\
        poly_deg r u < poly_deg r p /\
        ring_divides (poly_ring r (:1)) p (ring_sub (poly_ring r (:1)) f u)
        ==> poly_rem r f p = u`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `p:(1->num)->A`;
                   `u:(1->num)->A`] POLY_REM_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN
    ASM_REWRITE_TAC[RING_UNIT_1]) in
  let mc220_id1 = prove
   (`!(R:B ring) f g x.
       f IN ring_carrier R /\ g IN ring_carrier R /\ x IN ring_carrier R
       ==> ring_sub R f (ring_sub R g x) = ring_add R (ring_sub R f g) x`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let MC220_QE = prove
   (`!(r:A ring) p f g.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\ 0 < poly_deg r p /\
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r (:1)) /\
        ring_divides (poly_ring r (:1)) p (ring_sub (poly_ring r (:1)) f g)
        ==> poly_rem r f p = poly_rem r g p`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MC220_QU THEN ASM_SIMP_TAC[POLY_REM] THEN
    MP_TAC(ISPECL [`r:A ring`; `g:(1->num)->A`; `p:(1->num)->A`]
      POLY_DIV_REM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN
      ASM_REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[mc219_prc3; POLY_DEG_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_rem r (g:(1->num)->A) p =
      ring_sub (poly_ring r (:1)) g
       (ring_mul (poly_ring r (:1)) (poly_div r g p) p)` SUBST1_TAC THENL
     [MATCH_MP_TAC mc219_t2 THEN ASM_SIMP_TAC[RING_MUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_ADD_SYM o lhand o snd) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[mc220_id1; RING_MUL] THEN
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL]) in
  let mc220_id2 = prove
   (`!(R:B ring) f x.
       f IN ring_carrier R /\ x IN ring_carrier R
       ==> ring_sub R f (ring_sub R f x) = x`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let MC220_QD = prove
   (`!(r:A ring) p f.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\ 0 < poly_deg r p /\
        f IN ring_carrier(poly_ring r (:1))
        ==> poly_rem r f p IN ring_carrier(poly_ring r (:1)) /\
            poly_deg r (poly_rem r f p) < poly_deg r p /\
            ring_divides (poly_ring r (:1)) p
             (ring_sub (poly_ring r (:1)) f (poly_rem r f p))`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `p:(1->num)->A`]
      POLY_DIV_REM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN
      ASM_REWRITE_TAC[RING_UNIT_1]; ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[mc219_prc3; POLY_DEG_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_rem r (f:(1->num)->A) p =
      ring_sub (poly_ring r (:1)) f
       (ring_mul (poly_ring r (:1)) (poly_div r f p) p)` SUBST1_TAC THENL
     [MATCH_MP_TAC mc219_t2 THEN ASM_SIMP_TAC[RING_MUL] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_ADD_SYM o lhand o snd) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[mc220_id2; RING_MUL] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL]) in
  let MC220_QL = prove
   (`!(r:A ring) p (s:K->bool) c h.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\ 0 < poly_deg r p /\
        FINITE s /\
        (!x. x IN s ==> c x IN ring_carrier r /\
                        h x IN ring_carrier(poly_ring r (:1)))
        ==> poly_rem r (ring_sum (poly_ring r (:1)) s
                         (\x. ring_mul (poly_ring r (:1))
                                (poly_const r (c x)) (h x))) p =
            ring_sum (poly_ring r (:1)) s
             (\x. ring_mul (poly_ring r (:1))
                    (poly_const r (c x)) (poly_rem r (h x) p))`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `!x:K. x IN s
            ==> poly_rem (r:A ring) ((h:K->(1->num)->A) x) p IN
                  ring_carrier(poly_ring r (:1)) /\
                poly_deg r (poly_rem r (h x) p) < poly_deg r p /\
                ring_divides (poly_ring r (:1)) p
                 (ring_sub (poly_ring r (:1)) (h x) (poly_rem r (h x) p))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MC220_QD THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MC220_QU THEN ASM_REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `0 < (d:num) /\ (x:num) <= d - 1 ==> x < d`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_RING_SUM_LE THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL; POLY_CONST] THEN REWRITE_TAC[GSYM mc219_mulR] THEN
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `poly_deg r (poly_const r ((c:K->A) x):(1->num)->A) +
                  poly_deg r (poly_rem r ((h:K->(1->num)->A) x) p)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POLY_DEG_MUL_LE THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL; POLY_CONST];
        REWRITE_TAC[POLY_DEG_CONST; ADD_CLAUSES] THEN
        MATCH_MP_TAC(ARITH_RULE `(x:num) < d ==> x <= d - 1`) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; POLY_CONST]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_CLOSED THEN ASM_REWRITE_TAC[RING_DIVIDES_0] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DIVIDES_ADD THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUB_LDISTRIB; POLY_CONST] THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[POLY_CONST]) in
  let MC220_QX = prove
   (`!(r:A ring) u d.
        u IN ring_carrier(poly_ring r (:1)) /\ poly_deg r u < d
        ==> u = ring_sum (poly_ring r (:1)) {s | s < d}
                 (\s. ring_mul (poly_ring r (:1)) (poly_const r (coeff s u))
                       (ring_pow (poly_ring r (:1)) (poly_var r one) s))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [MATCH_MP POLY_EXPAND th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `s:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coeff s (u:(1->num)->A) = ring_0 r` SUBST1_TAC THENL
     [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `poly_const r (ring_0 r) = ring_0 (poly_ring r
      (:1)):(1->num)->A`
    SUBST1_TAC THENL [REWRITE_TAC[mc219_prc3; POLY_CONST_0]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_POW THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]) in
  let mc221_id3 = prove
   (`!(R:B ring) a f g u.
       a IN ring_carrier R /\ f IN ring_carrier R /\ g IN ring_carrier R /\
       u IN ring_carrier R
       ==> ring_sub R (ring_mul R a (ring_mul R f g)) (ring_mul R u g) =
           ring_mul R (ring_sub R (ring_mul R a f) u) g`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let MC221_R2 = prove
   (`!(r:A ring) p f g i t.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\ 0 < poly_deg r p /\
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r (:1))
        ==> coeff t (poly_rem r (poly_mul r (poly_pow r (poly_var r one) i)
                                  (poly_mul r f g)) p) =
            ring_sum r {s | s < poly_deg r p}
             (\s. ring_mul r
                   (coeff s (poly_rem r
                      (poly_mul r (poly_pow r (poly_var r one) i) f) p))
                   (coeff t (poly_rem r
                      (poly_mul r (poly_pow r (poly_var r one) s) g) p)))`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    REWRITE_TAC[POLY_CLAUSES] THEN
    SUBGOAL_THEN `!n. ring_pow (poly_ring r (:1)) (poly_var r one) n
                      IN ring_carrier(poly_ring (r:A ring) (:1))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier r
                      ==> poly_const r c IN ring_carrier(poly_ring (r:A ring)
                        (:1))`
    ASSUME_TAC THENL
     [SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`;
      `ring_mul (poly_ring r (:1))
        (ring_pow (poly_ring r (:1)) (poly_var r one) i) (f:(1->num)->A)`]
      MC220_QD) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    ABBREV_TAC `u = poly_rem r (ring_mul (poly_ring r (:1))
        (ring_pow (poly_ring r (:1)) (poly_var r one) i) (f:(1->num)->A)) p`
          THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!s. coeff s (u:(1->num)->A) IN ring_carrier r` ASSUME_TAC
      THENL
     [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_rem r (ring_mul (poly_ring r (:1))
        (ring_pow (poly_ring r (:1)) (poly_var r one) i)
        (ring_mul (poly_ring r (:1)) f g)) p =
      poly_rem r (ring_mul (poly_ring r (:1)) u (g:(1->num)->A)) p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MC220_QE THEN ASM_SIMP_TAC[RING_MUL; mc221_id3] THEN
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring r (:1)) u (g:(1->num)->A) =
      ring_sum (poly_ring r (:1)) {s | s < poly_deg r (p:(1->num)->A)}
       (\s. ring_mul (poly_ring r (:1)) (poly_const r (coeff s u))
             (ring_mul (poly_ring r (:1))
               (ring_pow (poly_ring r (:1)) (poly_var r one) s) g))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `u:(1->num)->A`;
                     `poly_deg r (p:(1->num)->A)`] MC220_QX) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
      MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`;
        `\s. ring_mul (poly_ring r (:1)) (poly_const r (coeff s u))
               (ring_pow (poly_ring r (:1)) (poly_var r one) s):(1->num)->A`;
        `g:(1->num)->A`; `{s | s < poly_deg r (p:(1->num)->A)}`]
        RING_SUM_RMUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN X_GEN_TAC `s:num` THEN
        DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `p:(1->num)->A`;
      `{s | s < poly_deg r (p:(1->num)->A)}`; `\s. coeff s (u:(1->num)->A)`;
      `\s. ring_mul (poly_ring r (:1))
             (ring_pow (poly_ring r (:1)) (poly_var r one) s) (g:(1->num)->A)`]
      MC220_QL)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`;
      `\s. ring_mul (poly_ring r (:1)) (poly_const r (coeff s (u:(1->num)->A)))
             (poly_rem r (ring_mul (poly_ring r (:1))
                (ring_pow (poly_ring r (:1)) (poly_var r one) s)
                (g:(1->num)->A)) p)`;
      `t:num`; `{s | s < poly_deg r (p:(1->num)->A)}`] COEFF_POLY_SUM)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POLYNOMIAL; RING_MUL; POLY_REM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC(REWRITE_RULE[POLY_CLAUSES] COEFF_POLY_LMUL) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      REWRITE_TAC[RING_POLYNOMIAL] THEN ASM_SIMP_TAC[POLY_REM; RING_MUL]]) in
  let MC221_M2 = prove
   (`!(r:A ring) p f g.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\ 0 < poly_deg r p /\
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r (:1))
        ==> ring_det r {i | i < poly_deg r p}
             (\i t. coeff t (poly_rem r
                     (poly_mul r (poly_pow r (poly_var r one) i)
                       (poly_mul r f g)) p)) =
            ring_mul r
             (ring_det r {i | i < poly_deg r p}
               (\i t. coeff t (poly_rem r
                       (poly_mul r (poly_pow r (poly_var r one) i) f) p)))
             (ring_det r {i | i < poly_deg r p}
               (\i t. coeff t (poly_rem r
                       (poly_mul r (poly_pow r (poly_var r one) i) g) p)))`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `!h i t. h IN ring_carrier(poly_ring r (:1))
                    ==> coeff t (poly_rem r
                         (poly_mul r (poly_pow r (poly_var r one) i) h)
                         (p:(1->num)->A)) IN ring_carrier r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
      REWRITE_TAC[RING_POLYNOMIAL; POLY_CLAUSES] THEN
      MATCH_MP_TAC POLY_REM THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `{i | i < poly_deg r (p:(1->num)->A)}`;
      `\i t. coeff t (poly_rem r
              (poly_mul r (poly_pow r (poly_var r one) i) f) (p:(1->num)->A))`;
      `\i t. coeff t (poly_rem r
              (poly_mul r (poly_pow r (poly_var r one) i) g) (p:(1->num)->A))`]
      RING_DET_MUL)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_DET_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC MC221_R2 THEN ASM_REWRITE_TAC[]) in
  let mc221_id4 = prove
   (`!(R:B ring) p a f g h cc u1 u2.
       p IN ring_carrier R /\ a IN ring_carrier R /\ f IN ring_carrier R /\
       g IN ring_carrier R /\ h IN ring_carrier R /\ cc IN ring_carrier R /\
       u1 IN ring_carrier R /\ u2 IN ring_carrier R /\
       ring_divides R p (ring_sub R f (ring_add R g (ring_mul R cc h))) /\
       ring_divides R p (ring_sub R (ring_mul R a g) u1) /\
       ring_divides R p (ring_sub R (ring_mul R a h) u2)
       ==> ring_divides R p
            (ring_sub R (ring_mul R a f) (ring_add R u1 (ring_mul R cc u2)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub R (ring_mul R a f) (ring_add R u1 (ring_mul R cc u2)) =
      ring_add R (ring_add R
        (ring_mul R a (ring_sub R f (ring_add R g (ring_mul R cc h))))
        (ring_sub R (ring_mul R a g) u1))
       (ring_mul R cc (ring_sub R (ring_mul R a h) (u2:B)))`
    SUBST1_TAC THENL
     [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_ADD; RING_DIVIDES_LMUL]]) in
  let MC221_M3 = prove
   (`!(r:A ring) p f g h c.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\ 0 < poly_deg r p /\
        f IN ring_carrier(poly_ring r (:1)) /\
        g IN ring_carrier(poly_ring r (:1)) /\
        h IN ring_carrier(poly_ring r (:1)) /\ c IN ring_carrier r /\
        ring_divides (poly_ring r (:1)) p
         (ring_sub (poly_ring r (:1)) f
           (ring_add (poly_ring r (:1)) g
             (ring_mul (poly_ring r (:1)) (poly_const r c) h)))
        ==> !i t. coeff t (poly_rem r
                    (poly_mul r (poly_pow r (poly_var r one) i) f) p) =
                  ring_add r
                   (coeff t (poly_rem r
                     (poly_mul r (poly_pow r (poly_var r one) i) g) p))
                   (ring_mul r c
                     (coeff t (poly_rem r
                       (poly_mul r (poly_pow r (poly_var r one) i) h) p)))`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[POLY_CLAUSES] THEN
    SUBGOAL_THEN `ring_pow (poly_ring r (:1)) (poly_var r one) i
                  IN ring_carrier(poly_ring (r:A ring) (:1))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_const r c IN ring_carrier(poly_ring (r:A ring) (:1))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST]; ALL_TAC]
       THEN
    MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`;
      `ring_mul (poly_ring r (:1))
        (ring_pow (poly_ring r (:1)) (poly_var r one) i) (g:(1->num)->A)`]
      MC220_QD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`;
      `ring_mul (poly_ring r (:1))
        (ring_pow (poly_ring r (:1)) (poly_var r one) i) (h:(1->num)->A)`]
      MC220_QD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `poly_rem r (ring_mul (poly_ring r (:1))
        (ring_pow (poly_ring r (:1)) (poly_var r one) i) f) p =
      ring_add (poly_ring r (:1))
       (poly_rem r (ring_mul (poly_ring r (:1))
          (ring_pow (poly_ring r (:1)) (poly_var r one) i) g) p)
       (ring_mul (poly_ring r (:1)) (poly_const r c)
         (poly_rem r (ring_mul (poly_ring r (:1))
            (ring_pow (poly_ring r (:1)) (poly_var r one) i)
            (h:(1->num)->A)) p))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MC220_QU THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[RING_MUL; RING_ADD; POLY_REM];
        MATCH_MP_TAC(ARITH_RULE `0 < d /\ x <= d - 1 ==> x < d`) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_RING_ADD_LE THEN
        REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[POLY_REM; RING_MUL];
          ASM_SIMP_TAC[POLY_REM; RING_MUL];
          ASM_ARITH_TAC;
          MATCH_MP_TAC(REWRITE_RULE[POLY_CLAUSES] POLY_DEG_CMUL_LE) THEN
          ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN ASM_ARITH_TAC];
        MATCH_MP_TAC mc221_id4 THEN
        MAP_EVERY EXISTS_TAC [`g:(1->num)->A`; `h:(1->num)->A`] THEN
        ASM_SIMP_TAC[RING_MUL; POLY_REM]];
      ALL_TAC] THEN
    REWRITE_TAC[REWRITE_RULE[POLY_CLAUSES] COEFF_POLY_ADD] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[POLY_CLAUSES] COEFF_POLY_LMUL) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; POLY_REM; RING_MUL]) in
  let MC221_M4 = prove
   (`!(r:A ring) p c i t.
        p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\
        c IN ring_carrier r /\ i < poly_deg r p
        ==> coeff t (poly_rem r
              (poly_mul r (poly_pow r (poly_var r one) i) (poly_const r c)) p) =
            if t = i then c else ring_0 r`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    REWRITE_TAC[POLY_CLAUSES] THEN
    SUBGOAL_THEN `ring_pow (poly_ring r (:1)) (poly_var r one) i
                  IN ring_carrier(poly_ring (r:A ring) (:1))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_const r c IN ring_carrier(poly_ring (r:A ring) (:1))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST]; ALL_TAC]
       THEN
    SUBGOAL_THEN
     `poly_rem r (ring_mul (poly_ring r (:1))
        (ring_pow (poly_ring r (:1)) (poly_var r one) i) (poly_const r c)) p =
      ring_mul (poly_ring r (:1)) (poly_const r c)
        (ring_pow (poly_ring r (:1)) (poly_var r one) i):(1->num)->A`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MC220_QU THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `i:num` THEN
        ASM_SIMP_TAC[REWRITE_RULE[POLY_CLAUSES] POLY_DEG_CONST_VARPOW_LE];
        SUBGOAL_THEN
         `ring_mul (poly_ring r (:1))
            (ring_pow (poly_ring r (:1)) (poly_var r one) i) (poly_const r c) =
          ring_mul (poly_ring r (:1)) (poly_const r c)
            (ring_pow (poly_ring r (:1)) (poly_var r one) i):(1->num)->A`
        SUBST1_TAC THENL
         [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL; RING_DIVIDES_0]]];
      ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW]]) in
  let mc221_id9 = prove
   (`!(R:B ring) a b g.
       a IN ring_carrier R /\ b IN ring_carrier R /\ g IN ring_carrier R /\
       ring_sub R a (ring_1 R) = ring_mul R (ring_sub R b (ring_1 R)) g
       ==> ring_sub R (ring_mul R b a) (ring_1 R) =
           ring_mul R (ring_sub R b (ring_1 R)) (ring_add R a g)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `a = ring_add R (ring_sub R a (ring_1 R)) (ring_1 (R:B ring))`
    (fun th -> ONCE_REWRITE_TAC[th]) THENL [RING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN RING_TAC) in
  let mc221_id7 = prove
   (`!(R:B ring) a g w.
       a IN ring_carrier R /\ g IN ring_carrier R /\ w IN ring_carrier R
       ==> ring_sub R (ring_add R a g) (ring_add R w (ring_1 R)) =
           ring_add R (ring_sub R a (ring_1 R)) (ring_sub R g w)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let MC221_S = prove
   (`!(R:B ring) J x n.
        ring_ideal R J /\ x IN ring_carrier R /\
        ring_sub R (ring_pow R x n) (ring_1 R) IN J
        ==> !q. ?g. g IN ring_carrier R /\
                    ring_sub R (ring_pow R x (n * q)) (ring_1 R) =
                    ring_mul R (ring_sub R (ring_pow R x n) (ring_1 R)) g /\
                    ring_sub R g (ring_of_num R q) IN J`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [EXISTS_TAC `ring_0 (R:B ring)` THEN
      ASM_SIMP_TAC[MULT_CLAUSES; RING_POW_0; RING_SUB_REFL; RING_1; RING_0;
                   RING_MUL_RZERO; RING_SUB; RING_POW; RING_OF_NUM_0;
                   IN_RING_IDEAL_0];
      FIRST_X_ASSUM(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add R (ring_pow R x (n * q)) (g:B)` THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_POW];
        REWRITE_TAC[MULT_CLAUSES] THEN
        SIMP_TAC[RING_POW_ADD; ASSUME `(x:B) IN ring_carrier R`] THEN
        MATCH_MP_TAC mc221_id9 THEN ASM_SIMP_TAC[RING_POW];
        REWRITE_TAC[ring_of_num] THEN
        SUBGOAL_THEN
         `ring_sub R (ring_add R (ring_pow R x (n * q)) g)
            (ring_add R (ring_of_num R q) (ring_1 R)) =
          ring_add R (ring_sub R (ring_pow R x (n * q)) (ring_1 R))
            (ring_sub R g (ring_of_num R q):B)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC mc221_id7 THEN ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
          ALL_TAC] THEN
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[IN_RING_IDEAL_RMUL; RING_SUB; RING_POW; RING_1]]]) in
  let mc221_id10 = prove
   (`!(R:B ring) g a b x p y.
       g IN ring_carrier R /\ a IN ring_carrier R /\ b IN ring_carrier R /\
       x IN ring_carrier R /\ p IN ring_carrier R /\ y IN ring_carrier R /\
       ring_sub R g a = ring_add R (ring_mul R b x) (ring_mul R p y)
       ==> ring_sub R g (ring_add R a (ring_mul R b x)) = ring_mul R p y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `g = ring_add R (ring_sub R g a) (a:B)`
    (fun th -> ONCE_REWRITE_TAC[th]) THENL [RING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN RING_TAC) in
  let MC221_DJ = prove
   (`!P N j G.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ 0 < poly_deg integer_ring P /\
        G IN ring_carrier(poly_ring integer_ring (:1)) /\
        ring_sub (poly_ring integer_ring (:1)) G (poly_const integer_ring (&j))
        IN ideal_generated (poly_ring integer_ring (:1))
            {poly_const integer_ring (&N), P}
        ==> ?x. x IN ring_carrier(poly_ring integer_ring (:1)) /\
                !i t. i < poly_deg integer_ring P
                      ==> coeff t (poly_rem integer_ring
                            (poly_mul integer_ring
                              (poly_pow integer_ring
                                (poly_var integer_ring one) i) G) P) =
                          (if t = i then &j else &0) +
                          &N * coeff t (poly_rem integer_ring
                                 (poly_mul integer_ring
                                   (poly_pow integer_ring
                                     (poly_var integer_ring one) i) x) P)`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `!c. poly_const integer_ring c
                      IN ring_carrier(poly_ring integer_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST; INTEGER_RING;
                  IN_UNIV]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sub (poly_ring integer_ring (:1)) G (poly_const integer_ring (&j))
      IN ideal_generated (poly_ring integer_ring (:1))
          {poly_const integer_ring (&N), P}` THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_2; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->int`
     (X_CHOOSE_THEN `y:(1->num)->int` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `x:(1->num)->int` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `P:(1->num)->int`; `G:(1->num)->int`;
      `poly_const integer_ring (&j):(1->num)->int`; `x:(1->num)->int`;
      `&N:int`]
      MC221_M3) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
      SUBGOAL_THEN
       `ring_sub (poly_ring integer_ring (:1)) G
         (ring_add (poly_ring integer_ring (:1)) (poly_const integer_ring (&j))
           (ring_mul (poly_ring integer_ring (:1))
             (poly_const integer_ring (&N)) x)) =
        ring_mul (poly_ring integer_ring (:1)) P y`
      SUBST1_TAC THENL
       [MATCH_MP_TAC mc221_id10 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_DIVIDES_RMUL THEN
        ASM_REWRITE_TAC[RING_DIVIDES_REFL]];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[MC221_M4; INTEGER_RING; IN_UNIV]]) in
  let MC221_D1 = prove
   (`!P N j G l.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ 0 < poly_deg integer_ring P /\
        G IN ring_carrier(poly_ring integer_ring (:1)) /\
        ring_sub (poly_ring integer_ring (:1)) G (poly_const integer_ring (&j))
        IN ideal_generated (poly_ring integer_ring (:1))
            {poly_const integer_ring (&N), P} /\
        prime l /\ l divides N /\ ~(l divides j)
        ==> ~((&l:int) divides
              ring_det integer_ring {i | i < poly_deg integer_ring P}
               (\i t. coeff t (poly_rem integer_ring
                       (poly_mul integer_ring
                         (poly_pow integer_ring (poly_var integer_ring one) i)
                         G) P)))`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `N:num`; `j:num`; `G:(1->num)->int`]
      MC221_DJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->int` STRIP_ASSUME_TAC) THEN
    MP_TAC(BETA_RULE(ISPECL [`integer_ring`;
      `ideal_generated integer_ring {&l:int}`;
      `{i | i < poly_deg integer_ring (P:(1->num)->int)}`;
      `\i t. coeff t (poly_rem integer_ring
              (poly_mul integer_ring
                (poly_pow integer_ring (poly_var integer_ring one) i)
                G) (P:(1->num)->int))`; `&j:int`]
      RING_DET_DIAGONAL_CONGRUENCE)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_NUMSEG_LT; INTEGER_RING;
                  IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `t:num`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; INTEGER_RING; IN_UNIV;
               INTEGER_RING_DIVIDES; INTEGER_RING_SUB] THEN
      ASM_CASES_TAC `t:num = i` THENL
       [ASM_REWRITE_TAC[INT_ARITH `(a + b) - a:int = b`];
        SUBGOAL_THEN `~(i:num = t)` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[INT_ARITH `(&0 + b) - &0:int = b`]] THEN
      MATCH_MP_TAC(INTEGER_RULE `!d x y:int. d divides x ==> d divides (x * y)`)
      THEN ASM_REWRITE_TAC[GSYM num_divides];
      ALL_TAC] THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; INTEGER_RING; IN_UNIV;
             INTEGER_RING_DIVIDES; INTEGER_RING_SUB; INTEGER_RING_POW;
             CARD_NUMSEG_LT] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (INTEGER_RULE `!l a b:int. l divides a - b ==> l divides a ==> l divides
       b`))
    THEN
    MATCH_MP_TAC(TAUT `(q ==> F) ==> (p ==> q) ==> ~p`) THEN
    REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides] THEN
    ASM_MESON_TAC[PRIME_DIVEXP]) in
  let MC221_D2 = prove
   (`!P G l.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ 0 < poly_deg integer_ring P /\
        G IN ring_carrier(poly_ring integer_ring (:1)) /\
        ring_sub (poly_ring integer_ring (:1)) G (poly_const integer_ring (&l))
        IN ideal_generated (poly_ring integer_ring (:1))
            {poly_const integer_ring (&(l EXP 2)), P} /\
        prime l
        ==> ?u. ring_det integer_ring {i | i < poly_deg integer_ring P}
                 (\i t. coeff t (poly_rem integer_ring
                         (poly_mul integer_ring
                           (poly_pow integer_ring (poly_var integer_ring one) i)
                           G) P)) =
                &l pow (poly_deg integer_ring P) * u /\
                ~((&l:int) divides u)`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `l EXP 2`; `l:num`; `G:(1->num)->int`]
      MC221_DJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_det integer_ring {i | i < poly_deg integer_ring (P:(1->num)->int)}
       (\i t. (if t = i then &1 else &0) +
              &l * coeff t (poly_rem integer_ring
                    (poly_mul integer_ring
                      (poly_pow integer_ring (poly_var integer_ring one) i)
                      (x:(1->num)->int)) P))` THEN
    CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL [`integer_ring`;
        `{i | i < poly_deg integer_ring (P:(1->num)->int)}`;
        `\i t. (if t = i then &1 else &0) +
               &l * coeff t (poly_rem integer_ring
                     (poly_mul integer_ring
                       (poly_pow integer_ring (poly_var integer_ring one) i)
                       (x:(1->num)->int)) P)`; `&l:int`] RING_DET_CMUL)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; INTEGER_RING; IN_UNIV]; ALL_TAC] THEN
      REWRITE_TAC[INTEGER_RING; INTEGER_RING_POW; CARD_NUMSEG_LT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`integer_ring`;
      `ideal_generated integer_ring {&l:int}`;
      `{i | i < poly_deg integer_ring (P:(1->num)->int)}`;
      `\i t. (if t = i then &1 else &0) +
             &l * coeff t (poly_rem integer_ring
                   (poly_mul integer_ring
                     (poly_pow integer_ring (poly_var integer_ring one) i)
                     (x:(1->num)->int)) P)`; `&1:int`]
      RING_DET_DIAGONAL_CONGRUENCE)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_NUMSEG_LT; INTEGER_RING;
                  IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `t:num`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; INTEGER_RING; IN_UNIV;
               INTEGER_RING_DIVIDES; INTEGER_RING_SUB] THEN
      ASM_CASES_TAC `t:num = i` THENL
       [ASM_REWRITE_TAC[INT_ARITH `(a + b) - a:int = b`];
        SUBGOAL_THEN `~(i:num = t)` ASSUME_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[INT_ARITH `(&0 + b) - &0:int = b`]] THEN
      MATCH_MP_TAC(INTEGER_RULE `!d x y:int. d divides x ==> d divides (x * y)`)
      THEN REWRITE_TAC[INTEGER_RULE `!d:int. d divides d`];
      ALL_TAC] THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; INTEGER_RING; IN_UNIV;
             INTEGER_RING_DIVIDES; INTEGER_RING_SUB; INTEGER_RING_POW;
             CARD_NUMSEG_LT; INT_POW_ONE] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (INTEGER_RULE `!l a b:int. l divides a - b ==> l divides a ==> l divides
       b`))
    THEN
    MATCH_MP_TAC(TAUT `(q ==> F) ==> (p ==> q) ==> ~p`) THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]) in
  let MC221_IX = prove
   (`!l x y.
        prime l /\ ~(x = &0) /\ ~(y = &0)
        ==> index l (num_of_int(abs(x * y))) =
            index l (num_of_int(abs x)) + index l (num_of_int(abs y))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ABS_MUL] THEN
    SIMP_TAC[NUM_OF_INT_MUL; INT_ABS_POS] THEN MATCH_MP_TAC INDEX_MUL THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_REWRITE_TAC[INT_ABS_ZERO]) in
  let MC221_IXL = prove
   (`!l d u.
        prime l /\ ~((&l:int) divides u)
        ==> index l (num_of_int(abs(&l pow d * u))) = d`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(u:int = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((&l:int) divides u)` THEN
      ASM_REWRITE_TAC[INTEGER_RULE `!d:int. d divides &0`]; ALL_TAC] THEN
    SUBGOAL_THEN `~((&l:int) pow d = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[MC221_IX] THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM; INT_OF_NUM_POW; NUM_OF_INT_OF_NUM]
      THEN
    ASM_SIMP_TAC[INDEX_EXP; INDEX_REFL] THEN
    SUBGOAL_THEN `index l (num_of_int (abs u)) = 0` SUBST1_TAC THENL
     [REWRITE_TAC[INDEX_EQ_0] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      REWRITE_TAC[num_divides] THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]
        THEN
      ASM_REWRITE_TAC[INT_DIVIDES_RABS]; ALL_TAC] THEN
    MP_TAC(SPEC `l:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC) in
  let mc221_c1 = prove
   (`poly_const integer_ring (&1) = ring_1 (poly_ring integer_ring (:1))`,
    REWRITE_TAC[REWRITE_RULE[INTEGER_RING] (ISPEC `integer_ring` POLY_CONST_1);
                POLY_CLAUSES]) in
  let MC221_ST = prove
   (`!P N n q.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ 0 < poly_deg integer_ring P /\
        ring_sub (poly_ring integer_ring (:1))
         (ring_pow (poly_ring integer_ring (:1)) (poly_var integer_ring one) n)
         (ring_1 (poly_ring integer_ring (:1)))
        IN ideal_generated (poly_ring integer_ring (:1))
            {poly_const integer_ring (&N), P}
        ==> ?G. G IN ring_carrier(poly_ring integer_ring (:1)) /\
                ring_sub (poly_ring integer_ring (:1)) G
                 (poly_const integer_ring (&q))
                IN ideal_generated (poly_ring integer_ring (:1))
                    {poly_const integer_ring (&N), P} /\
                abs(poly_resultant integer_ring
                     (poly_sub integer_ring
                       (ring_pow (poly_ring integer_ring (:1))
                         (poly_var integer_ring one) (n * q))
                       (poly_const integer_ring (&1))) P) =
                abs(poly_resultant integer_ring
                     (poly_sub integer_ring
                       (ring_pow (poly_ring integer_ring (:1))
                         (poly_var integer_ring one) n)
                       (poly_const integer_ring (&1))) P) *
                abs(ring_det integer_ring {i | i < poly_deg integer_ring P}
                     (\i t. coeff t (poly_rem integer_ring
                             (poly_mul integer_ring
                               (poly_pow integer_ring
                                 (poly_var integer_ring one) i) G) P)))`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `poly_var integer_ring one
                  IN ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring integer_ring (:1)`;
      `ideal_generated (poly_ring integer_ring (:1))
         {poly_const integer_ring (&N), P}`;
      `poly_var integer_ring one`; `n:num`] MC221_S) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `G:(1->num)->int` STRIP_ASSUME_TAC o
      SPEC `q:num`) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_POLY_RING; INTEGER_RING_OF_NUM])
      THEN
    EXISTS_TAC `G:(1->num)->int` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[POLY_CLAUSES; mc221_c1] THEN
    SUBGOAL_THEN
     `!f. f IN ring_carrier(poly_ring integer_ring (:1))
          ==> abs(poly_resultant integer_ring f P) =
              abs(ring_det integer_ring {i | i < poly_deg integer_ring P}
                   (\i t. coeff t (poly_rem integer_ring
                           (ring_mul (poly_ring integer_ring (:1))
                             (ring_pow (poly_ring integer_ring (:1))
                               (poly_var integer_ring one) i) f) P)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`integer_ring`; `f:(1->num)->int`; `P:(1->num)->int`]
        (REWRITE_RULE[POLY_CLAUSES] MC220_L1)) THEN
      ASM_REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[INTEGER_RING; INT_ABS_NEG];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_1] THEN
    ASM_SIMP_TAC[REWRITE_RULE[POLY_CLAUSES] MC221_M2; RING_SUB; RING_POW;
                 RING_1; INTEGER_RING; INT_ABS_MUL]) in
  let mc221_id12 = prove
   (`!(R:B ring) p u.
       p IN ring_carrier R /\ u IN ring_carrier R
       ==> p = ring_add R u (ring_sub R p u)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let MC221_E2A = prove
   (`!P. P IN ring_carrier(poly_ring integer_ring (:1))
         ==> ?k. k IN ring_carrier(poly_ring integer_ring (:1)) /\
                 P = ring_add (poly_ring integer_ring (:1))
                      (poly_const integer_ring (P (\v. 0)))
                      (ring_mul (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `poly_var integer_ring one
                  IN ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. poly_const integer_ring c
                      IN ring_carrier(poly_ring integer_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST; INTEGER_RING;
                  IN_UNIV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `poly_var integer_ring one`;
                   `P:(1->num)->int`] MC220_QD) THEN
    REWRITE_TAC[MONIC_POLY_VAR; POLY_DEG_VAR; INTEGER_RING;
                INT_ARITH `~(&1:int = &0)`; ARITH] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `u = poly_rem integer_ring P (poly_var integer_ring one)` THEN
    REWRITE_TAC[ring_divides] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `x:(1->num)->int` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `P = ring_add (poly_ring integer_ring (:1)) u
           (ring_mul (poly_ring integer_ring (:1))
             (poly_var integer_ring one) x)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `ring_sub (poly_ring integer_ring (:1)) P u =
        ring_mul (poly_ring integer_ring (:1)) (poly_var integer_ring one) x`
          THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC mc221_id12 THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(P:(1->num)->int) (\v. 0) = coeff 0 u` SUBST1_TAC THENL
     [SUBGOAL_THEN `(P:(1->num)->int) (\v. 0) = coeff 0 P` SUBST1_TAC THENL
       [SIMP_TAC[coeff]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      REWRITE_TAC[REWRITE_RULE[POLY_CLAUSES] COEFF_POLY_ADD] THEN
      SIMP_TAC[REWRITE_RULE[POLY_CLAUSES] COEFF_POLY_VAR_MUL;
               RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL;
               ASSUME `x IN ring_carrier(poly_ring integer_ring (:1))`] THEN
      REWRITE_TAC[INTEGER_RING; INT_ADD_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_const integer_ring (coeff 0 u) = u` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`integer_ring`; `u:(1->num)->int`; `1`] MC220_QX) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      SUBGOAL_THEN `{s:num | s < 1} = {0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[RING_SUM_SING; RING_POW_0] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL; RING_1];
      FIRST_ASSUM ACCEPT_TAC]) in
  let MC221_CP = prove
   (`!l c. prime l /\ ~((&l:int) divides c)
           ==> ?x y. c * x + &(l EXP 2) * y = &1`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(&l:int, c)` MP_TAC THENL
     [SUBGOAL_THEN `coprime(&l:int, abs c)` MP_TAC THENL
       [SUBGOAL_THEN `abs c = &(num_of_int(abs c))` SUBST1_TAC THENL
         [SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]; ALL_TAC] THEN
        REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
        REWRITE_TAC[num_divides] THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]
          THEN
        ASM_REWRITE_TAC[INT_DIVIDES_RABS];
        REWRITE_TAC[INT_ABS] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        REWRITE_TAC[INTEGER_RULE `!a b:int. coprime(a,--b) <=> coprime(a,b)`]];
      REWRITE_TAC[GSYM INT_OF_NUM_POW] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
       (INTEGER_RULE `!a b:int. coprime(a,b) ==> coprime(b,a pow 2)`)) THEN
      REWRITE_TAC[int_coprime]]) in
  let mc221_id11 = prove
   (`!(R:B ring) x k c a b n.
       x IN ring_carrier R /\ k IN ring_carrier R /\ c IN ring_carrier R /\
       a IN ring_carrier R /\ b IN ring_carrier R /\ n IN ring_carrier R
       ==> ring_sub R (ring_mul R x (ring_mul R (ring_neg R a) k))
            (ring_add R (ring_mul R c a) (ring_mul R n b)) =
           ring_add R (ring_mul R n (ring_neg R b))
            (ring_mul R (ring_add R c (ring_mul R x k)) (ring_neg R a))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let MC221_E2 = prove
   (`!P N. P IN ring_carrier(poly_ring integer_ring (:1)) /\
           (?a b. P (\v. 0) * a + &N * b = &1)
           ==> ?Y. Y IN ring_carrier(poly_ring integer_ring (:1)) /\
                   ring_sub (poly_ring integer_ring (:1))
                    (ring_mul (poly_ring integer_ring (:1))
                      (poly_var integer_ring one) Y)
                    (ring_1 (poly_ring integer_ring (:1)))
                   IN ideal_generated (poly_ring integer_ring (:1))
                       {poly_const integer_ring (&N), P}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `poly_var integer_ring one
                  IN ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. poly_const integer_ring c
                      IN ring_carrier(poly_ring integer_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST; INTEGER_RING;
                  IN_UNIV]; ALL_TAC] THEN
    MP_TAC(SPEC `P:(1->num)->int` MC221_E2A) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(P:(1->num)->int) (\v. 0) * a + &N * b = &1` THEN
    ABBREV_TAC `c0 = (P:(1->num)->int) (\v. 0)` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `k:(1->num)->int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul (poly_ring integer_ring (:1))
                 (poly_const integer_ring (--a)) k` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SIMP_TAC[IDEAL_GENERATED_2; ASSUME `!c. poly_const integer_ring c
                      IN ring_carrier(poly_ring integer_ring (:1))`;
             ASSUME `P IN ring_carrier(poly_ring integer_ring (:1))`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `poly_const integer_ring (--b):(1->num)->int` THEN
    EXISTS_TAC `poly_const integer_ring (--a):(1->num)->int` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 (poly_ring integer_ring (:1)) =
      ring_add (poly_ring integer_ring (:1))
       (ring_mul (poly_ring integer_ring (:1))
         (poly_const integer_ring c0) (poly_const integer_ring a))
       (ring_mul (poly_ring integer_ring (:1))
         (poly_const integer_ring (&N)) (poly_const integer_ring b))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM mc221_c1] THEN
      UNDISCH_TAC `(c0:int) * a + &N * b = &1` THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[REWRITE_RULE[INTEGER_RING; POLY_CLAUSES]
                   (ISPEC `integer_ring` POLY_CONST_ADD);
                  REWRITE_RULE[INTEGER_RING; IN_UNIV; POLY_CLAUSES]
                   (ISPEC `integer_ring` POLY_CONST_MUL)];
      ALL_TAC] THEN
    REWRITE_TAC[REWRITE_RULE[INTEGER_RING; POLY_CLAUSES]
                 (ISPEC `integer_ring` POLY_CONST_NEG)] THEN
    MATCH_MP_TAC mc221_id11 THEN ASM_REWRITE_TAC[]) in
  let mc221_id5 = prove
   (`!(R:B ring) a b.
       a IN ring_carrier R /\ b IN ring_carrier R
       ==> ring_sub R (ring_mul R a b) (ring_1 R) =
           ring_add R (ring_mul R a (ring_sub R b (ring_1 R)))
                      (ring_sub R a (ring_1 R))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let mc221_pw = prove
   (`!(R:B ring) J a n.
       ring_ideal R J /\ a IN ring_carrier R /\ ring_sub R a (ring_1 R) IN J
       ==> ring_sub R (ring_pow R a n) (ring_1 R) IN J`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[ring_pow]
    THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; RING_1; IN_RING_IDEAL_0];
      ASM_SIMP_TAC[mc221_id5; RING_POW] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]]) in
  let mc222_id1 = prove
   (`!(R:B ring) a b c.
       a IN ring_carrier R /\ b IN ring_carrier R /\ c IN ring_carrier R
       ==> ring_sub R b (ring_1 R) =
           ring_sub R (ring_mul R c (ring_sub R (ring_mul R a b) a))
                      (ring_mul R (ring_sub R (ring_mul R a c) (ring_1 R))
                                  (ring_sub R b (ring_1 R)))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let MC222_E3 = prove
   (`!(R:B ring) J x y n m.
        ring_ideal R J /\ x IN ring_carrier R /\ y IN ring_carrier R /\
        ring_sub R (ring_mul R x y) (ring_1 R) IN J /\
        ring_sub R (ring_pow R x (n + m)) (ring_pow R x n) IN J
        ==> ring_sub R (ring_pow R x m) (ring_1 R) IN J`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `ring_pow R (x:B) n`; `ring_pow R (x:B) m`;
                   `ring_pow R (y:B) n`] mc222_id1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1; GSYM RING_MUL_POW] THEN
      MATCH_MP_TAC mc221_pw THEN ASM_SIMP_TAC[RING_MUL]]) in
  let MC222_E1W = prove
   (`!P N (w:(1->num)->int) d.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        w IN ring_carrier(poly_ring integer_ring (:1)) /\
        poly_deg integer_ring w < d /\
        (!s. s < d ==> &N divides coeff s w)
        ==> w IN ideal_generated (poly_ring integer_ring (:1))
                  {poly_const integer_ring (&N), P}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `poly_var integer_ring one
                  IN ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. poly_const integer_ring c
                      IN ring_carrier(poly_ring integer_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST; INTEGER_RING;
                  IN_UNIV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`; `w:(1->num)->int`; `d:num`] MC220_QX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM] THEN
    X_GEN_TAC `s:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:num`) THEN ASM_REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:int` SUBST1_TAC) THEN
    REWRITE_TAC[REWRITE_RULE[INTEGER_RING; IN_UNIV; POLY_CLAUSES]
                 (ISPEC `integer_ring` POLY_CONST_MUL)] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_POW] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT]) in
  let mc222_id2 = prove
   (`!(R:B ring) a b c e.
       a IN ring_carrier R /\ b IN ring_carrier R /\
       c IN ring_carrier R /\ e IN ring_carrier R
       ==> ring_sub R a b =
           ring_add R (ring_sub R (ring_sub R a c) (ring_sub R b e))
                      (ring_sub R c e)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let mc222_dvj = prove
   (`!P N z.
       P IN ring_carrier(poly_ring integer_ring (:1)) /\
       ring_divides (poly_ring integer_ring (:1)) P z
       ==> z IN ideal_generated (poly_ring integer_ring (:1))
                 {poly_const integer_ring (&N), P}`,
    REWRITE_TAC[ring_divides] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT] THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST; INTEGER_RING;
                IN_UNIV]) in
  let MC222_E1C = prove
   (`!P N f g.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ 0 < poly_deg integer_ring P /\
        f IN ring_carrier(poly_ring integer_ring (:1)) /\
        g IN ring_carrier(poly_ring integer_ring (:1)) /\
        (!t. t < poly_deg integer_ring P
             ==> coeff t (poly_rem integer_ring f P) rem &N =
                 coeff t (poly_rem integer_ring g P) rem &N)
        ==> ring_sub (poly_ring integer_ring (:1)) f g
            IN ideal_generated (poly_ring integer_ring (:1))
                 {poly_const integer_ring (&N), P}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `P:(1->num)->int`; `f:(1->num)->int`]
           MC220_QD) THEN
    MP_TAC(ISPECL [`integer_ring`; `P:(1->num)->int`; `g:(1->num)->int`]
           MC220_QD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring integer_ring (:1)`; `f:(1->num)->int`;
                   `g:(1->num)->int`; `poly_rem integer_ring f P`;
                   `poly_rem integer_ring g P`] mc222_id2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      CONJ_TAC THEN MATCH_MP_TAC mc222_dvj THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MC222_E1W THEN EXISTS_TAC `poly_deg integer_ring
        (P:(1->num)->int)` THEN
      ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ARITH_RULE `!x d. 0 < d /\ x <= d - 1 ==> x < d`) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_DEG_RING_SUB_LE THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        X_GEN_TAC `t:num` THEN DISCH_TAC THEN
        REWRITE_TAC[REWRITE_RULE[POLY_CLAUSES]
                     (ISPEC `integer_ring` COEFF_POLY_SUB)] THEN
        REWRITE_TAC[ring_sub; INTEGER_RING] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN
        ASM_REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE]]) in
  let MC222_E1 = prove
   (`!P N. P IN ring_carrier(poly_ring integer_ring (:1)) /\
           monic integer_ring P /\ 0 < poly_deg integer_ring P /\ 0 < N
           ==> ?n1 n2.
                 n1 < n2 /\
                 ring_sub (poly_ring integer_ring (:1))
                  (ring_pow (poly_ring integer_ring (:1))
                    (poly_var integer_ring one) n2)
                  (ring_pow (poly_ring integer_ring (:1))
                    (poly_var integer_ring one) n1)
                 IN ideal_generated (poly_ring integer_ring (:1))
                     {poly_const integer_ring (&N), P}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `poly_var integer_ring one
                  IN ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!a:int. &0 <= a rem &N /\ a rem &N < &N` ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC(SPECL [`a:int`; `&N:int`] INT_DIVISION) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[INT_ABS_NUM]];
      ALL_TAC] THEN
    ABBREV_TAC
     `code = \n t. if t < poly_deg integer_ring (P:(1->num)->int)
                   then coeff t (poly_rem integer_ring
                         (ring_pow (poly_ring integer_ring (:1))
                           (poly_var integer_ring one) n) P) rem &N
                   else &0` THEN
    SUBGOAL_THEN `?m n. ~(m = n) /\ (code:num->num->int) m = code n`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `~(!m n. (code:num->num->int) m = code n ==> m = n)`
      MP_TAC THENL
       [DISCH_TAC THEN MP_TAC num_INFINITE THEN REWRITE_TAC[INFINITE] THEN
        MP_TAC(ISPECL [`code:num->num->int`; `(:num)`] FINITE_IMAGE_INJ_EQ) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[IN_UNIV] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `{f:num->int |
           (!x. x IN {t | t < poly_deg integer_ring (P:(1->num)->int)}
                ==> f x IN {y:int | &0 <= y /\ y < &N}) /\
           (!x. ~(x IN {t | t < poly_deg integer_ring P}) ==> f x = &0)}` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_FUNSPACE THEN
          REWRITE_TAC[FINITE_NUMSEG_LT; FINITE_INT_SEG];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
          X_GEN_TAC `k:num` THEN EXPAND_TAC "code" THEN
          CONJ_TAC THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t < poly_deg integer_ring P
          ==> coeff t (poly_rem integer_ring
                        (ring_pow (poly_ring integer_ring (:1))
                          (poly_var integer_ring one) m) P) rem &N =
              coeff t (poly_rem integer_ring
                        (ring_pow (poly_ring integer_ring (:1))
                          (poly_var integer_ring one) n) P) rem &N`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `(code:num->num->int) m = code n` THEN EXPAND_TAC "code" THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `t:num`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ARITH_RULE `~(m:num = n) ==> m < n \/ n < m`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`m:num`; `n:num`];
      MAP_EVERY EXISTS_TAC [`n:num`; `m:num`]] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MC222_E1C THEN ASM_SIMP_TAC[RING_POW])
      in
  let MC222_E = prove
   (`!P l. P IN ring_carrier(poly_ring integer_ring (:1)) /\
           monic integer_ring P /\ 0 < poly_deg integer_ring P /\
           prime l /\ ~(&l divides P (\v. 0))
           ==> ?m0. 0 < m0 /\
                    ring_sub (poly_ring integer_ring (:1))
                     (ring_pow (poly_ring integer_ring (:1))
                       (poly_var integer_ring one) m0)
                     (ring_1 (poly_ring integer_ring (:1)))
                    IN ideal_generated (poly_ring integer_ring (:1))
                        {poly_const integer_ring (&(l EXP 2)), P}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `poly_var integer_ring one
                  IN ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `l EXP 2`] MC221_E2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MC221_CP THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `Y:(1->num)->int` STRIP_ASSUME_TAC)] THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `l EXP 2`] MC222_E1) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LT_NZ; EXP_EQ_0; PRIME_IMP_NZ];
      DISCH_THEN(X_CHOOSE_THEN `n1:num`
       (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC))] THEN
    EXISTS_TAC `n2 - n1:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MC222_E3 THEN
    MAP_EVERY EXISTS_TAC [`Y:(1->num)->int`; `n1:num`] THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    SUBGOAL_THEN `(n1:num) + (n2 - n1) = n2` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]) in
  let MC222_MD0 = prove
   (`!(P:(1->num)->int) f l.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ poly_deg integer_ring P = 0 /\
        f IN ring_carrier(poly_ring integer_ring (:1))
        ==> index l (num_of_int(abs(poly_resultant integer_ring f P))) = 0`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `f:(1->num)->int`; `P:(1->num)->int`]
           MC220_L1) THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING; LT; EMPTY_GSPEC;
                    RING_DET_EMPTY] THEN
    REWRITE_TAC[INTEGER_RING] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[INT_ABS_NEG; INT_ABS_NUM; NUM_OF_INT_OF_NUM; INDEX_1]) in
  let mc222_ix0 = prove
   (`!l x y. prime l /\ ~(x = &0) /\ ~((&l:int) divides y)
             ==> index l (num_of_int(abs(x * y))) = index l (num_of_int(abs
               x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(y:int = &0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[INTEGER_RULE `!x:int. x divides &0`]; ALL_TAC] THEN
    ASM_SIMP_TAC[MC221_IX] THEN
    MP_TAC(SPECL [`l:num`; `0`; `y:int`] MC221_IXL) THEN
    ASM_REWRITE_TAC[INT_POW; INT_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADD_CLAUSES]) in
  let MC222_MB = prove
   (`!P l m0 j.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ 0 < poly_deg integer_ring P /\ prime l /\
        (!n. 0 < n
             ==> ~(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) n)
                      (poly_const integer_ring (&1))) P = &0)) /\
        0 < m0 /\
        ring_sub (poly_ring integer_ring (:1))
         (ring_pow (poly_ring integer_ring (:1)) (poly_var integer_ring one) m0)
         (ring_1 (poly_ring integer_ring (:1)))
        IN ideal_generated (poly_ring integer_ring (:1))
            {poly_const integer_ring (&(l EXP 2)), P} /\
        0 < j /\ ~(l divides j)
        ==> index l (num_of_int(abs(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) (m0 * j))
                      (poly_const integer_ring (&1))) P))) =
            index l (num_of_int(abs(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) m0)
                      (poly_const integer_ring (&1))) P)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `l EXP 2`; `m0:num`; `j:num`] MC221_ST)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `G:(1->num)->int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `l EXP 2`; `j:num`; `G:(1->num)->int`;
                  `l:num`] MC221_D1) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE; DISCH_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_ABS_MUL] THEN
    MATCH_MP_TAC mc222_ix0 THEN ASM_SIMP_TAC[]) in
  let mc222_ixs = prove
   (`!l x d u. prime l /\ ~(x = &0) /\ ~((&l:int) divides u)
               ==> index l (num_of_int(abs(x * &l pow d * u))) =
                   index l (num_of_int(abs x)) + d`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(u:int = &0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[INTEGER_RULE `!x:int. x divides &0`]; ALL_TAC] THEN
    SUBGOAL_THEN `~((&l:int) pow d * u = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    ASM_SIMP_TAC[MC221_IX; MC221_IXL]) in
  let MC222_MS = prove
   (`!P l n.
        P IN ring_carrier(poly_ring integer_ring (:1)) /\
        monic integer_ring P /\ 0 < poly_deg integer_ring P /\ prime l /\
        ~(poly_resultant integer_ring
           (poly_sub integer_ring
             (ring_pow (poly_ring integer_ring (:1)) (poly_var integer_ring one)
               n)
             (poly_const integer_ring (&1))) P = &0) /\
        ring_sub (poly_ring integer_ring (:1))
         (ring_pow (poly_ring integer_ring (:1)) (poly_var integer_ring one) n)
         (ring_1 (poly_ring integer_ring (:1)))
        IN ideal_generated (poly_ring integer_ring (:1))
            {poly_const integer_ring (&(l EXP 2)), P}
        ==> index l (num_of_int(abs(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) (n * l))
                      (poly_const integer_ring (&1))) P))) =
            index l (num_of_int(abs(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) n)
                      (poly_const integer_ring (&1))) P))) +
            poly_deg integer_ring P`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `l EXP 2`; `n:num`; `l:num`] MC221_ST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `G:(1->num)->int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `G:(1->num)->int`; `l:num`] MC221_D2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[GSYM INT_ABS_MUL] THEN
    MATCH_MP_TAC mc222_ixs THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(P:(1->num)->int) l.
        ring_polynomial integer_ring P /\ monic integer_ring P /\ prime l /\
        ~((&l:int) divides P (\v. 0)) /\
        (!n. 0 < n
             ==> ~(poly_resultant integer_ring
                    (poly_sub integer_ring
                      (ring_pow (poly_ring integer_ring (:1))
                        (poly_var integer_ring one) n)
                      (poly_const integer_ring (&1))) P = &0))
        ==> ?m0. 0 < m0 /\
                 ?c. !j. 0 < j /\ ~(l divides j)
                         ==> !k. index l
                                  (num_of_int(abs(poly_resultant integer_ring
                                    (poly_sub integer_ring
                                      (ring_pow (poly_ring integer_ring (:1))
                                        (poly_var integer_ring one)
                                        (m0 * j * l EXP k))
                                      (poly_const integer_ring (&1))) P))) =
                                 poly_deg integer_ring P * k + c`,
    REPEAT GEN_TAC THEN REWRITE_TAC[RING_POLYNOMIAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `poly_var integer_ring one
                  IN ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. poly_const integer_ring c
                      IN ring_carrier(poly_ring integer_ring (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST; INTEGER_RING;
                  IN_UNIV]; ALL_TAC] THEN
    ASM_CASES_TAC `poly_deg integer_ring (P:(1->num)->int) = 0` THENL
     [EXISTS_TAC `1` THEN REWRITE_TAC[ARITH] THEN EXISTS_TAC `0` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MC222_MD0 THEN ASM_REWRITE_TAC[POLY_CLAUSES] THEN
      ASM_SIMP_TAC[RING_SUB; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < poly_deg integer_ring (P:(1->num)->int)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`P:(1->num)->int`; `l:num`] MC222_E) THEN ASM_REWRITE_TAC[]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `m0:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `m0:num` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `index l (num_of_int(abs(poly_resultant integer_ring
                   (poly_sub integer_ring
                     (ring_pow (poly_ring integer_ring (:1))
                       (poly_var integer_ring one) m0)
                     (poly_const integer_ring (&1))) (P:(1->num)->int))))` THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[EXP; MULT_CLAUSES; ADD_CLAUSES] THEN
      MATCH_MP_TAC MC222_MB THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(m0:num) * j * l EXP SUC k = (m0 * j * l EXP k) * l`
      SUBST1_TAC THENL [REWRITE_TAC[EXP; MULT_AC]; ALL_TAC] THEN
      MP_TAC(SPECL [`P:(1->num)->int`; `l:num`; `(m0:num) * j * l EXP k`]
             MC222_MS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_SIMP_TAC[LT_NZ; MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ] THEN
          ASM_ARITH_TAC;
          MP_TAC(ISPECL [`poly_ring integer_ring (:1)`;
            `ideal_generated (poly_ring integer_ring (:1))
              {poly_const integer_ring (&(l EXP 2)), P:(1->num)->int}`;
            `poly_var integer_ring one`; `m0:num`] MC221_S) THEN
          ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
          DISCH_THEN(MP_TAC o SPEC `(j:num) * l EXP k`) THEN
          DISCH_THEN(X_CHOOSE_THEN `g:(1->num)->int` STRIP_ASSUME_TAC) THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
          ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
        ARITH_TAC]]);;
