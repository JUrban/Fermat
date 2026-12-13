(* ========================================================================= *)
(* Two facts on the discriminant series Delta = q * prod (1 - q^n)^24 over a *)
(* field k of prime characteristic l: Delta^p is never a constant times      *)
(* Delta(q^p) for a prime                                                    *)
(* p other than l, and some polynomial G over k of degree M, with M nonzero  *)
(* in k, satisfies G(j) * Delta^M = 1.                                       *)
(* The Laurent series over k are laurent_field k with the constants          *)
(* laurent_const k; the image of an integer power series f is laurent_ofint  *)
(* k f; Delta is laurent_ofint k of q * modular_etaunit (modular_etaunit is  *)
(* the 24th power of the eta product); j is modular_jq k; G(j) is            *)
(* poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k) G; q *)
(* -> q^p is laurent_qexpand k p.                                            *)
(* The helper SB_OFINT_COEFF is a copy of a local lemma of                   *)
(* FLT/modcurve_thetaj.ml, which is not in this closure.                     *)
(* ========================================================================= *)

needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_tatej.ml";;

(* ------------------------------------------------------------------------- *)
(* Helper: carrier and coefficients of laurent_ofint k h for an integer      *)
(* power series h in one variable (h at the monomial q^i, cast to k).        *)
(* ------------------------------------------------------------------------- *)

let SB_OFINT_COEFF = prove
 (`!(k:A ring) (h:(num->num)->int).
       field k
       ==> laurent_ofint k h IN ring_carrier(laurent_field k) /\
           !i. laurent_coeff k i (laurent_ofint k h) =
               if &0 <= i
               then ring_of_int k (h (\j. if j = 0 then num_of_int i else 0))
               else ring_0 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int k ((h:(num->num)->int)
                  (\i. if i = 0 then m one else 0))) IN
    ring_carrier(powser_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
  REWRITE_TAC[laurent_ofint] THEN
  ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFF_EMBED; COEFF]);;

(* ------------------------------------------------------------------------- *)
(* For a field k of prime characteristic l, a prime p other than l and any c *)
(* in k,                                                                     *)
(* Delta^p is not laurent_const k c times laurent_qexpand k p Delta.         *)
(* ------------------------------------------------------------------------- *)

let STARBANK_DELTA_POW_NE =
  let sb_etaunit_values =
    let num_n n = mk_small_numeral n in
    let ep_tbl = Hashtbl.create 100 and rp_tbl = Hashtbl.create 300 in
    let rec ep m n =
      try Hashtbl.find ep_tbl (m,n) with Not_found ->
      let th =
        if m = 0 then
          CONV_RULE (RAND_CONV (BETA_CONV THENC NUM_REDUCE_CONV THENC
                                REWRITE_CONV[]))
                    (AP_THM (CONJUNCT1 eta_partial) (num_n n))
        else
          let th0 = SPECL [num_n (m - 1); num_n n] ETA_PARTIAL_STEP in
          let th1 = CONV_RULE (LAND_CONV (LAND_CONV NUM_SUC_CONV)) th0 in
          let th2 = CONV_RULE (RAND_CONV (NUM_REDUCE_CONV THENC
                                          REWRITE_CONV[])) th1 in
          let ths = ep (m - 1) n ::
                    (if m <= n then [ep (m - 1) (n - m)] else []) in
          CONV_RULE (RAND_CONV (REWRITE_CONV ths THENC REAL_RAT_REDUCE_CONV))
                    th2 in
      (Hashtbl.add ep_tbl (m,n) th; th) in
    let deu n = TRANS (SPEC (num_n n) dedekind_eta_unit) (ep n n) in
    let deus = map deu (0--8) in
    let rec SUMEXP_CONV tm =
      let nn = rand(rand(rator tm)) in
      if dest_small_numeral nn = 0 then REWR_CONV SUM_SING_NUMSEG tm
      else (LAND_CONV (RAND_CONV num_CONV) THENC
            REWR_CONV (CONJUNCT2 SUM_CLAUSES_NUMSEG) THENC
            REWRITE_CONV[LE_0] THENC
            LAND_CONV SUMEXP_CONV) tm in
    let rp0 = INST [`dedekind_eta_unit`,`a:num->real`]
                (SPEC_ALL (CONJUNCT1 rpowser_pow))
    and rps k' = INST [`dedekind_eta_unit`,`a:num->real`; num_n k',`k:num`]
                   (SPEC_ALL (CONJUNCT2 rpowser_pow)) in
    let rec rp k n =
      try Hashtbl.find rp_tbl (k,n) with Not_found ->
      let th =
        if k = 0 then
          CONV_RULE (RAND_CONV (BETA_CONV THENC NUM_REDUCE_CONV THENC
                                REWRITE_CONV[]))
                    (AP_THM rp0 (num_n n))
        else
          let th0 = AP_THM (rps (k - 1)) (num_n n) in
          let th1 = CONV_RULE (LAND_CONV (LAND_CONV NUM_SUC_CONV)) th0 in
          let prev = map (rp (k - 1)) (0--n) in
          CONV_RULE (RAND_CONV (REWRITE_CONV[rpowser_mul] THENC
                                TRY_CONV BETA_CONV THENC SUMEXP_CONV THENC
                                DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC
                                REWRITE_CONV(deus @ prev) THENC
                                REAL_RAT_REDUCE_CONV)) th1 in
      (Hashtbl.add rp_tbl (k,n) th; th) in
    let value n =
      let th1 = CONV_RULE (LAND_CONV BETA_CONV)
                  (AP_THM TATEJ_RC_ETAUNIT (num_n n)) in
      let th2 = TRANS th1 (rp 24 n) in
      let c = dest_realintconst (rand(concl th2)) in
      let lhs = rand(lhand(concl th2)) in
      let gl = mk_eq(lhs, mk_intconst c) in
      prove(gl, REWRITE_TAC[int_eq; int_neg_th; int_of_num_th] THEN
                ACCEPT_TAC th2) in
    end_itlist CONJ (map value (0--8)) in
  let sb_ring_sum_ends = prove
   (`!(r:A ring) (f:int->A) (J:int).
          &0 < J /\ (!j. &0 < j /\ j < J ==> f j = ring_0 r) /\
          f (&0) IN ring_carrier r /\ f J IN ring_carrier r
          ==> ring_sum r {j | &0 <= j /\ j <= J} f = ring_add r (f (&0)) (f J)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `ring_sum r {&0, J} (f:int->A)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY ASM_INT_ARITH_TAC THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_INT_ARITH_TAC);
      SUBGOAL_THEN `~(&0:int = J)` ASSUME_TAC THENL
       [ASM_INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_SING; IN_SING; RING_SUM_SING]]) in
  let sb_coeff_pow_low = prove
   (`!(k:A ring) (z:((1->num)->A)#((1->num)->A)->bool) (J:int).
       field k /\ z IN ring_carrier(laurent_field k) /\ &0 < J /\
       (!i. i < &0 ==> laurent_coeff k i z = ring_0 k) /\
       laurent_coeff k (&0) z = ring_1 k /\
       (!i. &0 < i /\ i < J ==> laurent_coeff k i z = ring_0 k)
       ==> !p. (!i. i < &0
                    ==> laurent_coeff k i (ring_pow (laurent_field k) z p) =
                        ring_0 k) /\
               laurent_coeff k (&0) (ring_pow (laurent_field k) z p) =
               ring_1 k /\
               (!i. &0 < i /\ i < J
                    ==> laurent_coeff k i (ring_pow (laurent_field k) z p) =
                        ring_0 k) /\
               laurent_coeff k J (ring_pow (laurent_field k) z p) =
               ring_mul k (ring_of_num k p) (laurent_coeff k J z)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[ring_pow] THEN
      ASM_SIMP_TAC[GSYM LAURENT_CONST_1; LAURENT_CONST; RING_1; RING_OF_NUM_0;
                   RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN
     `ring_pow (laurent_field k) (z:((1->num)->A)#((1->num)->A)->bool) p IN
      ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                   `ring_pow (laurent_field k)
                      (z:((1->num)->A)#((1->num)->A)->bool) p`; `0`]
                  LAURENT_COEFF_MUL) THEN
    ASM_SIMP_TAC[INT_NEG_0; INT_ADD_RID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[ring_pow; th]) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_INT_ARITH_TAC;
      SUBGOAL_THEN `{j:int | &0 <= j /\ j <= &0} = {&0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_SUM_SING; INT_SUB_REFL; RING_MUL_LID; RING_1;
                     RING_MUL]];
      X_GEN_TAC `i:int` THEN STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:int` THEN STRIP_TAC THEN
      ASM_CASES_TAC `a:int = &0` THENL
       [ASM_SIMP_TAC[INT_SUB_RZERO; RING_MUL_RZERO; RING_1];
        SUBGOAL_THEN
         `laurent_coeff k a (z:((1->num)->A)#((1->num)->A)->bool) = ring_0 k`
        SUBST1_TAC THENL
         [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_INT_ARITH_TAC);
          ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER]]];
      W(fun (asl,w) -> MP_TAC(ISPECL [`k:A ring`; rand(lhand w); `J:int`]
                                     sb_ring_sum_ends)) THEN
      ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_MUL_RID; RING_1; RING_MUL;
                   LAURENT_COEFF_IN_CARRIER; INT_SUB_RZERO; INT_SUB_REFL;
                   RING_OF_NUM; ring_of_num; RING_ADD_RDISTRIB]]) in
  let sb_ofint_t = prove
   (`!k:A ring. laurent_ofint k (poly_var integer_ring 0) = laurent_t k`,
    GEN_TAC THEN REWRITE_TAC[laurent_ofint; laurent_t] THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
    REWRITE_TAC[poly_var; monomial_var; INTEGER_RING] THEN
    SUBGOAL_THEN
     `((\i. if i = 0 then m one else 0) = (\i. if i = 0 then 1 else 0) <=>
       m one = 1) /\
      (m = (\i:1. if i = one then 1 else 0) <=> m one = 1)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN EQ_TAC THENL
       [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[];
        DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o SPEC `one`) THEN REWRITE_TAC[];
        DISCH_TAC THEN X_GEN_TAC `x:1` THEN
        MP_TAC(SPEC `x:1` one) THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[]];
      COND_CASES_TAC THEN REWRITE_TAC[RING_OF_INT_1; RING_OF_INT_0]]) in
  let sb_laurent_coeff_cmul = prove
   (`!(k:A ring) c w i.
          field k /\ c IN ring_carrier k /\ w IN ring_carrier(laurent_field k)
          ==> laurent_coeff k i
                (ring_mul (laurent_field k) (laurent_embed k (poly_const k c))
                          w) =
              ring_mul k c (laurent_coeff k i w)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_REP) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:(1->num)->A`; `m:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN `poly_const k (c:A) IN ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LRF_EMBED) THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:num`] LRF_T_POW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                   `laurent_embed k (s:(1->num)->A)`;
                   `laurent_embed k (poly_const k (c:A))`;
                   `ring_pow (laurent_field k) (laurent_t (k:A ring)) m`]
      LRF_MUL_DIV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (laurent_embed k (poly_const k (c:A)))
        (laurent_embed k s) =
      laurent_embed k (poly_mul k (poly_const k c) s)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_REP; LRF_POWSER_CLOSED] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    MATCH_MP_TAC COEFF_POLY_LMUL THEN
    UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]) in
  let sb_delta_pow_ne_j = prove
   (`!(k:A ring) l p (c0:A) J.
          field k /\ ring_char k = l /\ prime l /\ prime p /\ ~(p = l) /\
          c0 IN ring_carrier k /\ 0 < J /\ ~(p divides J) /\
          (!j. 0 < j /\ j < J
               ==> &l divides modular_etaunit (\i. if i = 0 then j else 0)) /\
          ~(&l divides modular_etaunit (\i. if i = 0 then J else 0))
          ==> ~(ring_pow (laurent_field k)
                 (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                    (poly_var integer_ring 0) modular_etaunit))
                 p =
                ring_mul (laurent_field k) (laurent_const k c0)
                 (laurent_qexpand k p
                   (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                      (poly_var integer_ring 0)
                                      modular_etaunit))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit) =
      ring_mul (laurent_field k) (laurent_t k)
               (laurent_ofint (k:A ring) modular_etaunit)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM sb_ofint_t] THEN
      MP_TAC(SPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      REWRITE_TAC[TATEJ_ETAUNIT_CARRIER; POWSER_VAR; IN_SING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `modular_etaunit`] SB_OFINT_COEFF) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `laurent_t (k:A ring) IN ring_carrier(laurent_field k)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM sb_ofint_t] THEN ASM_SIMP_TAC[SB_OFINT_COEFF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_ofint (k:A ring) modular_etaunit`;
                   `&J:int`] sb_coeff_pow_low) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN REPEAT CONJ_TAC THENL
       [SIMP_TAC[GSYM INT_NOT_LE];
        REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; sb_etaunit_values;
                    RING_OF_INT_1];
        X_GEN_TAC `i:int` THEN STRIP_TAC THEN
        SUBGOAL_THEN `?n. (i:int) = &n` (CHOOSE_THEN SUBST_ALL_TAC) THENL
         [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
        ASM_SIMP_TAC[INT_POS; NUM_OF_INT_OF_NUM; RING_OF_INT_EQ_0]];
      DISCH_THEN(MP_TAC o SPEC `p:num`) THEN STRIP_TAC] THEN
    SUBGOAL_THEN `~((&p:int) divides &p + &J)` ASSUME_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_ADD; GSYM num_divides] THEN
      ASM_MESON_TAC[NUMBER_RULE `(p:num) divides p + J <=> p divides J`];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&p + &J)`) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; LAURENT_COEFF_MUL_T_POW;
                 INT_ADD_SUB2; INT_ADD_SUB] THEN
    REWRITE_TAC[laurent_const] THEN
    ASM_SIMP_TAC[sb_laurent_coeff_cmul; LAURENT_QEXPAND; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; INT_POS; NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_MUL;
                RING_OF_INT_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(&l:int,&p)` MP_TAC THENL
     [REWRITE_TAC[GSYM num_coprime] THEN
      ASM_MESON_TAC[DISTINCT_PRIME_COPRIME];
      ASM_MESON_TAC[INTEGER_RULE
       `!a b c:int. coprime(a,b) /\ a divides b * c ==> a divides c`]]) in
  prove
   (`!(k:A ring) l p (c:A).
          field k /\ prime l /\ ring_char k = l /\ prime p /\ ~(p = l) /\
          c IN ring_carrier k
          ==> ~(ring_pow (laurent_field k)
                 (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                    (poly_var integer_ring 0) modular_etaunit))
                 p =
                ring_mul (laurent_field k) (laurent_const k c)
                 (laurent_qexpand k p
                   (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                      (poly_var integer_ring 0)
                                      modular_etaunit))))`,
    let ndiv = prove
     (`!p q n. prime p /\ prime q /\ ~(p = q) ==> ~(p divides q EXP n)
         \/ n = 0`,
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[PRIME_DIVEXP; prime; PRIME_1]) in
    let cases_tac =
      REWRITE_TAC[IMP_CONJ_ALT]
          THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[sb_etaunit_values; INT_DIVIDES_RNEG; GSYM num_divides] THEN
      CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[] in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `l = 2 \/ l = 3 \/ 5 <= l` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `l:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `l = 4` THENL
       [ASM_MESON_TAC[PRIME_CONV `prime 4`]; ASM_ARITH_TAC];
      MATCH_MP_TAC sb_delta_pow_ne_j THEN MAP_EVERY EXISTS_TAC [`l:num`; `8`]
          THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`p:num`; `2`; `3`] ndiv) THEN
        ASM_REWRITE_TAC[PRIME_2; ARITH];
        cases_tac];
      MATCH_MP_TAC sb_delta_pow_ne_j THEN MAP_EVERY EXISTS_TAC [`l:num`; `3`]
          THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`p:num`; `3`; `1`] ndiv) THEN
        ASM_REWRITE_TAC[PRIME_CONV `prime 3`; ARITH; EXP_1];
        cases_tac];
      MATCH_MP_TAC sb_delta_pow_ne_j THEN MAP_EVERY EXISTS_TAC [`l:num`; `1`]
          THEN
      ASM_REWRITE_TAC[ARITH; DIVIDES_ONE] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `~(0 < j /\ j < 1)`; sb_etaunit_values] THEN
      REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
      UNDISCH_TAC `l divides 24` THEN
      REWRITE_TAC[ARITH_RULE `24 = 2 EXP 3 * 3`] THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
      MP_TAC(SPECL [`l:num`; `2`; `3`] ndiv) THEN
      MP_TAC(SPECL [`l:num`; `3`; `1`] ndiv) THEN
      ASM_REWRITE_TAC[PRIME_2; PRIME_CONV `prime 3`; EXP_1; ARITH] THEN
      ASM_MESON_TAC[ARITH_RULE `5 <= l ==> ~(l = 2) /\ ~(l = 3)`]]);;

(* ------------------------------------------------------------------------- *)
(* The Hasse hypothesis keeps t and G over Z with their coefficient          *)
(* conditions, but its identity is assumed in laurent_field k after the      *)
(* cast: laurent_ofint k t = G(j) * Delta^(l-1), G mapped by laurent_const k *)
(* o ring_of_int k. The identity over Z implies this one.                    *)
(* ------------------------------------------------------------------------- *)

(* Helper of STARBANK_STARK. *)
let SB_JQ_DELTA_SMALL = prove
 (`!k:A ring.
        field k /\ (ring_char k = 2 \/ ring_char k = 3)
        ==> ring_mul (laurent_field k) (modular_jq k)
             (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                (poly_var integer_ring 0) modular_etaunit)) =
            ring_1 (laurent_field k)`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_of_num (laurent_field k) 24 = ring_0 (laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    SUBGOAL_THEN `ring_of_num k 24 = ring_0 (k:A ring)` SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC DIVIDES_CONV;
      ASM_MESON_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULAR_TATELAURENT_JINV;
               GSYM MODULAR_TATELAURENT_DISC] THEN
  MP_TAC(SPEC `k:A ring` MODULAR_TATELAURENT_ELLIPTIC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[modular_tatelaurent; ec_jinv; ec_c4; ec_b2; ec_b4; ring_div]
      THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD; RING_MUL;
               RING_OF_NUM; RING_1; RING_0; SB_OFINT_COEFF; RING_POW_ONE;
               RING_ADD_RZERO; RING_SUB_RZERO; RING_MUL_LID; RING_INV] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_INV; RING_MUL_LINV]);;

(* Helper of STARBANK_STARK. *)
let SB_OFINT_CONST = prove
 (`!(k:A ring) (t:(num->num)->int).
        field k /\
        (!m. 1 <= m
             ==> ring_of_int k (t (\j. if j = 0 then m else 0)) = ring_0 k)
        ==> laurent_ofint k t = laurent_const k (ring_of_int k (t (\j. 0)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[SB_OFINT_COEFF; LAURENT_CONST; RING_OF_INT] THEN
  X_GEN_TAC `i:int` THEN ASM_CASES_TAC `i:int = &0` THEN
  ASM_REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; COND_ID] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `~(i:int = &0)` THEN UNDISCH_TAC `&0 <= (i:int)` THEN
  SPEC_TAC(`i:int`,`i:int`) THEN REWRITE_TAC[GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ] THEN ARITH_TAC);;

(* Helper of STARBANK_STARK. *)
let SB_POLY_DEG_OFINT = prove
 (`!(k:A ring) (G:(1->num)->int) n.
        G IN ring_carrier(poly_ring integer_ring (:1)) /\
        poly_deg integer_ring G = n /\
        ~(ring_of_int k (coeff n G) = ring_0 k)
        ==> (ring_of_int k o G) IN ring_carrier(poly_ring k (:1)) /\
            poly_deg k (ring_of_int k o G) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial k (ring_of_int (k:A ring) o
      (G:(1->num)->int))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `integer_ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_POLYNOMIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. coeff d (ring_of_int (k:A ring) o (G:(1->num)->int)) =
        ring_of_int k (coeff d G)`
  ASSUME_TAC THENL [REWRITE_TAC[COEFF; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_DEG_EQ_FROM_LE THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[POLY_DEG_LE_COEFF_EQ] THEN X_GEN_TAC `d:num` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `G:(1->num)->int`; `n:num`]
         POLY_DEG_LE_COEFF_EQ) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; LE_REFL; INTEGER_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[RING_OF_INT_0]);;

(* Helper of STARBANK_STARK. *)
let SB_POLY_EXTEND_OFINT = prove
 (`!(k:A ring) (s:B ring) (h:A->B) (x:V->B) (G:(V->num)->int).
        ring_homomorphism(k,s) h
        ==> poly_extend (k,s) h x (ring_of_int k o G) =
            poly_extend (integer_ring,s) (h o ring_of_int k) x G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_ring,s:B ring) ((h:A->B) o ring_of_int
       (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{m | ~((G:(V->num)->int) m = ring_0 integer_ring)}`;
                 `integer_ring`; `s:B ring`;
                 `(h:A->B) o ring_of_int (k:A ring)`;
                 `G:(V->num)->int`; `x:V->B`] POLY_EXTEND_SUPERSET) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`{m | ~((G:(V->num)->int) m = ring_0 integer_ring)}`;
                 `k:A ring`; `s:B ring`; `h:A->B`;
                 `ring_of_int (k:A ring) o (G:(V->num)->int)`; `x:V->B`]
         POLY_EXTEND_SUPERSET) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; o_THM; INTEGER_RING] THEN
    MESON_TAC[RING_OF_INT_0];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM]]);;

let STARBANK_STARK = prove
 (`!(k:A ring) l.
        field k /\ prime l /\ ring_char k = l /\
        (5 <= l
         ==> ?(t:(num->num)->int) (G:(1->num)->int).
               t IN ring_carrier(powser_ring integer_ring {0}) /\
               G IN ring_carrier(poly_ring integer_ring (:1)) /\
               (!m. 1 <= m ==> &l divides t (\j. if j = 0 then m else 0)) /\
               ~(&l divides t (\j. 0)) /\
               poly_deg integer_ring G = l - 1 /\
               coeff (l - 1) G = t (\j. 0) /\
               laurent_ofint k t =
               ring_mul (laurent_field k)
                (poly_extend (integer_ring,laurent_field k)
                  (laurent_const k o ring_of_int k) (\v. modular_jq k) G)
                (ring_pow (laurent_field k)
                  (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                     (poly_var integer_ring 0)
                                     modular_etaunit))
                  (l - 1)))
        ==> ?M. 1 <= M /\ ~(ring_of_num k M = ring_0 k) /\
                ?G. G IN ring_carrier(poly_ring k (:1)) /\ poly_deg k G = M /\
                    ring_mul (laurent_field k)
                     (poly_extend (k,laurent_field k) (laurent_const k)
                       (\v. modular_jq k) G)
                     (ring_pow (laurent_field k)
                       (laurent_ofint k (ring_mul
                           (powser_ring integer_ring {0})
                                          (poly_var integer_ring 0)
                                          modular_etaunit))
                       M) =
                    ring_1 (laurent_field k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) modular_etaunit`]
         SB_OFINT_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `k:A ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC `5 <= l` THENL
   [ALL_TAC;
    SUBGOAL_THEN `l = 2 \/ l = 3` ASSUME_TAC THENL
     [MP_TAC(ASSUME `prime l`) THEN
      SUBGOAL_THEN `l < 5` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SPEC_TAC(`l:num`,`n:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[PRIME_0; PRIME_1] THEN
      CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `1` THEN
    ASM_SIMP_TAC[LE_REFL; RING_OF_NUM_1; FIELD_NONTRIVIAL] THEN
    EXISTS_TAC `poly_var (k:A ring) (one:1)` THEN
    ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_DEG_VAR; FIELD_NONTRIVIAL;
                 POLY_EXTEND_VAR; RING_POW_1] THEN
    MATCH_MP_TAC SB_JQ_DELTA_SMALL THEN ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `G:(1->num)->int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_int k (t (\j:num. 0)) = ring_0 (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:(num->num)->int`] SB_OFINT_CONST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT_EQ_0]; DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:(1->num)->int`; `l - 1`]
         SB_POLY_DEG_OFINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_int k (t (\j:num. 0)) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  ABBREV_TAC `c = ring_of_int k (t (\j:num. 0)):A` THEN
  SUBGOAL_THEN
   `ring_inv k c IN ring_carrier k /\ ~(ring_inv k c = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC]
      THEN
  SUBGOAL_THEN
   `poly_const k (ring_inv k c) IN ring_carrier(poly_ring (k:A ring) (:1))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST]; ALL_TAC]
       THEN
  EXISTS_TAC `l - 1` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul (poly_ring k (:1)) (poly_const k (ring_inv k c))
                (ring_of_int (k:A ring) o (G:(1->num)->int))` THEN
  ASM_SIMP_TAC[RING_MUL; POLY_DEG_CONST_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_field (k:A ring)`; `(:1)`;
                 `laurent_const (k:A ring)`; `(\v:1. modular_jq (k:A ring))`]
         RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_UNIV];
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL)] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[th; POLY_EXTEND_CONST; SB_POLY_EXTEND_OFINT]) THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; POLY_EXTEND; RING_POW] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th])
      THEN
  MP_TAC(ISPECL [`ring_inv k (c:A)`; `c:A`]
   (MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism (k,laurent_field k) (laurent_const
         (k:A ring))`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[FIELD_MUL_LINV] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1]);;

