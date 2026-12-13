(* ========================================================================= *)
(* The theta operator on the Laurent j-series and the supersingular product. *)
(* Over an algebraically closed field k of characteristic q >= 5, with       *)
(* 12 m + 4 e4 + 6 e6 = q - 1, e4 <= 2 and e6 <= 1:                          *)
(*   theta(jq)^(q - 1) (prod (jq - a))^2 = jq^(8m+2e4+4e6)                   *)
(*                                          (jq - 1728)^(6m+2e4+2e6),        *)
(* the product over the supersingular j-invariants a other than 0, 1728.     *)
(* The proof compares                                                        *)
(* sixth powers: theta(jq)^6 = jq^4 (jq - 1728)^3 Delta over any field, the  *)
(* Delta product identity of modcurve_deltajq.ml and a count of the          *)
(* supersingular set fix X^6 = Y^6, and X = Y follows from equal orders and  *)
(* lowest coefficients because 6 is a unit in k.                             *)
(* A consequence: if S is monic and separable of degree m with S(0), S(1728) *)
(* nonzero and e4 <= 1, and theta(jq)^((q-1)/2) S(jq) = (-1)^((q-1)/2)       *)
(* jq^(4m+e4+2e6) (jq - 1728)^(3m+e4+e6), then the supersingular             *)
(* j-invariants are the roots of X^e4 (X - 1728)^e6 S.                       *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "FLT/modcurve_thetaj.ml";;
needs "FLT/modcurve_deltajq.ml";;
needs "FLT/modcurve_ssjcount.ml";;

(* The image of 1728 = 2^6 3^3 in a field of characteristic q >= 5 is        *)
(* nonzero.                                                                  *)
let RING_OF_NUM_1728_NZ = prove
   (`!q (k:A ring).
       prime q /\ 5 <= q /\ field k /\ ring_char k = q
       ==> ~(ring_of_num k 1728 = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    SUBGOAL_THEN `1728 = 2 EXP 6 * 3 EXP 3` SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_ARITH_TAC);;

(* The weight arithmetic of 12 m + 4 e4 + 6 e6 = q - 1 for q >= 5 prime to   *)
(* 3: e4 = [q MOD 3 = 2], e6 = [q MOD 4 = 3] and m = q DIV 12.               *)
let SSJSET_WEIGHT_ARITH =
  let h = prove
   (`!m c. (12 * m + c) MOD 3 = c MOD 3 /\ (12 * m + c) MOD 4 = c MOD 4 /\
           (12 * m + c) DIV 12 = m + c DIV 12`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `12 * m = (4 * m) * 3`; MOD_MULT_ADD] THEN
    REWRITE_TAC[ARITH_RULE `(4 * m) * 3 = (3 * m) * 4`; MOD_MULT_ADD] THEN
    REWRITE_TAC[ARITH_RULE `(3 * m) * 4 = m * 12`] THEN
    SIMP_TAC[DIV_MULT_ADD; ARITH_EQ]) in
  prove
   (`!q m e4 e6.
       5 <= q /\ ~(q MOD 3 = 0) /\ 12 * m + 4 * e4 + 6 * e6 = q - 1 /\
       e4 <= 2 /\ e6 <= 1
       ==> (if q MOD 3 = 2 then 1 else 0) = e4 /\
           (if q MOD 4 = 3 then 1 else 0) = e6 /\ q DIV 12 = m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `q = 12 * m + (4 * e4 + 6 * e6 + 1)` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
    REWRITE_TAC[h] THEN
    SUBGOAL_THEN `(e4 = 0 \/ e4 = 1 \/ e4 = 2) /\ (e6 = 0 \/ e6 = 1)`
    MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ADD_CLAUSES]);;

let LAURENT_THETA_JQ_SS_PRODUCT =
  let gcts_lcm = prove
   (`!(k:A ring) z w.
          field k /\ z IN ring_carrier(laurent_field k) /\
          w IN ring_carrier(laurent_field k) /\
          ~(z = ring_0(laurent_field k)) /\ ~(w = ring_0(laurent_field k))
          ==> laurent_coeff k (laurent_ord k z + laurent_ord k w)
                (ring_mul (laurent_field k) z w) =
              ring_mul k (laurent_coeff k (laurent_ord k z) z)
                         (laurent_coeff k (laurent_ord k w) w)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `a = laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool)` THEN
    ABBREV_TAC `b = laurent_ord k (w:((1->num)->A)#((1->num)->A)->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z")) THEN
    ABBREV_TAC `n = num_of_int(abs a + abs b)` THEN
    SUBGOAL_THEN `--(&n) <= (a:int) /\ --(&n) <= (b:int)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `&n = abs a + abs b:int` MP_TAC THENL
       [EXPAND_TAC "n" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
        INT_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[RIGHT_FORALL_IMP_THM]
     (ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
              `w:((1->num)->A)#((1->num)->A)->bool`; `n:num`]
      LAURENT_COEFF_MUL)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:int` THEN
      DISCH_TAC THENL
       [REMOVE_THEN "z" MATCH_MP_TAC; REMOVE_THEN "w" MATCH_MP_TAC] THEN
      ASM_INT_ARITH_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN
     `ring_sum k {j | --(&n) <= j /\ j <= (a + b) + &n}
        (\j. ring_mul k (laurent_coeff k j z)
                        (laurent_coeff k ((a + b) - j) w)) =
      ring_sum k {j | --(&n) <= j /\ j <= (a + b) + &n}
        (\j. if j = a
             then ring_mul k (laurent_coeff k a z) (laurent_coeff k b w)
             else ring_0 (k:A ring))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      BETA_TAC THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[INT_ARITH `(a + b) - a:int = b`]; ALL_TAC] THEN
      SUBGOAL_THEN `j < a \/ (a + b) - j < b:int` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~(j:int = a)` THEN INT_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_COEFF_IN_CARRIER];
        ASM_SIMP_TAC[RING_MUL_RZERO; LAURENT_COEFF_IN_CARRIER]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    SUBGOAL_THEN `a <= (a + b) + &n:int` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]) in
  let gcts_c0pow = prove
   (`!(k:A ring) u m.
       field k /\ u IN ring_carrier(laurent_field k) /\
       ~(u = ring_0(laurent_field k)) /\ laurent_ord k u = &0 /\
       laurent_coeff k (&0) u = ring_1 k
       ==> ~(ring_pow (laurent_field k) u m = ring_0(laurent_field k)) /\
           laurent_ord k (ring_pow (laurent_field k) u m) = &0 /\
           laurent_coeff k (&0) (ring_pow (laurent_field k) u m) = ring_1 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_ORD_POW; INT_MUL_RZERO] THEN
    SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
     [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
      MP_TAC(ISPECL [`k:A ring`; `0`; `&0:int`] LAURENT_COEFF_T_POW) THEN
      ASM_REWRITE_TAC[ring_pow] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:((1->num)->A)#((1->num)->A)->bool`;
                   `ring_pow (laurent_field k)
                      (u:((1->num)->A)#((1->num)->A)->bool) m`] gcts_lcm) THEN
    ASM_SIMP_TAC[RING_POW; LAURENT_ORD_POW; INT_MUL_RZERO; INT_ADD_LID] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1]) in
  let gcts_cadd_tac =
    let rec find t =
      if is_comb t && is_comb(rator t) && is_comb(rator(rator t)) &&
         name_of(rator(rator(rator t))) = "laurent_coeff" &&
         is_comb(rand t) && is_comb(rator(rand t)) &&
         is_comb(rator(rator(rand t))) &&
         (try name_of(rator(rator(rator(rand t)))) = "ring_add" with _ -> false)
      then t
      else if is_comb t then try find(rator t) with _ -> find(rand t)
      else failwith "find" in
    fun (asl,w as g) ->
      let t = find w in
      let s = rand t in
      (MP_TAC(ISPECL [rand(rator(rator t)); lhand s; rand s; rand(rator t)]
         LAURENT_COEFF_ADD) THEN
       ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
         REPEAT((MATCH_MP_TAC RING_ADD THEN CONJ_TAC) ORELSE
                MATCH_MP_TAC RING_POW) THEN
         ASM_REWRITE_TAC[];
         DISCH_THEN SUBST1_TAC]) g in
  let gcts_six = prove
   (`!(k:A ring) x y.
       field k /\ ~(ring_of_num k 6 = ring_0 k) /\
       x IN ring_carrier(laurent_field k) /\ y IN ring_carrier(laurent_field k)
           /\
       ~(x = ring_0(laurent_field k)) /\ ~(y = ring_0(laurent_field k)) /\
       laurent_ord k x = laurent_ord k y /\
       laurent_coeff k (laurent_ord k x) x = laurent_coeff k (laurent_ord k y)
           y /\
       ring_pow (laurent_field k) x 6 = ring_pow (laurent_field k) y 6
       ==> x = y`,
    let fr1 = prove
     (`!(r:B ring) x y. field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
         ~(y = ring_0 r) ==> ring_mul r (ring_div r x y) y = x`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID; RING_INV])
    and fr2 = INTEGRAL_DOMAIN_RULE
     `!(r:B ring) a c. integral_domain r /\ a IN ring_carrier r /\ c IN
         ring_carrier r /\
         ~(c = ring_0 r) /\ c = ring_mul r a c ==> a = ring_1 r`
    and fr3 = INTEGRAL_DOMAIN_RULE
     `!(r:B ring) u y. integral_domain r /\ u IN ring_carrier r /\ y IN
         ring_carrier r /\
         ~(y = ring_0 r) /\
         ring_pow r (ring_mul r u y) 6 = ring_pow r y 6
         ==> ring_pow r u 6 = ring_1 r`
    and rr4 = RING_RULE
     `!(r:B ring) u. u IN ring_carrier r
         ==> ring_mul r (ring_sub r u (ring_1 r))
               (ring_add r (ring_pow r u 0) (ring_add r (ring_pow r u 1)
                 (ring_add r (ring_pow r u 2) (ring_add r (ring_pow r u 3)
                   (ring_add r (ring_pow r u 4) (ring_pow r u 5)))))) =
             ring_sub r (ring_pow r u 6) (ring_1 r)`
    and rr5 = RING_RULE
     `!(r:B ring). ring_add r (ring_1 r) (ring_add r (ring_1 r)
         (ring_add r (ring_1 r) (ring_add r (ring_1 r)
           (ring_add r (ring_1 r) (ring_1 r))))) = ring_of_num r 6` in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    ABBREV_TAC `u = ring_div (laurent_field k) x
                      (y:((1->num)->A)#((1->num)->A)->bool)` THEN
    SUBGOAL_THEN `u IN ring_carrier(laurent_field(k:A ring)) /\
                  ring_mul (laurent_field k) u y = x`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[fr1; RING_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN `~(u = ring_0(laurent_field(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_mul (laurent_field k) u y =
                   (x:((1->num)->A)#((1->num)->A)->bool)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ord k (u:((1->num)->A)#((1->num)->A)->bool) = &0`
        ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `u:((1->num)->A)#((1->num)->A)->bool`;
         `y:((1->num)->A)#((1->num)->A)->bool`] LAURENT_ORD_MUL) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `y:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `laurent_coeff k (&0) (u:((1->num)->A)#((1->num)->A)->bool) =
        ring_1 k` ASSUME_TAC THENL
     [MATCH_MP_TAC fr2 THEN
      EXISTS_TAC `laurent_coeff k (laurent_ord k y)
          (y:((1->num)->A)#((1->num)->A)->bool)` THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LAURENT_COEFF_IN_CARRIER] THEN
      MP_TAC(ISPECL [`k:A ring`; `u:((1->num)->A)#((1->num)->A)->bool`;
          `y:((1->num)->A)#((1->num)->A)->bool`] gcts_lcm) THEN
      ASM_REWRITE_TAC[INT_ADD_LID] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow (laurent_field k) u 6 = ring_1(laurent_field(k:A
        ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC fr3 THEN EXISTS_TAC `y:((1->num)->A)#((1->num)->A)->bool`
         THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ABBREV_TAC `R = ring_add (laurent_field k) (ring_pow (laurent_field k) u 0)
       (ring_add (laurent_field k) (ring_pow (laurent_field k) u 1)
       (ring_add (laurent_field k) (ring_pow (laurent_field k) u 2)
       (ring_add (laurent_field k) (ring_pow (laurent_field k) u 3)
       (ring_add (laurent_field k) (ring_pow (laurent_field k) u 4)
         (ring_pow (laurent_field (k:A ring)) u 5)))))` THEN
    SUBGOAL_THEN `laurent_coeff k (&0) R = ring_of_num (k:A ring) 6` ASSUME_TAC
    THENL
     [EXPAND_TAC "R" THEN REPEAT gcts_cadd_tac THEN
      ASM_SIMP_TAC[gcts_c0pow] THEN REWRITE_TAC[rr5];
      ALL_TAC] THEN
    SUBGOAL_THEN `R IN ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN
      REPEAT((MATCH_MP_TAC RING_ADD THEN CONJ_TAC) ORELSE
             MATCH_MP_TAC RING_POW) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(R = ring_0(laurent_field(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `laurent_coeff k (&0) R = ring_of_num (k:A ring) 6` THEN
      ASM_SIMP_TAC[LRF_COEFF_0] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `u = ring_1(laurent_field(k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                     `u:((1->num)->A)#((1->num)->A)->bool`] rr4) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
      MP_TAC(ISPECL [`laurent_field(k:A ring)`;
                     `ring_sub (laurent_field k) u (ring_1 (laurent_field (k:A
                         ring)))`;
                     `R:((1->num)->A)#((1->num)->A)->bool`] FIELD_MUL_EQ_0) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; DISCH_THEN SUBST1_TAC]
          THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_mul (laurent_field k) u y =
        (x:((1->num)->A)#((1->num)->A)->bool)` THEN
    ASM_SIMP_TAC[RING_MUL_LID] THEN MESON_TAC[]) in
  let gcts_jqsub = prove
   (`!(k:A ring) a.
       field k /\ a IN ring_carrier k
       ==> ring_sub (laurent_field k) (modular_jq k) (laurent_const k a)
             IN ring_carrier(laurent_field k) /\
           ~(ring_sub (laurent_field k) (modular_jq k) (laurent_const k a) =
             ring_0(laurent_field k)) /\
           laurent_ord k (ring_sub (laurent_field k) (modular_jq k)
             (laurent_const k a)) = -- &1 /\
           laurent_coeff k (-- &1) (ring_sub (laurent_field k) (modular_jq k)
             (laurent_const k a)) = ring_1 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` MODULAR_JQ_COEFF_NEG1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ABBREV_TAC `z = ring_sub (laurent_field k) (modular_jq k)
                      (laurent_const (k:A ring) a)` THEN
    SUBGOAL_THEN `z IN ring_carrier(laurent_field(k:A ring))` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[MODULAR_JQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_coeff k (-- &1) z = ring_1 (k:A ring) /\
       !i. i < -- &1 ==> laurent_coeff k i z = ring_0 k` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `!i. laurent_coeff k i z =
         ring_add k (laurent_coeff k i (modular_jq k))
           (ring_neg k (if i = &0 then a else ring_0 (k:A ring)))`
      ASSUME_TAC THENL
       [GEN_TAC THEN EXPAND_TAC "z" THEN REWRITE_TAC[ring_sub] THEN
        MP_TAC(ISPECL [`k:A ring`; `modular_jq (k:A ring)`;
          `ring_neg (laurent_field k) (laurent_const (k:A ring) a)`; `i:int`]
          LAURENT_COEFF_ADD) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; MODULAR_JQ]; DISCH_THEN
            SUBST1_TAC] THEN
        ASM_SIMP_TAC[LAURENT_COEFF_NEG];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[INT_ARITH `~(-- &1 = (&0:int))`] THEN
      ASM_SIMP_TAC[RING_NEG_0; RING_ADD_RZERO; RING_1] THEN
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(&0 <= (i:int) + &1) /\ ~(i = &0)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(i:int) < -- &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[MODULAR_JQ; RING_NEG_0; RING_ADD_RZERO; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0(laurent_field(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `laurent_coeff k (-- &1) z = ring_1 (k:A ring)` THEN
      ASM_SIMP_TAC[LRF_COEFF_0] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]) in
  let gcts_powf = prove
   (`!(k:A ring) x n.
       field k /\ x IN ring_carrier(laurent_field k) /\
       ~(x = ring_0(laurent_field k))
       ==> ring_pow (laurent_field k) x n IN ring_carrier(laurent_field k) /\
           ~(ring_pow (laurent_field k) x n = ring_0(laurent_field k)) /\
           laurent_ord k (ring_pow (laurent_field k) x n) =
           &n * laurent_ord k x /\
           laurent_coeff k (&n * laurent_ord k x)
             (ring_pow (laurent_field k) x n) =
           ring_pow k (laurent_coeff k (laurent_ord k x) x) n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_ORD_POW; RING_POW] THEN
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
     [REWRITE_TAC[ring_pow; INT_MUL_LZERO] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]
         THEN
      MP_TAC(ISPECL [`k:A ring`; `0`; `&0:int`] LAURENT_COEFF_T_POW) THEN
      ASM_REWRITE_TAC[ring_pow] THEN SIMP_TAC[];
      POP_ASSUM STRIP_ASSUME_TAC] THEN
    REWRITE_TAC[ring_pow] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW] THEN
    SUBGOAL_THEN `&(SUC n) * laurent_ord k x =
                  laurent_ord k (x:((1->num)->A)#((1->num)->A)->bool) +
                  &n * laurent_ord k x` SUBST1_TAC THENL
     [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:((1->num)->A)#((1->num)->A)->bool`;
                   `ring_pow (laurent_field k)
                      (x:((1->num)->A)#((1->num)->A)->bool) n`] gcts_lcm) THEN
    ASM_SIMP_TAC[RING_POW; LAURENT_ORD_POW]) in
  let gcts_prodjq = prove
   (`!(k:A ring) s.
       field k /\ FINITE s /\ s SUBSET ring_carrier k
       ==> ring_product (laurent_field k) s
             (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const k a))
             IN ring_carrier(laurent_field k) /\
           ~(ring_product (laurent_field k) s
             (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const k
                 a)) =
             ring_0(laurent_field k)) /\
           laurent_ord k (ring_product (laurent_field k) s
             (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const k
                 a))) =
           --(&(CARD s)) /\
           laurent_coeff k (--(&(CARD s))) (ring_product (laurent_field k) s
             (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const k
                 a))) =
           ring_1 k`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      REWRITE_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; INT_NEG_0; RING_1] THEN
      SUBGOAL_THEN `!i. laurent_coeff k i (ring_1(laurent_field k)) =
          if i = &0 then ring_1 k else ring_0 (k:A ring)` ASSUME_TAC THENL
       [GEN_TAC THEN ASM_SIMP_TAC[GSYM LAURENT_CONST_1] THEN
        ASM_SIMP_TAC[LAURENT_CONST; RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
      ASM_SIMP_TAC[INT_LT_IMP_NE; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:A`; `s:A->bool`] THEN
    ABBREV_TAC `w = ring_product (laurent_field k) s
        (\a. ring_sub (laurent_field k) (modular_jq k)
               (laurent_const (k:A ring) a))` THEN
    STRIP_TAC THEN REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC th THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`] gcts_jqsub) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `z = ring_sub (laurent_field k) (modular_jq k)
                      (laurent_const (k:A ring) b)` THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES] THEN
    SUBGOAL_THEN `--(&(SUC(CARD(s:A->bool)))) = -- &1 + --(&(CARD s)):int`
    SUBST1_TAC THENL
     [REWRITE_TAC[ADD1; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                   `w:((1->num)->A)#((1->num)->A)->bool`] gcts_lcm) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                   `w:((1->num)->A)#((1->num)->A)->bool`] LAURENT_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; RING_MUL_LID; RING_1]) in
  let gcts_theta = prove
   (`!k:A ring.
       field k
       ==> laurent_theta k (modular_jq k) IN ring_carrier(laurent_field k) /\
           ~(laurent_theta k (modular_jq k) = ring_0(laurent_field k)) /\
           laurent_ord k (laurent_theta k (modular_jq k)) = -- &1 /\
           laurent_coeff k (-- &1) (laurent_theta k (modular_jq k)) =
           ring_neg k (ring_1 k)`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `k:A ring` MODULAR_JQ_COEFF_NEG1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `modular_jq (k:A ring)`] LAURENT_THETA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
    ABBREV_TAC `z = laurent_theta k (modular_jq (k:A ring))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(fun fth ->
    SUBGOAL_THEN `laurent_coeff k (-- &1) z = ring_neg k (ring_1 (k:A ring)) /\
       !i. i < -- &1 ==> laurent_coeff k i z = ring_0 k` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[fth] THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_OF_INT_NEG; RING_OF_INT_1; RING_MUL_RID; RING_NEG;
                   RING_1] THEN
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(&0 <= (i:int) + &1)` ASSUME_TAC THENL
       [UNDISCH_TAC `(i:int) < -- &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[MODULAR_JQ; RING_MUL_RZERO; RING_OF_INT];
      ALL_TAC]) THEN
    SUBGOAL_THEN `~(z = ring_0(laurent_field(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `laurent_coeff k (-- &1) z = ring_neg k (ring_1 (k:A ring))`
          THEN
      ASM_SIMP_TAC[LRF_COEFF_0] THEN DISCH_THEN(MP_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL]) in
  let gcts_g3 =
    let gen3 = INTEGRAL_DOMAIN_RULE
     `!(r:B ring) j d tj td e4 te4 e6.
        integral_domain r /\ j IN ring_carrier r /\ d IN ring_carrier r /\
        tj IN ring_carrier r /\ td IN ring_carrier r /\ e4 IN ring_carrier r /\
        te4 IN ring_carrier r /\ e6 IN ring_carrier r /\
        ~(e4 = ring_0 r) /\
        ring_mul r j d = ring_pow r e4 3 /\
        ring_add r (ring_mul r j td) (ring_mul r d tj) =
        ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r e4 2) te4) /\
        ring_sub r (ring_mul r e4 td)
          (ring_mul r (ring_mul r (ring_of_num r 3) te4) d) = ring_mul r e6 d
        ==> ring_mul r tj d = ring_neg r (ring_mul r (ring_pow r e4 2) e6)` in
    let th3 = prove
     (`!(k:A ring) x.
         field k /\ x IN ring_carrier(laurent_field k)
         ==> laurent_theta k (ring_pow (laurent_field k) x 3) =
             ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
               (ring_mul (laurent_field k) (ring_pow (laurent_field k) x 2)
                 (laurent_theta k x))`,
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_RULE `!r x:B. x IN ring_carrier r
                     ==> ring_pow r x 3 = ring_mul r x (ring_mul r x x)`] THEN
      ASM_SIMP_TAC[LAURENT_THETA_MUL; RING_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `!r x t:B. x IN ring_carrier r /\ t IN ring_carrier r
          ==> ring_add r (ring_mul r x (ring_add r (ring_mul r x t)
                                                  (ring_mul r x t)))
                         (ring_mul r (ring_mul r x x) t) =
              ring_mul r (ring_of_num r 3) (ring_mul r (ring_pow r x 2) t)`)
                  THEN
      ASM_SIMP_TAC[LAURENT_THETA]) in
    prove
     (`!k:A ring.
         field k
         ==> ring_mul (laurent_field k) (laurent_theta k (modular_jq k))
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0:num})
                   (poly_var integer_ring 0) modular_etaunit)) =
             ring_neg (laurent_field k)
               (laurent_ofint k
                 (ring_mul (powser_ring integer_ring {0:num})
                   (ring_pow (powser_ring integer_ring {0:num}) modular_eisen4
                       2)
                   modular_eisen6))`,
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW;
            MODULAR_EISEN46_DELTA_CARRIER]) THEN
      SUBGOAL_THEN
       `~(laurent_ofint k modular_eisen4 = ring_0(laurent_field (k:A ring)))`
      ASSUME_TAC THENL
       [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&0)`) THEN
        ASM_SIMP_TAC[LAURENT_OFINT_COEFF; LRF_COEFF_0; INT_LE_REFL;
            NUM_OF_INT_OF_NUM] THEN
        REWRITE_TAC[modular_eisen4; COND_ID] THEN
        ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; FIELD_NONTRIVIAL];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul (laurent_field k) (modular_jq k)
          (laurent_ofint k
            (ring_mul (powser_ring integer_ring {0:num})
              (poly_var integer_ring 0) modular_etaunit)) =
        ring_pow (laurent_field (k:A ring)) (laurent_ofint k modular_eisen4) 3`
      ASSUME_TAC THENL
       [MP_TAC(ISPEC `k:A ring` MODULAR_TATELAURENT_C4_POW_3) THEN
        ASM_SIMP_TAC[MODULAR_TATELAURENT_C4; MODULAR_TATELAURENT_DISC] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_add (laurent_field k)
          (ring_mul (laurent_field k) (modular_jq k)
            (laurent_theta k (laurent_ofint k
              (ring_mul (powser_ring integer_ring {0:num})
                (poly_var integer_ring 0) modular_etaunit))))
          (ring_mul (laurent_field k)
            (laurent_ofint k
              (ring_mul (powser_ring integer_ring {0:num})
                (poly_var integer_ring 0) modular_etaunit))
            (laurent_theta k (modular_jq k))) =
        ring_mul (laurent_field k) (ring_of_num (laurent_field k) 3)
          (ring_mul (laurent_field k)
            (ring_pow (laurent_field k) (laurent_ofint k modular_eisen4) 2)
            (laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o AP_TERM `laurent_theta (k:A ring)`) THEN
        SIMP_TAC[LAURENT_THETA_MUL; th3; MODULAR_JQ; LAURENT_OFINT_COEFF;
                 ASSUME `field (k:A ring)`];
        ALL_TAC] THEN
      MATCH_MP_TAC gen3 THEN
      MAP_EVERY EXISTS_TAC
       [`modular_jq (k:A ring)`;
        `laurent_theta (k:A ring) (laurent_ofint k
           (ring_mul (powser_ring integer_ring {0:num})
             (poly_var integer_ring 0) modular_etaunit))`;
        `laurent_theta (k:A ring) (laurent_ofint k modular_eisen4)`] THEN
      ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN; MODULAR_JQ;
                   LAURENT_THETA; LAURENT_OFINT_COEFF;
                       LAURENT_E4_THETA_DELTA_SUB]) in
  let gcts_pow6 =
    let gen5 = INTEGRAL_DOMAIN_RULE
     `!(r:B ring) j d tj e4 e6.
        integral_domain r /\ j IN ring_carrier r /\ d IN ring_carrier r /\
        tj IN ring_carrier r /\ e4 IN ring_carrier r /\ e6 IN ring_carrier r /\
        ~(e4 = ring_0 r) /\
        ring_mul r j d = ring_pow r e4 3 /\
        ring_mul r tj d = ring_neg r (ring_mul r (ring_pow r e4 2) e6) /\
        ring_sub r (ring_pow r e4 3) (ring_pow r e6 2) =
        ring_mul r (ring_of_num r 1728) d
        ==> ring_pow r tj 6 =
            ring_mul r (ring_mul r (ring_pow r j 4)
                         (ring_pow r (ring_sub r j (ring_of_num r 1728)) 3)) d`
                             in
    prove
     (`!k:A ring.
         field k
         ==> ring_pow (laurent_field k) (laurent_theta k (modular_jq k)) 6 =
             ring_mul (laurent_field k)
               (ring_mul (laurent_field k)
                 (ring_pow (laurent_field k) (modular_jq k) 4)
                 (ring_pow (laurent_field k)
                   (ring_sub (laurent_field k) (modular_jq k)
                     (ring_of_num (laurent_field k) 1728)) 3))
               (laurent_ofint k (ring_mul (powser_ring integer_ring {0:num})
                   (poly_var integer_ring 0) modular_etaunit))`,
      GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC gen5 THEN
      MAP_EVERY EXISTS_TAC [`laurent_ofint (k:A ring) modular_eisen4`;
                            `laurent_ofint (k:A ring) modular_eisen6`] THEN
      MP_TAC(ISPEC `k:A ring` LAURENT_JQ_MUL_DELTA_OFINT) THEN
      MP_TAC(AP_TERM `laurent_ofint (k:A ring)` MODULAR_EISEN4_CUBE_SUB_SQ) THEN
      MP_TAC(SPEC `k:A ring` gcts_g3) THEN ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `d = (laurent_ofint (k:A ring) (ring_mul (powser_ring
          integer_ring {0:num})
                   (poly_var integer_ring 0) modular_etaunit))` THEN
      SUBGOAL_THEN `d IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC
          THENL
       [EXPAND_TAC "d" THEN
        ASM_SIMP_TAC[LAURENT_OFINT_COEFF; MODULAR_EISEN46_DELTA_CARRIER];
        ALL_TAC] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; MATCH_MP RING_HOMOMORPHISM_SUB th;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_POW; RING_MUL;
        RING_OF_NUM; MODULAR_EISEN46_DELTA_CARRIER]) THEN
      REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[LAURENT_FIELD; FIELD_IMP_INTEGRAL_DOMAIN;
                   MODULAR_JQ; LAURENT_THETA; LAURENT_OFINT_COEFF]) in
  let gcts_s1pow = prove
     (`!q (k:A ring) (w:A->num).
         algebraically_closed_field k /\ prime q /\ ring_char k = q /\
         (!a. ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728) ==> w a = 1)
         ==> ring_product (laurent_field k)
              (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
              (\a. ring_pow (laurent_field k)
                    (ring_sub (laurent_field k) (modular_jq k) (laurent_const k
                        a))
                    (12 DIV w a)) =
             ring_pow (laurent_field k)
              (ring_product (laurent_field k)
                (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
                (\a. ring_sub (laurent_field k) (modular_jq k)
                      (laurent_const k a))) 12`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`laurent_field (k:A ring)`;
        `\a:A. ring_sub (laurent_field k) (modular_jq k) (laurent_const k a)`;
        `ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k 1728}`; `12`]
       RING_PRODUCT_POW) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_DIFF; FINITE_EC_SSJSET] THEN
        REWRITE_TAC[IN_DIFF; ec_ssjset; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_SUB THEN
        ASM_SMT_TAC[MODULAR_JQ; LAURENT_CONST;
                      ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
      REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
      ASM_SIMP_TAC[] THEN CONV_TAC NUM_REDUCE_CONV) in
  let gcts_ac3 = prove
     (`!(r:A ring) a b c.
         a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
         ==> ring_mul r a (ring_mul r b c) = ring_mul r c (ring_mul r a b)`,
      REPEAT STRIP_TAC THEN RING_TAC) in
  let gcts_sscard = prove
     (`!q (k:A ring).
         prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q
         ==> FINITE (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}) /\
             CARD (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728}) = q DIV
                 12`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `FINITE (ec_ssjset q (k:A ring))` ASSUME_TAC THENL
       [SUBGOAL_THEN `~(q = 2)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_MESON_TAC[EC_SSJSET_EQ_SS_JSET_HASSE; SS_JSET_HASSE_FINITE];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_of_num k 1728 = ring_0 (k:A ring))` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_OF_NUM_1728_NZ THEN EXISTS_TAC `q:num` THEN
        ASM_SMT_TAC[algebraically_closed_field];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FINITE_DIFF] THEN
      REWRITE_TAC[SET_RULE `(s:A->bool) DIFF {a,b} = (s DELETE a) DELETE b`]
          THEN
      ASM_SIMP_TAC[CARD_DELETE; FINITE_DELETE; IN_DELETE; EC_SSJSET_ZERO;
                   EC_SSJSET_1728; EC_SSJSET_CARD] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) in
  let gcts_split = prove
     (`!q (k:A ring) (w:A->num).
         prime q /\ 5 <= q /\ algebraically_closed_field k /\ ring_char k = q /\
         w (ring_0 k) = 3 /\ w (ring_of_num k 1728) = 2 /\
         (!a. ~(a = ring_0 k) /\ ~(a = ring_of_num k 1728) ==> w a = 1)
         ==> ring_product (laurent_field k) (ec_ssjset q k)
              (\a. ring_pow (laurent_field k)
                    (ring_sub (laurent_field k) (modular_jq k) (laurent_const k
                        a))
                    (12 DIV w a)) =
             ring_mul (laurent_field k)
              (ring_pow (laurent_field k)
                (ring_product (laurent_field k)
                  (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
                  (\a. ring_sub (laurent_field k) (modular_jq k)
                        (laurent_const k a))) 12)
              (ring_mul (laurent_field k)
                (ring_pow (laurent_field k) (modular_jq k)
                   (4 * (if q MOD 3 = 2 then 1 else 0)))
                (ring_pow (laurent_field k)
                   (ring_sub (laurent_field k) (modular_jq k)
                      (ring_of_num (laurent_field k) 1728))
                   (6 * (if q MOD 4 = 3 then 1 else 0))))`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
       [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
      MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `modular_jq k IN ring_carrier(laurent_field (k:A ring))`
      ASSUME_TAC THENL [ASM_MESON_TAC[MODULAR_JQ]; ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_of_num k 1728 = ring_0 (k:A ring)) /\
                    ~(ring_0 k = ring_of_num (k:A ring) 1728)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_OF_NUM_1728_NZ]; ALL_TAC] THEN
      SUBGOAL_THEN `FINITE(ec_ssjset q (k:A ring))` ASSUME_TAC THENL
       [ASM_MESON_TAC[FINITE_EC_SSJSET]; ALL_TAC] THEN
      MP_TAC(SPECL [`q:num`; `k:A ring`] EC_SSJSET_ZERO) THEN
      MP_TAC(SPECL [`q:num`; `k:A ring`] EC_SSJSET_1728) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(SPECL [`q:num`; `k:A ring`; `w:A->num`] gcts_s1pow) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ABBREV_TAC `S1 = ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k
          1728}` THEN
      SUBGOAL_THEN `FINITE(S1:A->bool) /\ ~(ring_0 k IN S1) /\
                    ~(ring_of_num (k:A ring) 1728 IN S1)`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "S1" THEN ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF; IN_INSERT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ec_ssjset q (k:A ring) =
        (if q MOD 3 = 2 then ring_0 k INSERT
           (if q MOD 4 = 3 then ring_of_num k 1728 INSERT S1 else S1)
         else if q MOD 4 = 3 then ring_of_num k 1728 INSERT S1 else S1)`
      SUBST1_TAC THENL
       [EXPAND_TAC "S1" THEN
        REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!a:A. a IN ring_carrier k
              ==> ring_sub (laurent_field k) (modular_jq k) (laurent_const k a)
                  IN
                  ring_carrier (laurent_field k)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_INSERT; IN_INSERT; RING_POW;
        RING_0; RING_OF_NUM;
        MATCH_MP RING_HOMOMORPHISM_0
         (ASSUME `ring_homomorphism(k,laurent_field k) (laurent_const (k:A
             ring))`);
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
         (ASSUME `ring_homomorphism(k,laurent_field k) (laurent_const (k:A
             ring))`);
        RING_SUB_RZERO] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID; RING_MUL_RID; RING_POW; RING_SUB;
          RING_1;
                   RING_OF_NUM; RING_PRODUCT] THEN
      TRY(MATCH_MP_TAC gcts_ac3) THEN TRY(MATCH_MP_TAC RING_MUL_SYM) THEN
      ASM_SIMP_TAC[RING_POW; RING_SUB; RING_PRODUCT; RING_OF_NUM]) in
  let gcts_alg =
    let rr = RING_RULE
     `!(r:B ring) a6 b6 w4 w6 dn s12.
        ring_mul r dn (ring_mul r s12 (ring_mul r w4 w6)) = ring_1 r
        ==> ring_mul r (ring_mul r (ring_mul r (ring_mul r (ring_mul r a6 w4)
              (ring_mul r b6 w6)) dn) s12) (ring_mul r w4 w6) =
            ring_mul r (ring_mul r a6 b6) (ring_mul r w4 w6)` in
    prove
     (`!(r:B ring) t j j' d s n a b e4 e6.
         integral_domain r /\ t IN ring_carrier r /\ j IN ring_carrier r /\
         j' IN ring_carrier r /\ d IN ring_carrier r /\ s IN ring_carrier r /\
         ~(j = ring_0 r) /\ ~(j' = ring_0 r) /\
         6 * a + 4 * e4 = 4 * n /\ 6 * b + 6 * e6 = 3 * n /\
         ring_pow r t 6 =
         ring_mul r (ring_mul r (ring_pow r j 4) (ring_pow r j' 3)) d /\
         ring_mul r (ring_pow r d n)
           (ring_mul r (ring_pow r s 12)
             (ring_mul r (ring_pow r j (4 * e4)) (ring_pow r j' (6 * e6)))) =
         ring_1 r
         ==> ring_pow r (ring_mul r (ring_pow r t n) (ring_pow r s 2)) 6 =
             ring_pow r (ring_mul r (ring_pow r j a) (ring_pow r j' b)) 6`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC [`r:B ring`; `ring_mul r (ring_pow r j (4 * e4))
                    (ring_pow r (j':B) (6 * e6))`] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                   INTEGRAL_DOMAIN_POW_EQ_0] THEN
      SUBGOAL_THEN
       `ring_pow r (ring_mul r (ring_pow r t n) (ring_pow r s 2)) 6 =
        ring_mul r (ring_pow r (ring_pow r t 6) n) (ring_pow r (s:B) 12)`
      SUBST1_TAC THENL
       [SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW;
                 ASSUME `(t:B) IN ring_carrier r`; ASSUME `(s:B) IN
                     ring_carrier r`;
                 ARITH_RULE `n * 6 = 6 * n`; ARITH_RULE `2 * 6 = 12`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow r (ring_pow r t 6) n =
        ring_mul r (ring_mul r (ring_pow r j (4 * n)) (ring_pow r j' (3 * n)))
          (ring_pow r (d:B) n)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_MUL; RING_POW_POW];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow r (ring_mul r (ring_pow r j a) (ring_pow r j' b)) 6 =
        ring_mul r (ring_pow r j (6 * a)) (ring_pow r (j':B) (6 * b))`
      SUBST1_TAC THENL
       [SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW;
                 ASSUME `(j:B) IN ring_carrier r`; ASSUME `(j':B) IN
                     ring_carrier r`;
                 ARITH_RULE `a * 6 = 6 * a`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow r j (4 * n) =
        ring_mul r (ring_pow r j (6 * a)) (ring_pow r (j:B) (4 * e4)) /\
        ring_pow r j' (3 * n) =
        ring_mul r (ring_pow r j' (6 * b)) (ring_pow r (j':B) (6 * e6))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD]; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] rr) THEN ASM_SIMP_TAC[RING_POW]) in
  let gcts_xy =
    let rn = RING_RULE
     `!r:B ring. ring_pow r (ring_neg r (ring_1 r)) 2 = ring_1 r` in
    prove
     (`!(k:A ring) t s jj jp m e4 e6.
         field k /\
         t IN ring_carrier(laurent_field k) /\ s IN ring_carrier(laurent_field
             k) /\
         jj IN ring_carrier(laurent_field k) /\ jp IN
             ring_carrier(laurent_field k) /\
         ~(t = ring_0(laurent_field k)) /\ ~(s = ring_0(laurent_field k)) /\
         ~(jj = ring_0(laurent_field k)) /\ ~(jp = ring_0(laurent_field k)) /\
         laurent_ord k t = -- &1 /\ laurent_coeff k (-- &1) t = ring_neg k
             (ring_1 k) /\
         laurent_ord k s = --(&m) /\ laurent_coeff k (--(&m)) s = ring_1 k /\
         laurent_ord k jj = -- &1 /\ laurent_coeff k (-- &1) jj = ring_1 k /\
         laurent_ord k jp = -- &1 /\ laurent_coeff k (-- &1) jp = ring_1 k
         ==> let x = ring_mul (laurent_field k)
                       (ring_pow (laurent_field k) t (12 * m + 4 * e4 + 6 * e6))
                       (ring_pow (laurent_field k) s 2)
             and y = ring_mul (laurent_field k)
                       (ring_pow (laurent_field k) jj (8 * m + 2 * e4 + 4 * e6))
                       (ring_pow (laurent_field k) jp (6 * m + 2 * e4 + 2 *
                           e6)) in
             x IN ring_carrier(laurent_field k) /\ y IN
                 ring_carrier(laurent_field k) /\
             ~(x = ring_0(laurent_field k)) /\ ~(y = ring_0(laurent_field k)) /\
             laurent_ord k x = laurent_ord k y /\
             laurent_coeff k (laurent_ord k x) x = laurent_coeff k (laurent_ord
                 k y) y`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
      MAP_EVERY (fun (nm,v,n) ->
        MP_TAC(ISPECL [`k:A ring`; v; n] gcts_powf) THEN ASM_REWRITE_TAC[] THEN
        ABBREV_TAC(mk_eq(mk_var(nm, `:((1->num)->A)#((1->num)->A)->bool`),
          mk_comb(mk_comb(`ring_pow (laurent_field (k:A ring))`, v), n))) THEN
        STRIP_TAC)
       ["tn", `t:((1->num)->A)#((1->num)->A)->bool`, `12 * m + 4 * e4 + 6 * e6`;
        "s2", `s:((1->num)->A)#((1->num)->A)->bool`, `2`;
        "ja", `jj:((1->num)->A)#((1->num)->A)->bool`, `8 * m + 2 * e4 + 4 * e6`;
        "pb", `jp:((1->num)->A)#((1->num)->A)->bool`, `6 * m + 2 * e4 + 2 *
            e6`] THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; LAURENT_ORD_MUL] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
           INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `tn:((1->num)->A)#((1->num)->A)->bool`;
                     `s2:((1->num)->A)#((1->num)->A)->bool`] gcts_lcm) THEN
      MP_TAC(ISPECL [`k:A ring`; `ja:((1->num)->A)#((1->num)->A)->bool`;
                     `pb:((1->num)->A)#((1->num)->A)->bool`] gcts_lcm) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REWRITE_TAC[ARITH_RULE `12 * m + 4 * e4 + 6 * e6 = 2 * (6 * m + 2 * e4 +
          3 * e6)`] THEN
      ASM_SIMP_TAC[RING_POW_MUL; RING_NEG; RING_1; rn; RING_POW_ONE;
          RING_MUL_LID]) in
  let gcts_gen = prove
   (`!q (k:A ring) m e4 e6.
       algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q /\
       12 * m + 4 * e4 + 6 * e6 = q - 1 /\ e4 <= 2 /\ e6 <= 1 /\
       ring_mul (laurent_field k)
         (ring_pow (laurent_field k)
           (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                              (poly_var integer_ring 0) modular_etaunit))
           (q - 1))
         (ring_product (laurent_field k) (ec_ssjset q k)
           (\a. ring_pow (laurent_field k)
                 (ring_sub (laurent_field k) (modular_jq k) (laurent_const k a))
                 (12 DIV ec_jwidth k a))) =
       ring_1 (laurent_field k)
       ==> ring_mul (laurent_field k)
             (ring_pow (laurent_field k) (laurent_theta k (modular_jq k)) (q -
                 1))
             (ring_pow (laurent_field k)
               (ring_product (laurent_field k)
                 (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
                 (\a. ring_sub (laurent_field k) (modular_jq k)
                        (laurent_const k a)))
               2) =
           ring_mul (laurent_field k)
             (ring_pow (laurent_field k) (modular_jq k) (8 * m + 2 * e4 + 4 *
                 e6))
             (ring_pow (laurent_field k)
               (ring_sub (laurent_field k) (modular_jq k)
                 (ring_of_num (laurent_field k) 1728))
               (6 * m + 2 * e4 + 2 * e6))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `~(q MOD 3 = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_MOD] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`3`; `q:num`] DIVIDES_PRIME_PRIME) THEN
      ASM_REWRITE_TAC[PRIME_3] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num k 6 = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; ARITH_RULE `6 = 2 * 3`] THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`q:num`; `m:num`; `e4:num`; `e6:num`]
      SSJSET_WEIGHT_ARITH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_of_num k 1728 = ring_0 (k:A ring))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_OF_NUM_1728_NZ THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `ec_jwidth (k:A ring)`] gcts_split) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[ec_jwidth] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN `q - 1 = 12 * m + 4 * e4 + 6 * e6` (fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `k:A ring` gcts_theta) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    MP_TAC(SPECL [`q:num`; `k:A ring`] gcts_sscard) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k 1728}`]
      gcts_prodjq) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_DIFF; IN_EC_SSJSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 (k:A ring)`] gcts_jqsub) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_num (k:A ring) 1728`] gcts_jqsub) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; MODULAR_JQ; RING_0; RING_OF_NUM] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_theta k (modular_jq (k:A ring))`;
      `ring_product (laurent_field k)
         (ec_ssjset q (k:A ring) DIFF {ring_0 k, ring_of_num k 1728})
         (\a. ring_sub (laurent_field k) (modular_jq k) (laurent_const k a))`;
      `modular_jq (k:A ring)`;
      `ring_sub (laurent_field k) (modular_jq k)
         (ring_of_num (laurent_field k)
             1728):((1->num)->A)#((1->num)->A)->bool`;
      `m:num`; `e4:num`; `e6:num`] gcts_xy) THEN
    ASM_SIMP_TAC[MODULAR_JQ] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    STRIP_TAC THEN MATCH_MP_TAC gcts_six THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC gcts_alg THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_ofint k (ring_mul (powser_ring integer_ring {0})
         (poly_var integer_ring 0)
             modular_etaunit):((1->num)->A)#((1->num)->A)->bool`;
      `e4:num`; `e6:num`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; gcts_pow6; LAURENT_OFINT_COEFF;
                 MODULAR_EISEN46_DELTA_CARRIER; MODULAR_JQ] THEN
    ARITH_TAC) in
  prove
   (`!q (k:A ring) m e4 e6.
     algebraically_closed_field k /\ prime q /\ 5 <= q /\ ring_char k = q /\
     12 * m + 4 * e4 + 6 * e6 = q - 1 /\ e4 <= 2 /\ e6 <= 1
     ==> ring_mul (laurent_field k)
           (ring_pow (laurent_field k) (laurent_theta k (modular_jq k)) (q - 1))
           (ring_pow (laurent_field k)
             (ring_product (laurent_field k)
               (ec_ssjset q k DIFF {ring_0 k, ring_of_num k 1728})
               (\a. ring_sub (laurent_field k) (modular_jq k)
                      (laurent_const k a)))
             2) =
         ring_mul (laurent_field k)
           (ring_pow (laurent_field k) (modular_jq k) (8 * m + 2 * e4 + 4 * e6))
           (ring_pow (laurent_field k)
             (ring_sub (laurent_field k) (modular_jq k)
               (ring_of_num (laurent_field k) 1728))
             (6 * m + 2 * e4 + 2 * e6))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC gcts_gen THEN
    ASM_SIMP_TAC[MODULAR_DELTA_JQ_PRODUCT]);;
