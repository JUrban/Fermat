(* ========================================================================= *)
(* Supersingular j-invariants in small characteristic: the theorems          *)
(* EC_SSJSET_OF_POW, EC_SSJSET_CHAR2_EQ_0, EC_SSJSET_CHAR3_EQ_0 and          *)
(* EC_SSJSET_ZERO_SMALL_CHAR about ec_ssjset of FLT/ecsupersingj.ml: the j   *)
(* in k such that every curve over k with nonzero discriminant and           *)
(* j-invariant j has no point of order p.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

needs "FLT/ecsupersingj.ml";;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_CHAR2_EQ_0: in characteristic 2, a in ec_ssjset 2 k with a^4 =  *)
(* a is 0. Proof: for a nonzero, a^3 = 1 and the curve y^2 + x y = x^3 + a^2 *)
(* has discriminant a^2 and j-invariant a, and its point (0,a) has order 2.  *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_CHAR2_EQ_0 = prove
 (`!(k:A ring) a.
        field k /\ ring_char k = 2 /\ a IN ec_ssjset 2 k /\
        ring_pow k a (2 EXP 2) = a
        ==> a = ring_0 k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_SSJSET] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  ASM_CASES_TAC `a:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_of_num k 2 = ring_0 (k:A ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (a:A) 3 = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `ring_pow k (a:A) 3`; `ring_1 k:A`]
      INTEGRAL_DOMAIN_MUL_LCANCEL_EQ) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1; RING_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ring_pow k (a:A) 4 = a` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow k (a:A) 2 = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME(ring_0 k,a) IN
    ec_points(k,ring_1 k,ring_0 k,ring_0 k,ring_0 k,ring_pow k (a:A) 2)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[IN] THEN REWRITE_TAC[ec_points; ec_curve] THEN
    ASM_REWRITE_TAC[RING_0] THEN
    CONJ_TAC THENL [RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~q ==> ~(p /\ q)`) THEN
    MATCH_MP_TAC(MESON[]
     `!x y:A. x = a /\ y = ring_0 k /\ ~(a = ring_0 k) ==> ~(x = y)`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k a (ring_add k a (ring_add k (ring_mul k (ring_1 k) (ring_0 k))
      (ring_0 k))) = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_mul k (ring_of_num k 2) (a:A)` THEN
    CONJ_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(k,ring_1 k,ring_0 k,ring_0 k,ring_0 k,ring_pow k a 2) =
    ring_pow k (a:A) 2 /\
    ec_jinv(k,ring_1 k,ring_0 k,ring_0 k,ring_0 k,ring_pow k a 2) = a`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sub k (ring_pow k (a:A) 2)
          (ring_mul k (ring_of_num k 2)
             (ring_add k (ring_pow k a 2)
                (ring_mul k (ring_of_num k 216) (ring_pow k a 4))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO; RING_POW; RING_ADD;
                     RING_MUL; RING_OF_NUM]];
      DISCH_TAC THEN ASM_REWRITE_TAC[ec_jinv; ring_div] THEN
      SUBGOAL_THEN
       `ring_pow k (ec_c4(k,ring_1 k,ring_0 k,ring_0 k,ring_0 k,
                          ring_pow k (a:A) 2)) 3 = ring_1 k`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN POP_ASSUM_LIST(K ALL_TAC) THEN
        RING_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_INV; RING_POW] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
      TRANS_TAC EQ_TRANS `ring_pow k (a:A) 3` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN RING_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_1 k:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`;
    `ring_pow k (a:A) 2`]) THEN
  ASM_SIMP_TAC[RING_1; RING_0; RING_POW; EC_GROUP] THEN
  DISCH_THEN(MP_TAC o SPEC `SOME(ring_0 k:A,a:A)`) THEN
  ASM_SIMP_TAC[GROUP_POW_2; EC_GROUP; RING_1; RING_0; RING_POW;
               distinctness "option"; GSYM(distinctness "option")] THEN
  REWRITE_TAC[ec_add] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_CHAR3_EQ_0: in characteristic 3, a in ec_ssjset 3 k with a^9 =  *)
(* a is 0. Proof: for a nonzero, a^8 = 1 and the curve y^2 = x^3 + x^2 - a^7 *)
(* has discriminant a^7 and j-invariant a, and its point (a^5,a^5) has order *)
(* 3 (the local dbl: on y^2 = x^3 + x^2 + c in characteristic 3, 2 (x,x) =   *)
(* (x,-x)).                                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_CHAR3_EQ_0 =
  let dbl = prove
   (`!(k:A ring) c x. field k /\ ring_of_num k 3 = ring_0 k /\
       x IN ring_carrier k /\ ~(x = ring_0 k)
       ==> ec_add(k,ring_0 k,ring_1 k,ring_0 k,ring_0 k,c) (SOME(x,x))
         (SOME(x,x)) =
           SOME(x,ring_neg k x)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ec_add] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
        (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k (ring_1 k) x))
           (ring_0 k))) (ring_mul k (ring_0 k) x) = ring_neg k (x:A) /\
      ring_add k (ring_mul k (ring_of_num k 2) x)
        (ring_add k (ring_mul k (ring_0 k) x) (ring_0 k)) = ring_neg k x /\
      ring_add k x (ring_add k x (ring_add k (ring_mul k (ring_0 k) x)
        (ring_0 k))) = ring_neg k x`
    (fun th -> REWRITE_TAC[th]) THENL [REPEAT CONJ_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_div k (ring_neg k x) (ring_neg k x) = ring_1 (k:A ring)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC RING_MUL_RINV THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_NEG; RING_NEG_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; injectivity "option"; PAIR_EQ] THEN
    CONJ_TAC THEN RING_TAC) in
  prove
   (`!(k:A ring) a.
          field k /\ ring_char k = 3 /\ a IN ec_ssjset 3 k /\
          ring_pow k a (3 EXP 2) = a
          ==> a = ring_0 k`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_SSJSET] THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    ASM_CASES_TAC `a:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_of_num k 3 = ring_0 (k:A ring)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k (a:A) 8 = ring_1 k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a:A`; `ring_pow k (a:A) 8`; `ring_1 k:A`]
        INTEGRAL_DOMAIN_MUL_LCANCEL_EQ) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
        RING_MUL_RID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `ring_pow k (a:A) 9 = a` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow k (a:A) 5 = ring_0 k) /\
      ~(ring_pow k a 7 = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow k (a:A) 5 IN ring_carrier k /\
      ring_neg k (ring_pow k (a:A) 7) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SOME(ring_pow k a 5,ring_pow k a 5) IN
      ec_points(k,ring_0 k,ring_1 k,ring_0 k,ring_0 k,
                ring_neg k (ring_pow k (a:A) 7))`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[IN] THEN REWRITE_TAC[ec_points; ec_curve] THEN
      ASM_SIMP_TAC[RING_POW] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `ring_pow k (a:A) 8 = ring_1 k` THEN
        UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
      MATCH_MP_TAC(MESON[]
       `!y:A. y = ring_neg k (ring_pow k a 5) /\
              ~(ring_neg k (ring_pow k a 5) = ring_0 k) ==>
                ~(y = ring_0 k)`) THEN
      ASM_SIMP_TAC[RING_NEG_EQ_0; RING_POW] THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ring_pow k a 5)
       (ring_add k (ring_neg k (ring_pow k a 5))
         (ring_add k (ring_mul k (ring_0 k) (ring_pow k a 5)) (ring_0 k))) =
      ring_0 (k:A ring)`
    ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_disc(k,ring_0 k,ring_1 k,ring_0 k,ring_0 k,
              ring_neg k (ring_pow k a 7)) = ring_pow k (a:A) 7`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_jinv(k,ring_0 k,ring_1 k,ring_0 k,ring_0 k,
              ring_neg k (ring_pow k a 7)) = (a:A)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ec_jinv; ring_div] THEN
      SUBGOAL_THEN
       `ring_pow k (ec_c4(k,ring_0 k,ring_1 k,ring_0 k,ring_0 k,
                          ring_neg k (ring_pow k (a:A) 7))) 3 = ring_1 k`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
        UNDISCH_TAC `ring_of_num k 3 = ring_0 (k:A ring)` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_INV; RING_POW] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
      TRANS_TAC EQ_TRANS `ring_pow k (a:A) 8` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      UNDISCH_TAC `(a:A) IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN RING_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`; `ring_0 k:A`;
      `ring_neg k (ring_pow k (a:A) 7)`]) THEN
    ASM_SIMP_TAC[RING_1; RING_0; RING_POW; RING_NEG; EC_GROUP] THEN
    DISCH_THEN(MP_TAC o SPEC `SOME(ring_pow k a 5,ring_pow k (a:A) 5)`) THEN
    ASM_SIMP_TAC[distinctness "option"; GSYM(distinctness "option")] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `3 = SUC 2`] THEN
    REWRITE_TAC[group_pow] THEN
    ASM_SIMP_TAC[GROUP_POW_2; EC_GROUP; RING_1; RING_0; RING_POW; RING_NEG;
                 dbl] THEN
    REWRITE_TAC[ec_add] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_ZERO_SMALL_CHAR: for a prime q < 5, 0 is in ec_ssjset q k over  *)
(* a field of characteristic q. Proof: q = 2 or q = 3.                       *)
(* The local zs2 (q = 2): j = 0 gives a1 = 0, a point of order 2 then gives  *)
(* a3 = 0, so the discriminant is 0. The local zs3 (q = 3): j = 0 gives b2 = *)
(* 0, a point of order 3 gives a4 = a1 a3, so b4 = 0 and the discriminant    *)
(* -27 b6^2 is 0. The local tactic KEEPC_TAC keeps only the carrier and      *)
(* characteristic assumptions before RING_TAC.                               *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_ZERO_SMALL_CHAR =
  let KEEPC_TAC =
    let ok tm = can (term_match [] `(x:A) IN ring_carrier (r:A ring)`) tm ||
                can (term_match [] `ring_of_num (r:A ring) n = ring_0 r`) tm in
    REPEAT(FIRST_X_ASSUM(fun th -> if ok(concl th) then failwith "keep"
                                   else ALL_TAC)) in
  let KEEPC_RING_TAC = KEEPC_TAC THEN RING_TAC in
  let zs3_num = `ring_sub (k:A ring)
    (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
       (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x)) a4))
    (ring_mul k a1 y)` in
  let zs3_den = `ring_add (k:A ring) (ring_mul k (ring_of_num k 2) y)
    (ring_add k (ring_mul k a1 x) a3)` in
  let zs3_s2 = `ring_add (k:A ring) y (ring_add k y (ring_add k (ring_mul k
    a1 x) a3))` in
  let zs3_l = mk_comb(mk_comb(`ring_div (k:A ring)`,zs3_num),zs3_den) in
  let zs3_x3 l = subst [l,`l:A`] `ring_sub (k:A ring)
    (ring_add k (ring_pow k l 2) (ring_mul k a1 l)) (ring_add k a2
      (ring_add k x x))` in
  let zs3_in t = mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,t),`ring_carrier
    (k:A ring)`) in
  let zs3_mul s t = mk_comb(mk_comb(`ring_mul (k:A ring)`,s),t) in
  let zs3_h3 = `ec_add(k:A ring,a1,a2,a3,a4,a6) (SOME(x,y))
       (ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x:A,y:A))) = NONE` in
  let zs3_b2 = `ring_add (k:A ring) (ring_pow k a1 2) (ring_mul k (ring_of_num
    k 4) a2)` in
  let zs2 = prove
   (`!(k:A ring) a1 a2 a3 a4 a6 x y.
          field k /\ ring_char k = 2 /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
            a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
          ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 k /\
          SOME(x,y) IN ec_points(k,a1,a2,a3,a4,a6) /\
          group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 = NONE
          ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num k 2 = ring_0 (k:A ring)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `SOME(x:A,y) IN ec_points(k,a1,a2,a3,a4,a6)` THEN
      REWRITE_TAC[IN; ec_points; ec_curve] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
      ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_c4(k,a1,a2,a3,a4,a6) = ring_0 (k:A ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 (k:A ring)` THEN
      REWRITE_TAC[ec_jinv] THEN
      ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `a1 = ring_0 (k:A ring)` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `4`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       `ring_sub (k:A ring) (ec_c4(k,a1,a2,a3,a4,a6))
          (ring_mul k (ring_of_num k 2)
            (ring_sub k
              (ring_add k
                (ring_mul k (ring_of_num k 4) (ring_mul k (ring_pow k a1 2) a2))
                (ring_mul k (ring_of_num k 8) (ring_pow k a2 2)))
              (ring_add k (ring_mul k (ring_of_num k 24) a4)
                          (ring_mul k (ring_of_num k 12) (ring_mul k a1
                            a3)))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN KEEPC_RING_TAC;
        ASM_REWRITE_TAC[] THEN KEEPC_RING_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k y (ring_add k y (ring_add k (ring_mul k (ring_0 k) x) a3)) =
      ring_0 (k:A ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_group(k:A ring,ring_0 k,a2,a3,a4,a6)`;
                     `SOME(x:A,y:A)`] GROUP_POW_2) THEN
      ASM_SIMP_TAC[EC_GROUP; RING_0] THEN
      REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[distinctness "option"; GSYM(distinctness "option")];
      ALL_TAC] THEN
    SUBGOAL_THEN `a3 = ring_0 (k:A ring)` SUBST_ALL_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sub k
         (ring_add k y (ring_add k y (ring_add k (ring_mul k (ring_0 k) x) a3)))
         (ring_mul k (ring_of_num k 2) (y:A))` THEN
      CONJ_TAC THENL [KEEPC_RING_TAC; ASM_REWRITE_TAC[] THEN KEEPC_RING_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ec_disc(k,ring_0 k,a2,ring_0 k,a4,a6) = ring_0 (k:A
      ring))` THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN KEEPC_RING_TAC) in
  let zs3 = prove
   (`!(k:A ring) a1 a2 a3 a4 a6 x y.
          field k /\ ring_char k = 3 /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
            a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
          ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 k /\
          SOME(x,y) IN ec_points(k,a1,a2,a3,a4,a6) /\
          group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) 3 = NONE
          ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `SOME(x:A,y) IN ec_points(k,a1,a2,a3,a4,a6)` THEN
      REWRITE_TAC[IN; ec_points; ec_curve] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
      ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_c4(k,a1,a2,a3,a4,a6) = ring_0 (k:A ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_jinv(k,a1,a2,a3,a4,a6) = ring_0 (k:A ring)` THEN
      REWRITE_TAC[ec_jinv] THEN
      ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y))
       (ec_add(k,a1,a2,a3,a4,a6) (SOME(x,y)) (SOME(x:A,y:A))) = NONE`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x:A,y)) 3 = NONE` THEN
      REWRITE_TAC[ARITH_RULE `3 = SUC 2`; group_pow] THEN
      MP_TAC(ISPECL [`ec_group(k:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`]
        GROUP_POW_2) THEN
      ASM_SIMP_TAC[EC_GROUP] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_neg(mk_eq(zs3_s2,`ring_0 (k:A ring)`))) ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC zs3_h3 THEN
      REWRITE_TAC[ec_add] THEN
      ASM_REWRITE_TAC[ec_add; distinctness "option";
        GSYM(distinctness "option")];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(`x:A`,zs3_x3 zs3_l)) ASSUME_TAC THENL
     [UNDISCH_TAC zs3_h3 THEN
      REWRITE_TAC[ec_add] THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[ec_add] THEN
      COND_CASES_TAC THENL
       [DISCH_THEN(K ALL_TAC) THEN FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1);
        CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
        REWRITE_TAC[distinctness "option"; GSYM(distinctness "option")]];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_neg(mk_eq(zs3_den,`ring_0 (k:A ring)`))) ASSUME_TAC THENL
     [SUBGOAL_THEN (mk_eq(zs3_den,zs3_s2)) SUBST1_TAC THENL
       [KEEPC_TAC THEN RING_TAC; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN (mk_conj(zs3_in zs3_l,mk_eq(zs3_mul zs3_l zs3_den,zs3_num)))
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN (mk_conj(zs3_in zs3_num,zs3_in zs3_den)) STRIP_ASSUME_TAC
      THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
      SUBGOAL_THEN (mk_conj(zs3_in (mk_comb(`ring_inv (k:A ring)`,zs3_den)),
         mk_eq(zs3_mul (mk_comb(`ring_inv (k:A ring)`,zs3_den)) zs3_den,
               `ring_1 (k:A ring)`))) STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]; ALL_TAC] THEN
      REWRITE_TAC[ring_div] THEN CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      UNDISCH_TAC (mk_eq(zs3_mul (mk_comb(`ring_inv (k:A
        ring)`,zs3_den)) zs3_den,
                         `ring_1 (k:A ring)`)) THEN
      KEEPC_TAC THEN DISCH_TAC THEN RING_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC (mk_eq(`x:A`,zs3_x3 zs3_l)) THEN
    UNDISCH_TAC (mk_eq(zs3_mul zs3_l zs3_den,zs3_num)) THEN
    UNDISCH_TAC (zs3_in zs3_l) THEN
    SPEC_TAC(zs3_l,`l:A`) THEN GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `ring_of_num k 3 = ring_0 (k:A ring)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(zs3_b2,`ring_0 (k:A ring)`)) ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; zs3_b2; `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ; RING_ADD; RING_POW;
                   RING_MUL; RING_OF_NUM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       `ring_add (k:A ring) (ec_c4(k,a1,a2,a3,a4,a6))
          (ring_mul k (ring_of_num k 3) (ring_mul k (ring_of_num k 8)
             (ring_add k (ring_mul k (ring_of_num k 2) a4) (ring_mul k a1
               a3))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN KEEPC_TAC THEN RING_TAC;
        ASM_REWRITE_TAC[] THEN KEEPC_TAC THEN RING_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `l = (a1:A)` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_sub k l (a1:A)`; `2`]
        INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ; RING_SUB;
        RING_SUB_EQ_0] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS
       (subst [zs3_x3 `l:A`,`X:A`; zs3_b2,`B:A`]
        `ring_add (k:A ring) (ring_sub k X x)
           (ring_add k B (ring_mul k (ring_of_num k 3)
              (ring_sub k (ring_sub k x (ring_mul k a1 l)) a2)))`) THEN
      CONJ_TAC THENL
       [KEEPC_TAC THEN RING_TAC; ASM_REWRITE_TAC[] THEN
         KEEPC_TAC THEN RING_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub k a4 (ring_mul k a1 a3) = ring_0 (k:A ring)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       (subst [zs3_num,`N:A`; zs3_den,`D:A`; zs3_b2,`B:A`]
        `ring_sub (k:A ring)
           (ring_add k (ring_sub k N (ring_mul k a1 D)) (ring_mul k x B))
           (ring_mul k (ring_of_num k 3)
              (ring_add k (ring_sub k (ring_pow k x 2) (ring_mul k a1 y))
                          (ring_mul k (ring_of_num k 2) (ring_mul k a2
                            x))))`) THEN
      CONJ_TAC THENL
       [KEEPC_TAC THEN RING_TAC; ASM_REWRITE_TAC[] THEN
         KEEPC_TAC THEN RING_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ring_mul k (ring_of_num k 2) a4) (ring_mul k a1 a3) =
      ring_0 (k:A ring)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_add (k:A ring)
          (ring_mul k (ring_of_num k 2) (ring_sub k a4 (ring_mul k a1 a3)))
          (ring_mul k (ring_of_num k 3) (ring_mul k a1 a3))` THEN
      CONJ_TAC THENL
       [KEEPC_TAC THEN RING_TAC; ASM_REWRITE_TAC[] THEN
         KEEPC_TAC THEN RING_TAC];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 (k:A ring))` THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN ASM_REWRITE_TAC[] THEN
    KEEPC_TAC THEN RING_TAC) in
  prove
   (`!q (k:A ring). prime q /\ q < 5 /\ field k /\ ring_char k = q
                    ==> ring_0 k IN ec_ssjset q k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `q = 2 \/ q = 3` ASSUME_TAC THENL
     [UNDISCH_TAC `prime q` THEN UNDISCH_TAC `q < 5` THEN
      SPEC_TAC(`q:num`,`q:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
      REWRITE_TAC[PRIME_0; PRIME_1; ARITH_RULE `4 = 2 EXP 2`; PRIME_EXP] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[IN_EC_SSJSET; RING_0] THEN
    MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[EC_GROUP] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; distinctness "option";
                GSYM(distinctness "option")] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`] zs2);
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`] zs3)] THEN
    ASM_REWRITE_TAC[]);;
