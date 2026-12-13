(* ========================================================================= *)
(* Over a field                                                              *)
(* k with a primitive p-th root of unity z (p prime), the q-expansion        *)
(* D = q * prod_{n >= 1} (1 - q^n)^24 of the discriminant, as a Laurent      *)
(* series over k, satisfies                                                  *)
(*   prod_{b < p} D(z^b q) * D(q^(p^2)) = (prod_{b < p} z^b) * D(q^p)^(p+1). *)
(* The Laurent field over k is laurent_field k with the                      *)
(* constants laurent_const k; D is laurent_ofint k (X * modular_etaunit),    *)
(* the image of the integral power series X * prod (1 - X^n)^24; the twist   *)
(* q -> u q is laurent_qtwist k u and q -> q^n is laurent_qexpand k n.       *)
(* ========================================================================= *)

needs "FLT/modcurve_eisen4.ml";;
needs "FLT/modcurve_phigen.ml";;

(* ------------------------------------------------------------------------- *)
(* A primitive p-th root of unity z is z IN ring_carrier k /\ ring_order k z *)
(* = p. Proof: D = q H                                                       *)
(* with H the eta product; H agrees with the finite products                 *)
(* prod_{j <= N} (1 - q^j)^24 below q^(N + 1), and for these the             *)
(* identity holds exactly, since the twists by the z^b turn 1 - q^j          *)
(* into (1 - q^j)^p or 1 - q^(p j); compare coefficients.                    *)
(* ------------------------------------------------------------------------- *)

let STARBANK_DELTANORM =
  let sbn_coeff_basics = prove
   (`!(k:A ring) (z:((1->num)->A)#((1->num)->A)->bool) w i.
          field k
          ==> laurent_coeff k i (ring_1 (laurent_field k)) =
                (if i = &0 then ring_1 k else ring_0 k) /\
              laurent_coeff k i (ring_0 (laurent_field k)) = ring_0 k /\
              (z IN ring_carrier(laurent_field k) /\
               w IN ring_carrier(laurent_field k)
               ==> laurent_coeff k i (ring_sub (laurent_field k) z w) =
                   ring_sub k (laurent_coeff k i z) (laurent_coeff k i w))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_1 (laurent_field (k:A ring)) = ring_pow (laurent_field k)
         (laurent_t k) 0`
    SUBST1_TAC THENL [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_T_POW] THEN
    SUBGOAL_THEN
     `!(z:((1->num)->A)#((1->num)->A)->bool) w.
        z IN ring_carrier(laurent_field k) /\ w IN ring_carrier(laurent_field k)
        ==> laurent_coeff k i (ring_sub (laurent_field k) z w) =
            ring_sub k (laurent_coeff k i z) (laurent_coeff k i w)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
      ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ring_0 (laurent_field (k:A ring)) =
      ring_sub (laurent_field k) (ring_1 (laurent_field k))
                                 (ring_1 (laurent_field k))`
    SUBST1_TAC THENL [SIMP_TAC[RING_SUB_REFL; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; RING_SUB_REFL; LAURENT_COEFF_IN_CARRIER]) in
  let sbn_ofint_coeff = prove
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
    ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFF_EMBED; COEFF]) in
  let sbn_ofint_var = prove
   (`!k:A ring.
       field k ==> laurent_ofint k (poly_var integer_ring 0) = laurent_t k`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LRF_BASICS; sbn_ofint_coeff] THEN
    X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`k:A ring`; `1`; `i:int`] LAURENT_COEFF_T_POW) THEN
    ASM_SIMP_TAC[RING_POW_1; LRF_BASICS] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[poly_var; INTEGER_RING; monomial_var] THEN
    ASM_CASES_TAC `&0:int <= i` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(\j. if j = 0 then num_of_int i else 0) =
                    (\j. if j = 0 then 1 else 0) <=> i = &1`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN EQ_TAC THENL
         [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[] THEN
          ASM_MESON_TAC[INT_OF_NUM_OF_INT];
          SIMP_TAC[NUM_OF_INT_OF_NUM]];
        COND_CASES_TAC THEN
        ASM_REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_1; RING_OF_NUM_0]];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[INT_ARITH `&0:int <= &1`]]) in
  let sbn_eta_coeff = prove
   (`!(k:A ring) n.
       field k
       ==> laurent_coeff k (&n) (laurent_ofint k modular_etaunit) =
           laurent_coeff k (&n)
            (ring_pow (laurent_field k)
              (ring_product (laurent_field k) (1..n)
                (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                       (ring_pow (laurent_field k) (laurent_t k) j))) 24)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(powser_ring integer_ring {0},laurent_field
        k)
                    (laurent_ofint (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_OFINT]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_var integer_ring 0 IN
                  ring_carrier(powser_ring integer_ring {0})` ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_VAR; IN_SING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
            (ring_pow (laurent_field k) (laurent_t k) j) =
          laurent_ofint (k:A ring)
           (ring_sub (powser_ring integer_ring {0})
             (ring_1 (powser_ring integer_ring {0}))
             (ring_pow (powser_ring integer_ring {0})
                (poly_var integer_ring 0) j))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN FIRST_ASSUM(fun th -> ASM_SIMP_TAC[
        MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_1 th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_1; sbn_ofint_var]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product (laurent_field k) (1..n)
        (\j. laurent_ofint (k:A ring)
              (ring_sub (powser_ring integer_ring {0})
                (ring_1 (powser_ring integer_ring {0}))
                (ring_pow (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) j))) =
      laurent_ofint k
       (ring_product (powser_ring integer_ring {0}) (1..n)
         (\j. ring_sub (powser_ring integer_ring {0})
                (ring_1 (powser_ring integer_ring {0}))
                (ring_pow (powser_ring integer_ring {0})
                   (poly_var integer_ring 0) j)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[
        MATCH_MP RING_HOMOMORPHISM_PRODUCT th; FINITE_NUMSEG; RING_SUB;
        RING_1; RING_POW]) THEN REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                                   RING_PRODUCT]) THEN
    ASM_SIMP_TAC[sbn_ofint_coeff; INT_POS; NUM_OF_INT_OF_NUM] THEN
    REWRITE_TAC[modular_etaunit]) in
  let sbn_small_mul = prove
   (`!(k:A ring) (a:((1->num)->A)#((1->num)->A)->bool) b (M:num).
          field k /\ a IN ring_carrier(laurent_field k) /\
          b IN ring_carrier(laurent_field k) /\
          (!i. i < &M ==> laurent_coeff k i a = ring_0 k) /\
          (!i. i < &0 ==> laurent_coeff k i b = ring_0 k)
          ==> !i. i < &M
                  ==> laurent_coeff k i (ring_mul (laurent_field k) a b) =
                      ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:((1->num)->A)#((1->num)->A)->bool`;
                   `b:((1->num)->A)#((1->num)->A)->bool`; `0`; `i:int`]
           LAURENT_COEFF_MUL) THEN
    REWRITE_TAC[INT_NEG_0; INT_ADD_RID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN X_GEN_TAC `j:int` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `laurent_coeff k j (a:((1->num)->A)#((1->num)->A)->bool) = ring_0 k`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
        MATCH_MP_TAC RING_MUL_LZERO THEN
        ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER]]]) in
  let sbn_cong_mul =
    let dn_ring_id = prove
     (`!(r:B ring) a a' b b'.
         a IN ring_carrier r /\ a' IN ring_carrier r /\ b IN ring_carrier r /\
         b' IN ring_carrier r
         ==> ring_sub r (ring_mul r a b) (ring_mul r a' b') =
             ring_add r (ring_mul r (ring_sub r a a') b)
                        (ring_mul r (ring_sub r b b') a')`,
      REPEAT STRIP_TAC THEN RING_TAC) in
    prove
   (`!(k:A ring) (a:((1->num)->A)#((1->num)->A)->bool) a' b b' (M:num).
          field k /\ a IN ring_carrier(laurent_field k) /\
          a' IN ring_carrier(laurent_field k) /\
          b IN ring_carrier(laurent_field k) /\
          b' IN ring_carrier(laurent_field k) /\
          (!i. i < &0 ==> laurent_coeff k i a' = ring_0 k) /\
          (!i. i < &0 ==> laurent_coeff k i b = ring_0 k) /\
          (!i. i < &M ==> laurent_coeff k i (ring_sub (laurent_field k) a a') =
                          ring_0 k) /\
          (!i. i < &M ==> laurent_coeff k i (ring_sub (laurent_field k) b b') =
                          ring_0 k)
          ==> !i. i < &M
                  ==> laurent_coeff k i
                       (ring_sub (laurent_field k) (ring_mul
                           (laurent_field k) a b)
                          (ring_mul (laurent_field k) a' b')) = ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub (laurent_field (k:A ring))
        (ring_mul (laurent_field k) (a:((1->num)->A)#((1->num)->A)->bool) b)
        (ring_mul (laurent_field k) a' b') =
      ring_add (laurent_field k)
       (ring_mul (laurent_field k) (ring_sub (laurent_field k) a a') b)
       (ring_mul (laurent_field k) (ring_sub (laurent_field k) b b') a')`
    SUBST1_TAC THENL
     [MATCH_MP_TAC dn_ring_id THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_ADD; RING_MUL; RING_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`;
       `ring_sub (laurent_field k) a (a':((1->num)->A)#((1->num)->A)->bool)`;
       `b:((1->num)->A)#((1->num)->A)->bool`; `M:num`] sbn_small_mul) THEN
    MP_TAC(ISPECL [`k:A ring`;
       `ring_sub (laurent_field k) b (b':((1->num)->A)#((1->num)->A)->bool)`;
       `a':((1->num)->A)#((1->num)->A)->bool`; `M:num`] sbn_small_mul) THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD_LZERO; RING_0]) in
  let sbn_cong_product = prove
   (`!(k:A ring) (f:K->((1->num)->A)#((1->num)->A)->bool) g (M:num).
       field k ==> !s. FINITE s /\
       (!j. j IN s
            ==> f j IN ring_carrier(laurent_field k) /\
                g j IN ring_carrier(laurent_field k) /\
                (!i. i < &0 ==> laurent_coeff k i (f j) = ring_0 k) /\
                (!i. i < &0 ==> laurent_coeff k i (g j) = ring_0 k) /\
                (!i. i < &M
                     ==> laurent_coeff k i
                          (ring_sub (laurent_field k) (f j) (g j)) = ring_0 k))
       ==> (!i. i < &0
                ==> laurent_coeff k i (ring_product (laurent_field k) s f) =
                    ring_0 k) /\
           (!i. i < &0
                ==> laurent_coeff k i (ring_product (laurent_field k) s g) =
                    ring_0 k) /\
           (!i. i < &M
                ==> laurent_coeff k i
                     (ring_sub (laurent_field k)
                       (ring_product (laurent_field k) s f)
                       (ring_product (laurent_field k) s g)) = ring_0 k)`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    DISCH_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ]
        THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[RING_PRODUCT_CLAUSES] THEN
      SIMP_TAC[RING_SUB_REFL; RING_1] THEN ASM_SIMP_TAC[sbn_coeff_basics] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[INT_LT_REFL];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:K` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:K`)
         THEN
      ASM_REWRITE_TAC[IN_INSERT];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K`) THEN REWRITE_TAC[IN_INSERT] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC sbn_small_mul THEN ASM_REWRITE_TAC[RING_PRODUCT];
      MATCH_MP_TAC sbn_small_mul THEN ASM_REWRITE_TAC[RING_PRODUCT];
      MATCH_MP_TAC sbn_cong_mul THEN ASM_REWRITE_TAC[RING_PRODUCT]]) in
  let sbn_cong_pow = prove
   (`!(k:A ring) (a:((1->num)->A)#((1->num)->A)->bool) b (M:num) (m:num).
       field k /\ a IN ring_carrier(laurent_field k) /\
       b IN ring_carrier(laurent_field k) /\
       (!i. i < &0 ==> laurent_coeff k i a = ring_0 k) /\
       (!i. i < &0 ==> laurent_coeff k i b = ring_0 k) /\
       (!i. i < &M ==> laurent_coeff k i (ring_sub (laurent_field k) a b) =
                       ring_0 k)
       ==> (!i. i < &0 ==> laurent_coeff k i (ring_pow (laurent_field k) a m) =
                           ring_0 k) /\
           (!i. i < &0 ==> laurent_coeff k i (ring_pow (laurent_field k) b m) =
                           ring_0 k) /\
           (!i. i < &M
                ==> laurent_coeff k i
                     (ring_sub (laurent_field k) (ring_pow
                         (laurent_field k) a m)
                        (ring_pow (laurent_field k) b m)) = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `(\i. a):num->((1->num)->A)#((1->num)->A)->bool`;
      `(\i. b):num->((1->num)->A)#((1->num)->A)->bool`; `M:num`]
      sbn_cong_product) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1..m`) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; RING_PRODUCT_CONST; CARD_NUMSEG_1]) in
  let sbn_cong_superset = prove
   (`!(k:A ring) (f:K->((1->num)->A)#((1->num)->A)->bool) (M:num) s t.
       field k /\ FINITE t /\ s SUBSET t /\
       (!j. j IN t
            ==> f j IN ring_carrier(laurent_field k) /\
                (!i. i < &0 ==> laurent_coeff k i (f j) = ring_0 k)) /\
       (!j. j IN t DIFF s
            ==> !i. i < &M
                    ==> laurent_coeff k i
                         (ring_sub (laurent_field k) (f j)
                            (ring_1 (laurent_field k))) = ring_0 k)
       ==> !i. i < &M
               ==> laurent_coeff k i
                    (ring_sub (laurent_field k)
                      (ring_product (laurent_field k) t f)
                      (ring_product (laurent_field k) s f)) = ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i < &0 ==> laurent_coeff k i (ring_1 (laurent_field (k:A ring))) =
                     ring_0 k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[sbn_coeff_basics] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[INT_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE (s:K->bool) /\ FINITE (t DIFF s:K->bool)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET; FINITE_DIFF]; ALL_TAC]
        THEN
    MP_TAC(ISPECL [`k:A ring`; `f:K->((1->num)->A)#((1->num)->A)->bool`;
      `(\j. ring_1 (laurent_field k)):K->((1->num)->A)#((1->num)->A)->bool`;
      `M:num`] sbn_cong_product) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t DIFF s:K->bool`) THEN
    ASM_REWRITE_TAC[RING_1] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[IN_DIFF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product (laurent_field k) (t DIFF s)
        ((\j. ring_1 (laurent_field k)):K->((1->num)->A)#((1->num)->A)->bool) =
      ring_1 (laurent_field (k:A ring))`
    SUBST1_TAC THENL [MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN REWRITE_TAC[];
        ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:K->((1->num)->A)#((1->num)->A)->bool`;
      `f:K->((1->num)->A)#((1->num)->A)->bool`; `0`] sbn_cong_product) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:K->bool`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(j:K) IN t` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; sbn_coeff_basics; RING_0];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_product (laurent_field (k:A ring)) t
        (f:K->((1->num)->A)#((1->num)->A)->bool) =
      ring_mul (laurent_field k) (ring_product (laurent_field k) s f)
                                 (ring_product (laurent_field k) (t DIFF s) f)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `f:K->((1->num)->A)#((1->num)->A)->bool`; `s:K->bool`;
        `t DIFF s:K->bool`] RING_PRODUCT_UNION) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[SET_RULE `(s:K->bool) SUBSET t ==> s UNION (t DIFF s) = t`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_product (laurent_field k) s
         (f:K->((1->num)->A)#((1->num)->A)->bool)`;
      `ring_product (laurent_field k) s
         (f:K->((1->num)->A)#((1->num)->A)->bool)`;
      `ring_product (laurent_field k) (t DIFF s)
         (f:K->((1->num)->A)#((1->num)->A)->bool)`;
      `ring_1 (laurent_field (k:A ring))`; `M:num`] sbn_cong_mul) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_PRODUCT; RING_1; RING_SUB_REFL;
                 sbn_coeff_basics; RING_0; LAURENT_COEFF_IN_CARRIER]) in
  let sbn_t_facts = prove
   (`!(k:A ring) (d:num) (M:num).
          field k
          ==> ring_pow (laurent_field k) (laurent_t k) d
                IN ring_carrier(laurent_field k) /\
              (!i. i < &0
                   ==> laurent_coeff k i
                        (ring_pow (laurent_field k) (laurent_t k) d) =
                       ring_0 k) /\
              (!i. i < &0
                   ==> laurent_coeff k i
                        (ring_sub (laurent_field k) (ring_1 (laurent_field k))
                          (ring_pow (laurent_field k) (laurent_t k) d)) =
                       ring_0 k) /\
              (M <= d
               ==> !i. i < &M
                       ==> laurent_coeff k i
                            (ring_sub (laurent_field k)
                              (ring_sub (laurent_field k)
                                (ring_1 (laurent_field k))
                                (ring_pow (laurent_field k) (laurent_t k) d))
                              (ring_1 (laurent_field k))) = ring_0 k)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `laurent_t (k:A ring) IN ring_carrier(laurent_field k)`
    ASSUME_TAC THENL [ASM_MESON_TAC[LRF_BASICS]; ALL_TAC] THEN
    ASM_SIMP_TAC[sbn_coeff_basics; LAURENT_COEFF_T_POW; RING_SUB; RING_1;
                 RING_POW] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `~(i:int = &d)` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_REWRITE_TAC[]]) THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_SUB_RZERO; RING_0; RING_1] THEN
    ASM_MESON_TAC[INT_LT_REFL]) in
  let sbn_pn_cong = prove
   (`!(k:A ring) n N.
       field k /\ n <= N
       ==> ring_product (laurent_field k) (1..N)
            (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                   (ring_pow (laurent_field k) (laurent_t k) j))
             IN ring_carrier(laurent_field k) /\
           (!i. i < &0
                ==> laurent_coeff k i
                     (ring_pow (laurent_field k)
                       (ring_product (laurent_field k) (1..N)
                         (\j. ring_sub (laurent_field k) (ring_1
                             (laurent_field k))
                                (ring_pow (laurent_field k) (laurent_t k) j)))
                       24) = ring_0 k) /\
           (!i. i < &0
                ==> laurent_coeff k i
                     (ring_pow (laurent_field k)
                       (ring_product (laurent_field k) (1..n)
                         (\j. ring_sub (laurent_field k) (ring_1
                             (laurent_field k))
                                (ring_pow (laurent_field k) (laurent_t k) j)))
                       24) = ring_0 k) /\
           (!i. i < &(n + 1)
                ==> laurent_coeff k i
                     (ring_sub (laurent_field k)
                       (ring_pow (laurent_field k)
                         (ring_product (laurent_field k) (1..N)
                           (\j. ring_sub (laurent_field k)
                                  (ring_1 (laurent_field k))
                                  (ring_pow (laurent_field k) (laurent_t k) j)))
                         24)
                       (ring_pow (laurent_field k)
                         (ring_product (laurent_field k) (1..n)
                           (\j. ring_sub (laurent_field k)
                                  (ring_1 (laurent_field k))
                                  (ring_pow (laurent_field k) (laurent_t k) j)))
                         24)) = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `fct = (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                           (ring_pow (laurent_field k) (laurent_t
                               (k:A ring)) j))` THEN
    SUBGOAL_THEN
     `!j. (fct:num->((1->num)->A)#((1->num)->A)->bool) j
            IN ring_carrier(laurent_field k) /\
          (!i. i < &0 ==> laurent_coeff k i (fct j) = ring_0 k) /\
          (n + 1 <= j
           ==> !i. i < &(n + 1)
                   ==> laurent_coeff k i
                        (ring_sub (laurent_field k) (fct j)
                           (ring_1 (laurent_field k))) = ring_0 k)`
    (LABEL_TAC "Ff") THENL
     [EXPAND_TAC "fct" THEN ASM_SIMP_TAC[sbn_t_facts; RING_SUB; RING_1] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `j:num`; `n + 1`] sbn_t_facts) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m i. i < &0
            ==> laurent_coeff k i
                 (ring_product (laurent_field k) (1..m)
                    (fct:num->((1->num)->A)#((1->num)->A)->bool)) = ring_0 k`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `fct:num->((1->num)->A)#((1->num)->A)->bool`;
        `fct:num->((1->num)->A)#((1->num)->A)->bool`; `0`] sbn_cong_product)
            THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1..m`) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; RING_SUB_REFL; sbn_coeff_basics; RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `ring_product (laurent_field k) (1..N)
         (fct:num->((1->num)->A)#((1->num)->A)->bool)`;
      `ring_product (laurent_field k) (1..n)
         (fct:num->((1->num)->A)#((1->num)->A)->bool)`;
      `n + 1`; `24`] sbn_cong_pow) THEN
    ASM_SIMP_TAC[RING_PRODUCT] THEN ANTS_TAC THENL
     [MATCH_MP_TAC sbn_cong_superset THEN
      ASM_SIMP_TAC[FINITE_NUMSEG] THEN
      REWRITE_TAC[SUBSET; IN_NUMSEG; IN_DIFF] THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      USE_THEN "Ff" (MP_TAC o SPEC `j:num`) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN ASM_ARITH_TAC;
      SIMP_TAC[]]) in
  let sbn_eta_cong = prove
   (`!(k:A ring) M N.
       field k /\ M <= N + 1
       ==> laurent_ofint k modular_etaunit IN ring_carrier(laurent_field k) /\
           (!i. i < &0
                ==> laurent_coeff k i (laurent_ofint k modular_etaunit) =
                    ring_0 k) /\
           (!i. i < &M
                ==> laurent_coeff k i
                     (ring_sub (laurent_field k)
                       (laurent_ofint k modular_etaunit)
                       (ring_pow (laurent_field k)
                         (ring_product (laurent_field k) (1..N)
                           (\j. ring_sub (laurent_field k)
                                  (ring_1 (laurent_field k))
                                  (ring_pow (laurent_field k) (laurent_t k) j)))
                         24)) = ring_0 k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i < &0
          ==> laurent_coeff k i (laurent_ofint (k:A ring) modular_etaunit) =
              ring_0 k`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[sbn_ofint_coeff; GSYM INT_NOT_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_ofint (k:A ring) modular_etaunit IN ring_carrier(laurent_field k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[sbn_ofint_coeff]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `N:num`; `N:num`] sbn_pn_cong) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[sbn_coeff_basics; RING_POW] THEN
    ASM_CASES_TAC `&0:int <= i` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
      ASM_SIMP_TAC[sbn_eta_coeff] THEN
      MP_TAC(SPECL [`k:A ring`; `n:num`; `N:num`] sbn_pn_cong) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `&n:int` o last o CONJUNCTS) THEN
      REWRITE_TAC[INT_OF_NUM_LT; ARITH_RULE `n < n + 1`] THEN
      ASM_SIMP_TAC[sbn_coeff_basics; RING_POW; RING_PRODUCT] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; LAURENT_COEFF_IN_CARRIER; RING_POW;
                   RING_PRODUCT] THEN
      MESON_TAC[];
      RULE_ASSUM_TAC(REWRITE_RULE[INT_NOT_LE]) THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_0]]) in
  let sbn_ex_facts = prove
   (`!(k:A ring) n M (h:((1->num)->A)#((1->num)->A)->bool) j.
       field k /\ ~(n = 0)
       ==> (h IN ring_carrier(laurent_field k)
            ==> laurent_qexpand k n h IN ring_carrier(laurent_field k) /\
                ((!i. i < &M ==> laurent_coeff k i h = ring_0 k)
                 ==> (!i. i < &M
                          ==> laurent_coeff k i (laurent_qexpand k n h) =
                              ring_0 k))) /\
           laurent_qexpand k n (ring_pow (laurent_field k) (laurent_t k) j) =
           ring_pow (laurent_field k) (laurent_t k) (n * j)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `laurent_t k IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN `~(&n:int = &0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_EQ]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND] THEN DISCH_TAC THEN
      X_GEN_TAC `i:int` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
        REWRITE_RULE[int_divides]) THEN
      ASM_SIMP_TAC[INT_DIV_MUL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `&1:int <= &n` ASSUME_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `M:num` INT_POS) THEN
      ASM_CASES_TAC `&0:int <= q` THENL
       [MP_TAC(ISPECL [`q:int`; `&1:int`; `&n:int`] INT_LE_LMUL) THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&n * q:int < &M` THEN
        INT_ARITH_TAC;
        UNDISCH_TAC `~(&0:int <= q)` THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND; RING_POW; LAURENT_COEFF_T_POW] THEN
    X_GEN_TAC `i:int` THEN
    ASM_CASES_TAC `i = &(n * j):int` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_DIVIDES_RMUL; INT_DIVIDES_REFL];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o
        REWRITE_RULE[int_divides]) THEN
      ASM_SIMP_TAC[INT_DIV_MUL] THEN
      UNDISCH_TAC `~(&n * q:int = &(n * j))` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]]) in
  let sbn_roots = prove
   (`!(k:A ring) w p (y:((1->num)->A)#((1->num)->A)->bool).
       field k /\ w IN ring_carrier k /\ ring_order k w = p /\ ~(p = 0) /\
       y IN ring_carrier(laurent_field k) /\ ~(y = ring_0 (laurent_field k))
       ==> ring_product (laurent_field k) {b | b < p}
             (\b. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                    (ring_mul (laurent_field k)
                      (laurent_const k (ring_pow k w b)) y)) =
           ring_sub (laurent_field k) (ring_1 (laurent_field k))
             (ring_pow (laurent_field k) y p)`,
    let lem1 = prove
     (`!(r:B ring) y v c.
         y IN ring_carrier r /\ v IN ring_carrier r /\ c IN ring_carrier r /\
         ring_mul r y v = ring_1 r
         ==> ring_sub r (ring_1 r) (ring_mul r c y) =
             ring_mul r y (ring_sub r v c)`,
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC)
    and lem2 = prove
     (`!(r:B ring) a b.
         a IN ring_carrier r /\ b IN ring_carrier r /\ ring_mul r a b = ring_1 r
         ==> ring_mul r a (ring_sub r b (ring_1 r)) = ring_sub r (ring_1 r) a`,
      SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL_RID; RING_1]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    ABBREV_TAC `v = ring_inv (laurent_field (k:A ring)) y` THEN
    SUBGOAL_THEN
     `v IN ring_carrier(laurent_field(k:A ring)) /\
      ring_mul (laurent_field k) y v = ring_1 (laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; FIELD_UNIT; FIELD_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,laurent_field k)
        (laurent_const(k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. poly_sub k (poly_var k one) (poly_const k (ring_pow k w b)) IN
          ring_carrier(poly_ring (k:A ring) (:1))`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[POLY_CLAUSES] THEN
      ASM_SIMP_TAC[RING_SUB; POLY_VAR_UNIV; POLY_CONST; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product (laurent_field k) {b | b < p}
        (\b. ring_sub (laurent_field k) v (laurent_const k (ring_pow k w b))) =
      ring_sub (laurent_field k) (ring_pow (laurent_field k) v p)
        (ring_1 (laurent_field (k:A ring)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:A`; `p:num`] POLY_VAR_POW_SUB_1_PRODUCT)
         THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      DISCH_THEN(MP_TAC o AP_TERM
       `poly_extend (k,laurent_field k) (laurent_const (k:A ring)) (\i:1. v)`)
           THEN
      ASM_SIMP_TAC[POLY_EXTEND_SUB; POLY_EXTEND_POW; POLY_EXTEND_1;
        POLY_EXTEND_VAR; POLY_EXTEND_CONST; POLY_EXTEND_RING_PRODUCT;
        RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
        RING_POLYNOMIAL_1; RING_POLYNOMIAL_CONST; RING_POW; FINITE_NUMSEG_LT]
            THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_product (laurent_field k) {b | b < p}
        (\b. ring_mul (laurent_field k) y
              (ring_sub (laurent_field k) v
                (laurent_const (k:A ring) (ring_pow k w b))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC lem1 THEN ASM_SIMP_TAC[LAURENT_CONST;
          RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `(\b:num. (y:((1->num)->A)#((1->num)->A)->bool))`;
      `(\b. ring_sub (laurent_field k) v
              (laurent_const (k:A ring) (ring_pow k w b)))`;
      `{b:num | b < p}`] RING_PRODUCT_MUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUB; LAURENT_CONST; RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    MATCH_MP_TAC lem2 THEN
    ASM_SIMP_TAC[RING_POW; RING_1; RING_SUB; GSYM RING_MUL_POW;
        RING_POW_ONE]) in
  let sbn_tw_facts = prove
   (`!(k:A ring) u M (h:((1->num)->A)#((1->num)->A)->bool) j.
       field k /\ u IN ring_carrier k /\ ~(u = ring_0 k)
       ==> (h IN ring_carrier(laurent_field k)
            ==> laurent_qtwist k u h IN ring_carrier(laurent_field k) /\
                ((!i. i < &M ==> laurent_coeff k i h = ring_0 k)
                 ==> (!i. i < &M
                          ==> laurent_coeff k i (laurent_qtwist k u h) =
                              ring_0 k))) /\
           laurent_qtwist k u (ring_pow (laurent_field k) (laurent_t k) j) =
           ring_mul (laurent_field k) (laurent_const k (ring_pow k u j))
             (ring_pow (laurent_field k) (laurent_t k) j)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i. group_zpow (unit_group k) u i IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_t k IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_MUL_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (laurent_const k (ring_pow k u j))
        (ring_pow (laurent_field k) (laurent_t k) j) =
      ring_mul (laurent_field k) (ring_pow (laurent_field k) (laurent_t k) j)
        (laurent_const (k:A ring) (ring_pow k u j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[LAURENT_CONST; RING_POW];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_QTWIST; RING_POW; RING_MUL; LAURENT_CONST;
                 LAURENT_COEFF_T_POW; LAURENT_COEFF_MUL_T_POW] THEN
    X_GEN_TAC `i:int` THEN REWRITE_TAC[INT_SUB_0] THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; GROUP_ZPOW_POW;
        UNIT_GROUP_POW]) in
  let sbn_tw_factor = prove
   (`!(k:A ring) p z j.
       field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p
       ==> ring_product (laurent_field k) {b | b < p}
            (\b. laurent_qtwist k (ring_pow k z b)
                  (ring_sub (laurent_field k) (ring_1 (laurent_field k))
                    (ring_pow (laurent_field k) (laurent_t k) j))) =
           (if p divides j
            then ring_pow (laurent_field k)
                   (ring_sub (laurent_field k) (ring_1 (laurent_field k))
                     (ring_pow (laurent_field k) (laurent_t k) j)) p
            else ring_sub (laurent_field k) (ring_1 (laurent_field k))
                   (ring_pow (laurent_field k) (laurent_t k) (p * j)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC]
        THEN
    SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_pow k z p = ring_1 (k:A ring)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `field(laurent_field(k:A ring)) /\
      laurent_t k IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. laurent_qtwist k (ring_pow k z b)
           (ring_sub (laurent_field k) (ring_1 (laurent_field k))
             (ring_pow (laurent_field k) (laurent_t k) j)) =
          ring_sub (laurent_field k) (ring_1 (laurent_field k))
           (ring_mul (laurent_field k)
             (laurent_const k (ring_pow k (ring_pow k z j) b))
             (ring_pow (laurent_field k) (laurent_t (k:A ring)) j))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `ring_pow k z b IN ring_carrier k /\
        ~(ring_pow k z b = ring_0 (k:A ring))`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k z b:A`]
        RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
        MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_POW]) THEN
      ASM_SIMP_TAC[sbn_tw_facts] THEN ASM_SIMP_TAC[RING_POW_POW] THEN
      REWRITE_TAC[ARITH_RULE `b * (j:num) = j * b`];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `ring_pow k z j = ring_1 (k:A ring)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_EQ_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ONE; LAURENT_CONST_1; RING_MUL_LID; RING_POW;
        RING_PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RING_SUB;
        RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k z j:A`; `p:num`;
      `ring_pow (laurent_field k) (laurent_t (k:A ring)) j`] sbn_roots) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `ring_order (k:A ring) (ring_pow k z j) divides p` MP_TAC
           THENL
         [ASM_SIMP_TAC[GSYM RING_POW_EQ_1; RING_POW; RING_POW_POW] THEN
          ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[RING_POW_MUL;
              RING_POW_ONE];
          ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
        DISCH_THEN(fun th -> DISCH_THEN(DISJ_CASES_TAC o MATCH_MP th)) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `ring_order k (ring_pow k z j:A) = 1` THEN
        ASM_SIMP_TAC[RING_ORDER_EQ_1; RING_POW; RING_POW_EQ_1];
        DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (&j)`) THEN
        ASM_SIMP_TAC[LAURENT_COEFF_T_POW; sbn_coeff_basics] THEN
        ASM_MESON_TAC[FIELD_NONTRIVIAL]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    REWRITE_TAC[ARITH_RULE `j * (p:num) = p * j`]) in
  let sbn_pn_images = prove
   (`!(k:A ring) p z N n.
       field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p
       ==> (~(n = 0)
            ==> laurent_qexpand k n
                 (ring_product (laurent_field k) (1..N)
                   (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                          (ring_pow (laurent_field k) (laurent_t k) j))) =
                ring_product (laurent_field k) (1..N)
                   (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                          (ring_pow (laurent_field k) (laurent_t k) (n * j))))
                              /\
           ring_product (laurent_field k) {b | b < p}
            (\b. laurent_qtwist k (ring_pow k z b)
                  (ring_product (laurent_field k) (1..N)
                    (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                           (ring_pow (laurent_field k) (laurent_t k) j)))) =
           ring_product (laurent_field k) (1..N)
            (\j. if p divides j
                 then ring_pow (laurent_field k)
                        (ring_sub (laurent_field k) (ring_1 (laurent_field k))
                          (ring_pow (laurent_field k) (laurent_t k) j)) p
                 else ring_sub (laurent_field k) (ring_1 (laurent_field k))
                        (ring_pow (laurent_field k) (laurent_t k) (p * j)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC]
        THEN
    SUBGOAL_THEN
     `field(laurent_field(k:A ring)) /\
      laurent_t k IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND)
          THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_PRODUCT th;
        FINITE_NUMSEG; RING_SUB; RING_1; RING_POW]) THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
        MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_POW]) THEN
      ASM_SIMP_TAC[sbn_ex_facts];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_pow k z p = ring_1 (k:A ring)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. ring_pow k z b IN ring_carrier k /\
          ~(ring_pow k z b = ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. laurent_qtwist k (ring_pow k z b)
           (ring_product (laurent_field k) (1..N)
             (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                    (ring_pow (laurent_field k) (laurent_t k) j))) =
          ring_product (laurent_field k) (1..N)
           (\j. laurent_qtwist k (ring_pow k z b)
                 (ring_sub (laurent_field k) (ring_1 (laurent_field k))
                   (ring_pow (laurent_field k) (laurent_t (k:A ring)) j)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k z b:A`]
        RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_PRODUCT th;
        FINITE_NUMSEG; RING_SUB; RING_1; RING_POW]) THEN
      REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; FINITE_NUMSEG_LT; sbn_tw_facts; RING_SUB;
                   RING_1; RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[sbn_tw_factor]) in
  let sbn_split = prove
   (`!(r:B ring) (f:num->B) p K.
       ~(p = 0)
       ==> ring_product r (1..p * K) f =
           ring_mul r (ring_product r {j | j IN 1..p * K /\ ~(p divides j)} f)
                      (ring_product r (1..K) (\m. f (p * m)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_product r ({j | j IN 1..p * K /\ ~(p divides j)} UNION
                      IMAGE (\m. p * m) (1..K)) (f:num->B)` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN ASM_CASES_TAC `(p:num) divides j` THEN
      ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
          REWRITE_RULE[divides]) THEN
        ASM_REWRITE_TAC[EQ_MULT_LCANCEL; UNWIND_THM1] THEN
        ASM_SIMP_TAC[LE_MULT_LCANCEL; ARITH_RULE `1 <= x <=> ~(x = 0)`;
                     MULT_EQ_0];
        ASM_MESON_TAC[divides]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; FINITE_IMAGE] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; IN_IMAGE;
                  NOT_IN_EMPTY] THEN
      MESON_TAC[divides];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[EQ_MULT_LCANCEL];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]) in
  let sbn_finite = prove
   (`!(k:A ring) p z K.
       field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p
       ==> ring_mul (laurent_field k)
            (ring_product (laurent_field k) {b | b < p}
              (\b. laurent_qtwist k (ring_pow k z b)
                    (ring_product (laurent_field k) (1..p * K)
                      (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                             (ring_pow (laurent_field k) (laurent_t k) j)))))
            (laurent_qexpand k (p * p)
              (ring_product (laurent_field k) (1..K)
                (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                       (ring_pow (laurent_field k) (laurent_t k) j)))) =
           ring_mul (laurent_field k)
            (laurent_qexpand k p
              (ring_product (laurent_field k) (1..p * K)
                (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                       (ring_pow (laurent_field k) (laurent_t k) j))))
            (ring_pow (laurent_field k)
              (laurent_qexpand k p
                (ring_product (laurent_field k) (1..K)
                  (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                         (ring_pow (laurent_field k) (laurent_t k) j)))) p)`,
    let lem = prove
     (`!(r:B ring) a b c.
         a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
         ==> ring_mul r (ring_mul r a b) c = ring_mul r (ring_mul r a c) b`,
      REPEAT STRIP_TAC THEN RING_TAC) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field(laurent_field(k:A ring)) /\
      laurent_t k IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`] sbn_pn_images) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[sbn_split] THEN
    SUBGOAL_THEN
     `ring_product (laurent_field k) {j | j IN 1..p * K /\ ~(p divides j)}
       (\j. if p divides j
            then ring_pow (laurent_field k)
                   (ring_sub (laurent_field k) (ring_1 (laurent_field k))
                     (ring_pow (laurent_field k) (laurent_t k) j)) p
            else ring_sub (laurent_field k) (ring_1 (laurent_field k))
                   (ring_pow (laurent_field k) (laurent_t k) (p * j))) =
      ring_product (laurent_field k) {j | j IN 1..p * K /\ ~(p divides j)}
       (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
              (ring_pow (laurent_field k) (laurent_t (k:A ring)) (p * j)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[NUMBER_RULE `!p m:num. p divides p * m`; MULT_ASSOC] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `\m. ring_sub (laurent_field k) (ring_1 (laurent_field k))
             (ring_pow (laurent_field k) (laurent_t (k:A ring)) (p * m))`;
      `1..K`; `p:num`] RING_PRODUCT_POW) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; RING_SUB; RING_1; RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC lem THEN
    ASM_SIMP_TAC[RING_PRODUCT; RING_POW]) in
  let sbn_finite24 = prove
   (`!(k:A ring) p z K.
       field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p
       ==> ring_mul (laurent_field k)
            (ring_product (laurent_field k) {b | b < p}
              (\b. laurent_qtwist k (ring_pow k z b)
                    (ring_pow (laurent_field k)
                     (ring_product (laurent_field k) (1..p * K)
                      (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                             (ring_pow (laurent_field k)
                                 (laurent_t k) j))) 24)))
            (laurent_qexpand k (p * p)
              (ring_pow (laurent_field k)
                     (ring_product (laurent_field k) (1..K)
                      (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                             (ring_pow (laurent_field k)
                                 (laurent_t k) j))) 24)) =
           ring_mul (laurent_field k)
            (laurent_qexpand k p
              (ring_pow (laurent_field k)
                     (ring_product (laurent_field k) (1..p * K)
                      (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                             (ring_pow (laurent_field k) (laurent_t k) j))) 24))
            (ring_pow (laurent_field k)
              (laurent_qexpand k p
                (ring_pow (laurent_field k)
                     (ring_product (laurent_field k) (1..K)
                      (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
                             (ring_pow (laurent_field k)
                                 (laurent_t k) j))) 24)) p)`,
    let lem = prove
     (`!(r:B ring) x y u v p.
         x IN ring_carrier r /\ y IN ring_carrier r /\ u IN ring_carrier r /\
         v IN ring_carrier r /\ ring_mul r x y = ring_mul r u (ring_pow r v p)
         ==> ring_mul r (ring_pow r x 24) (ring_pow r y 24) =
             ring_mul r (ring_pow r u 24) (ring_pow r (ring_pow r v 24) p)`,
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_POW] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
      REWRITE_TAC[MULT_SYM]) in
    let lem2 = prove
     (`!(r:B ring) (f:num->B) s y u v p.
         FINITE s /\ (!b. b IN s ==> f b IN ring_carrier r) /\
         y IN ring_carrier r /\ u IN ring_carrier r /\ v IN ring_carrier r /\
         ring_mul r (ring_product r s f) y = ring_mul r u (ring_pow r v p)
         ==> ring_mul r (ring_product r s (\b. ring_pow r (f b) 24))
                        (ring_pow r y 24) =
             ring_mul r (ring_pow r u 24) (ring_pow r (ring_pow r v 24) p)`,
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_POW] THEN
      MATCH_MP_TAC lem THEN ASM_SIMP_TAC[RING_PRODUCT]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field(laurent_field(k:A ring)) /\
      laurent_t k IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_pow k z p = ring_1 (k:A ring)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. ring_pow k z b IN ring_carrier k /\
          ~(ring_pow k z b = ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b x. x IN ring_carrier (laurent_field k)
            ==> laurent_qtwist k (ring_pow k z b)
                  (ring_pow (laurent_field k) x 24) =
                ring_pow (laurent_field k)
                  (laurent_qtwist k (ring_pow k (z:A) b) x) 24`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k z b:A`]
        RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. ~(n = 0) /\ x IN ring_carrier (laurent_field k)
            ==> laurent_qexpand k n (ring_pow (laurent_field k) x 24) =
                ring_pow (laurent_field k) (laurent_qexpand (k:A ring) n x) 24`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`]
        RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT] THEN MATCH_MP_TAC lem2 THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; sbn_tw_facts; sbn_ex_facts;
                 RING_PRODUCT; RING_POW; sbn_finite]) in
  let sbn_star = prove
   (`!(k:A ring) p z.
       field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p
       ==> ring_mul (laurent_field k) (ring_product
           (laurent_field k) {b | b < p} (\b. laurent_qtwist k (ring_pow k z b)
           (laurent_ofint k modular_etaunit))) (laurent_qexpand k (p * p)
           (laurent_ofint k modular_etaunit)) = ring_mul (laurent_field k)
           (laurent_qexpand k (p) (laurent_ofint k modular_etaunit)) (ring_pow
           (laurent_field k) (laurent_qexpand k (p)
           (laurent_ofint k modular_etaunit)) p)`,
    let lemA = prove
     (`!(k:A ring) a b (M:num) i.
         field k /\ a IN ring_carrier(laurent_field k) /\
         b IN ring_carrier(laurent_field k) /\
         (!i. i < &M ==> laurent_coeff k i (ring_sub (laurent_field k) a b) =
                         ring_0 k) /\ i < &M
         ==> laurent_coeff k i a = laurent_coeff k i b`,
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:int`) THEN
      ASM_SIMP_TAC[sbn_coeff_basics; RING_SUB_EQ_0;
          LAURENT_COEFF_IN_CARRIER]) in
    let lemF = prove
     (`!(k:A ring) f.
         field k /\ ring_homomorphism(laurent_field k,laurent_field k) f /\
         (!h (M:num). h IN ring_carrier(laurent_field k)
                ==> f h IN ring_carrier(laurent_field k) /\
                    ((!i. i < &M ==> laurent_coeff k i h = ring_0 k)
                     ==> (!i. i < &M ==> laurent_coeff k i (f h) = ring_0 k)))
         ==> !a b (M:num).
               a IN ring_carrier(laurent_field k) /\
               b IN ring_carrier(laurent_field k) /\
               (!i. i < &0 ==> laurent_coeff k i a = ring_0 k) /\
               (!i. i < &0 ==> laurent_coeff k i b = ring_0 k) /\
               (!i. i < &M ==> laurent_coeff k i (ring_sub
                   (laurent_field k) a b) =
                               ring_0 k)
               ==> f a IN ring_carrier(laurent_field k) /\
                   f b IN ring_carrier(laurent_field k) /\
                   (!i. i < &0 ==> laurent_coeff k i (f a) = ring_0 k) /\
                   (!i. i < &0 ==> laurent_coeff k i (f b) = ring_0 k) /\
                   (!i. i < &M ==> laurent_coeff k i
                          (ring_sub (laurent_field k) (f a) (f b)) = ring_0 k)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`a:((1->num)->A)#((1->num)->A)->bool`; `0`])
          THEN
      FIRST_ASSUM(MP_TAC o SPECL [`b:((1->num)->A)#((1->num)->A)->bool`; `0`])
          THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_sub
          (laurent_field k) a b:((1->num)->A)#((1->num)->A)->bool`; `M:num`])
          THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUB;
        GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)])) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((p:num) = 0) /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_pow k z p = ring_1 (k:A ring)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. ring_pow k z b IN ring_carrier k /\
          ~(ring_pow k z b = ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. ring_homomorphism(laurent_field k,laurent_field k)
            (laurent_qtwist k (ring_pow k z b)) /\
          (!h (M:num). h IN ring_carrier(laurent_field k)
                ==> laurent_qtwist (k:A ring) (ring_pow k z b)
                    (h) IN ring_carrier(laurent_field k) /\ ((!i. i < &M
                    ==> laurent_coeff k i (h) = ring_0 k) ==> (!i. i < &M
                    ==> laurent_coeff k i (laurent_qtwist k (ring_pow k z b)
                    (h)) = ring_0 k)))`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
        REPEAT GEN_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `ring_pow k z b:A`; `M:num`;
            `h:((1->num)->A)#((1->num)->A)->bool`; `0`]
          sbn_tw_facts) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ~(n = 0)
          ==> ring_homomorphism(laurent_field k,laurent_field k)
                (laurent_qexpand k n) /\
              (!h (M:num). h IN ring_carrier(laurent_field k)
                ==> laurent_qexpand (k:A ring) (n)
                    (h) IN ring_carrier(laurent_field k) /\ ((!i. i < &M
                    ==> laurent_coeff k i (h) = ring_0 k) ==> (!i. i < &M
                    ==> laurent_coeff k i (laurent_qexpand k (n)
                    (h)) = ring_0 k)))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
        REPEAT GEN_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `n:num`; `M:num`;
            `h:((1->num)->A)#((1->num)->A)->bool`; `0`]
          sbn_ex_facts) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ofint k modular_etaunit IN ring_carrier(laurent_field
        (k:A ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `0`; `0`] sbn_eta_cong)
         THEN ASM_SIMP_TAC[LE_0];
      ALL_TAC] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; RING_POW];
      ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; RING_POW];
      ALL_TAC] THEN
    X_GEN_TAC `i:int` THEN
    SUBGOAL_THEN `?M. (i:int) < &M` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `num_of_int(abs i) + 1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(M:num) <= p * M /\ M <= p * M + 1
        /\ M <= M + 1` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`1`; `p:num`; `M:num`] LE_MULT_RCANCEL) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `(p:num) * M`] sbn_eta_cong) THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `M:num`] sbn_eta_cong) THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `(p:num) * M`] sbn_pn_cong) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!b. laurent_qtwist (k:A ring) (ring_pow k z b)
        (laurent_ofint k modular_etaunit) IN ring_carrier(laurent_field k)
        /\ laurent_qtwist k (ring_pow k z b) (ring_pow (laurent_field k)
        (ring_product (laurent_field k) (1..p * M) (\j. ring_sub
        (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k)
        (laurent_t k) j))) 24) IN ring_carrier(laurent_field k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qtwist k (ring_pow k z b)
        (laurent_ofint k modular_etaunit)) = ring_0 k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qtwist k (ring_pow k z b) (ring_pow
        (laurent_field k) (ring_product (laurent_field k) (1..p * M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24)) = ring_0 k) /\ (!i. i < &M
        ==> laurent_coeff k i (ring_sub (laurent_field k) (laurent_qtwist k
        (ring_pow k z b) (laurent_ofint k modular_etaunit)) (laurent_qtwist k
        (ring_pow k z b) (ring_pow (laurent_field k) (ring_product
        (laurent_field k) (1..p * M) (\j. ring_sub (laurent_field k) (ring_1
        (laurent_field k)) (ring_pow (laurent_field k)
        (laurent_t k) j))) 24))) = ring_0 k)` ASSUME_TAC THENL
     [X_GEN_TAC `b:num` THEN
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP lemF (CONJ (ASSUME `field
          (k:A ring)`) (SPEC `b:num` th)))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW; RING_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_qexpand (k:A ring) (p * p)
        (laurent_ofint k modular_etaunit) IN ring_carrier(laurent_field k)
        /\ laurent_qexpand k (p * p) (ring_pow (laurent_field k) (ring_product
        (laurent_field k) (1..M) (\j. ring_sub (laurent_field k) (ring_1
        (laurent_field k)) (ring_pow (laurent_field k)
        (laurent_t k) j))) 24) IN ring_carrier(laurent_field k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qexpand k (p * p)
        (laurent_ofint k modular_etaunit)) = ring_0 k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qexpand k (p * p) (ring_pow
        (laurent_field k) (ring_product (laurent_field k) (1..M) (\j. ring_sub
        (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24)) = ring_0 k) /\ (!i. i < &M
        ==> laurent_coeff k i (ring_sub (laurent_field k) (laurent_qexpand k
        (p * p) (laurent_ofint k modular_etaunit)) (laurent_qexpand k (p * p)
        (ring_pow (laurent_field k) (ring_product (laurent_field k) (1..M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k)
        (laurent_t k) j))) 24))) = ring_0 k)` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP lemF (CONJ (ASSUME `field
         (k:A ring)`) (MP (SPEC `(p:num) * p` th)
         (ASSUME `~((p:num) * p = 0)`))))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW; RING_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_qexpand (k:A ring) (p)
        (laurent_ofint k modular_etaunit) IN ring_carrier(laurent_field k)
        /\ laurent_qexpand k (p) (ring_pow (laurent_field k) (ring_product
        (laurent_field k) (1..p * M) (\j. ring_sub (laurent_field k) (ring_1
        (laurent_field k)) (ring_pow (laurent_field k)
        (laurent_t k) j))) 24) IN ring_carrier(laurent_field k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qexpand k (p)
        (laurent_ofint k modular_etaunit)) = ring_0 k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qexpand k (p) (ring_pow
        (laurent_field k) (ring_product (laurent_field k) (1..p * M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24)) = ring_0 k) /\ (!i. i < &M
        ==> laurent_coeff k i (ring_sub (laurent_field k) (laurent_qexpand k
        (p) (laurent_ofint k modular_etaunit)) (laurent_qexpand k (p) (ring_pow
        (laurent_field k) (ring_product (laurent_field k) (1..p * M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k)
        (laurent_t k) j))) 24))) = ring_0 k)` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP lemF (CONJ (ASSUME `field
         (k:A ring)`) (MP (SPEC `p:num` th) (ASSUME `~((p:num) = 0)`))))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW; RING_PRODUCT];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_qexpand (k:A ring) (p)
        (laurent_ofint k modular_etaunit) IN ring_carrier(laurent_field k)
        /\ laurent_qexpand k (p) (ring_pow (laurent_field k) (ring_product
        (laurent_field k) (1..M) (\j. ring_sub (laurent_field k) (ring_1
        (laurent_field k)) (ring_pow (laurent_field k)
        (laurent_t k) j))) 24) IN ring_carrier(laurent_field k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qexpand k (p)
        (laurent_ofint k modular_etaunit)) = ring_0 k) /\ (!i. i < &0
        ==> laurent_coeff k i (laurent_qexpand k (p) (ring_pow
        (laurent_field k) (ring_product (laurent_field k) (1..M) (\j. ring_sub
        (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24)) = ring_0 k) /\ (!i. i < &M
        ==> laurent_coeff k i (ring_sub (laurent_field k) (laurent_qexpand k
        (p) (laurent_ofint k modular_etaunit)) (laurent_qexpand k (p) (ring_pow
        (laurent_field k) (ring_product (laurent_field k) (1..M) (\j. ring_sub
        (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k)
        (laurent_t k) j))) 24))) = ring_0 k)` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP lemF (CONJ (ASSUME `field
         (k:A ring)`) (MP (SPEC `p:num` th) (ASSUME `~((p:num) = 0)`))))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW; RING_PRODUCT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `\b:num. laurent_qtwist (k:A ring)
        (ring_pow k z b) (laurent_ofint k modular_etaunit)`;
        `\b:num. laurent_qtwist (k:A ring) (ring_pow k z b) (ring_pow
        (laurent_field k) (ring_product (laurent_field k) (1..p * M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24)`; `M:num`]
      sbn_cong_product) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `{b:num | b < p}`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_product (laurent_field
        (k:A ring)) {b | b < p} (\b. laurent_qtwist k (ring_pow k z b)
        (laurent_ofint k modular_etaunit))`; `ring_product (laurent_field
        (k:A ring)) {b | b < p} (\b. laurent_qtwist k (ring_pow k z b)
        (ring_pow (laurent_field k) (ring_product (laurent_field k) (1..p * M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24))`; `laurent_qexpand (k:A ring)
        (p * p) (laurent_ofint k modular_etaunit)`; `laurent_qexpand (k:A ring)
        (p * p) (ring_pow (laurent_field k) (ring_product (laurent_field k)
        (1..M) (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k))
        (ring_pow (laurent_field k) (laurent_t k) j))) 24)`; `M:num`]
      sbn_cong_mul) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_PRODUCT]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_qexpand (k:A ring) (p)
        (laurent_ofint k modular_etaunit)`; `laurent_qexpand (k:A ring) (p)
        (ring_pow (laurent_field k) (ring_product (laurent_field k) (1..M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24)`; `M:num`;
        `p:num`] sbn_cong_pow) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `laurent_qexpand (k:A ring) (p)
        (laurent_ofint k modular_etaunit)`; `laurent_qexpand (k:A ring) (p)
        (ring_pow (laurent_field k) (ring_product (laurent_field k) (1..p * M)
        (\j. ring_sub (laurent_field k) (ring_1 (laurent_field k)) (ring_pow
        (laurent_field k) (laurent_t k) j))) 24)`; `ring_pow (laurent_field
        (k:A ring)) (laurent_qexpand k (p)
        (laurent_ofint k modular_etaunit)) p`; `ring_pow (laurent_field
        (k:A ring)) (laurent_qexpand k (p) (ring_pow (laurent_field k)
        (ring_product (laurent_field k) (1..M) (\j. ring_sub (laurent_field k)
        (ring_1 (laurent_field k)) (ring_pow (laurent_field k)
        (laurent_t k) j))) 24)) p`; `M:num`]
      sbn_cong_mul) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `laurent_coeff (k:A ring) i (ring_mul (laurent_field k)
        (ring_product (laurent_field k) {b | b < p} (\b. laurent_qtwist k
        (ring_pow k z b) (ring_pow (laurent_field k) (ring_product
        (laurent_field k) (1..p * M) (\j. ring_sub (laurent_field k) (ring_1
        (laurent_field k)) (ring_pow (laurent_field k) (laurent_t k) j))) 24)))
        (laurent_qexpand k (p * p) (ring_pow (laurent_field k) (ring_product
        (laurent_field k) (1..M) (\j. ring_sub (laurent_field k) (ring_1
        (laurent_field k)) (ring_pow (laurent_field k)
        (laurent_t k) j))) 24)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC lemA THEN EXISTS_TAC `M:num` THEN
      ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; RING_POW];
      MP_TAC(ISPECL [`k:A ring`; `p:num`; `z:A`; `M:num`] sbn_finite24) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC lemA THEN EXISTS_TAC `M:num` THEN
      ASM_SIMP_TAC[RING_MUL; RING_PRODUCT; RING_POW]]) in
  prove
   (`!(k:A ring) (p:num) (z:A).
       field k /\ prime p /\ z IN ring_carrier k /\ ring_order k z = p
       ==> ring_mul (laurent_field k)
            (ring_product (laurent_field k) {b | b < p}
              (\b. laurent_qtwist k (ring_pow k z b)
                    (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                       (poly_var integer_ring 0)
                                       modular_etaunit))))
            (laurent_qexpand k (p * p)
              (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                 (poly_var integer_ring 0) modular_etaunit))) =
           ring_mul (laurent_field k)
            (laurent_const k (ring_product k {b | b < p} (\b. ring_pow k z b)))
            (ring_pow (laurent_field k)
              (laurent_qexpand k p
                (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                   (poly_var integer_ring 0) modular_etaunit)))
              (p + 1))`,
    let lemG = prove
     (`!(r:B ring) c a b P E Q U.
         c IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
         P IN ring_carrier r /\ E IN ring_carrier r /\ Q IN ring_carrier r /\
         U IN ring_carrier r /\ ring_mul r P E = ring_mul r Q U
         ==> ring_mul r (ring_mul r (ring_mul r c a) P) (ring_mul r b E) =
             ring_mul r c (ring_mul r (ring_mul r b U) (ring_mul r a Q))`,
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_mul r (ring_mul r c (ring_mul r a b))
          (ring_mul r P E):B` THEN
      CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC]) in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~((p:num) = 0) /\ ~(p * p = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field(laurent_field(k:A ring)) /\
      laurent_t k IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LRF_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k z p = ring_1 (k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_pow k z p = ring_1 (k:A ring)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. ring_pow k z b IN ring_carrier k /\
          ~(ring_pow k z b = ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_ofint k modular_etaunit IN ring_carrier(laurent_field
        (k:A ring))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `0`; `0`] sbn_eta_cong)
         THEN ASM_SIMP_TAC[LE_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                       (poly_var integer_ring 0) modular_etaunit) =
      ring_mul (laurent_field k) (laurent_t k) (laurent_ofint
          (k:A ring) modular_etaunit)`
    SUBST1_TAC THENL
     [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_LAURENT_OFINT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
          POWSER_VAR;
        IN_SING; TATEJ_ETAUNIT_CARRIER]) THEN
      ASM_SIMP_TAC[sbn_ofint_var];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. laurent_qtwist k (ring_pow k z b)
            (ring_mul (laurent_field k) (laurent_t k)
                (laurent_ofint k modular_etaunit)) =
          ring_mul (laurent_field k)
            (ring_mul (laurent_field k) (laurent_const k (ring_pow k z b))
               (laurent_t k))
            (laurent_qtwist k (ring_pow k z b) (laurent_ofint
                (k:A ring) modular_etaunit))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k z b:A`]
        RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_pow k z b:A`; `0`; `laurent_t
          (k:A ring)`; `1`]
        sbn_tw_facts) THEN
      ASM_SIMP_TAC[RING_POW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ~(n = 0)
          ==> laurent_qexpand k n
                (ring_mul (laurent_field k) (laurent_t k)
                    (laurent_ofint k modular_etaunit)) =
              ring_mul (laurent_field k) (ring_pow (laurent_field k)
                  (laurent_t k) n)
                (laurent_qexpand k n (laurent_ofint
                    (k:A ring) modular_etaunit))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND)
          THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `n:num`; `0`; `laurent_t (k:A ring)`; `1`]
        sbn_ex_facts) THEN
      ASM_SIMP_TAC[RING_POW_1; MULT_CLAUSES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `\b:num. ring_mul (laurent_field k) (laurent_const k (ring_pow k z b))
                 (laurent_t (k:A ring))`;
      `\b:num. laurent_qtwist k (ring_pow k z b) (laurent_ofint
          (k:A ring) modular_etaunit)`;
      `{b:num | b < p}`] RING_PRODUCT_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; LAURENT_CONST;
                   sbn_tw_facts];
      ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `\b:num. laurent_const (k:A ring) (ring_pow k z b)`;
      `\b:num. laurent_t (k:A ring)`; `{b:num | b < p}`] RING_PRODUCT_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; LAURENT_CONST]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    SUBGOAL_THEN
     `ring_product (laurent_field k) {b | b < p}
        (\b. laurent_const k (ring_pow k z b)) =
      laurent_const k (ring_product k {b | b < p} (\b. ring_pow
          (k:A ring) z b))`
    SUBST1_TAC THENL
     [MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_PRODUCT th;
        FINITE_NUMSEG_LT; RING_POW]) THEN
      REWRITE_TAC[o_DEF];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL; RING_POW; sbn_ex_facts] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_MUL_POW; RING_POW_POW; MULT_CLAUSES; RING_MUL;
                 RING_POW; sbn_ex_facts] THEN
    MATCH_MP_TAC lemG THEN
    ASM_SIMP_TAC[RING_PRODUCT; RING_POW; RING_MUL; LAURENT_CONST; sbn_ex_facts;
                 sbn_star]);;

