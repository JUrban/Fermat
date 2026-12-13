(* ========================================================================= *)
(* Over a field k, if c * (j - b0)^M * Delta^M = 1 with c nonzero and M      *)
(* nonzero, then (j - b0) * Delta is a nonzero constant of k. The Laurent    *)
(* series over k are laurent_field k with the constants laurent_const k;     *)
(* Delta is laurent_ofint k of q * modular_etaunit (modular_etaunit is the   *)
(* 24th power of the eta product); j is modular_jq k; the value at j of a    *)
(* polynomial G is poly_extend (k,laurent_field k) (laurent_const k) (\v.    *)
(* modular_jq k) G.                                                          *)
(* ========================================================================= *)

needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_tatej.ml";;

(* ------------------------------------------------------------------------- *)
(* (j - b0) * Delta is a root of the nonzero polynomial C c * X^M - 1 over   *)
(* k, hence algebraic over k and so a constant                               *)
(* (LAURENT_ALGEBRAIC_EXISTS_CONST). The carriers of c and b0 are explicit.  *)
(* ------------------------------------------------------------------------- *)

let STARBANK_ONEPOINT =
  let sbo_eval = prove
   (`!(k:A ring) (c:A) (b0:A) (M:num) z.
        field k /\ c IN ring_carrier k /\ b0 IN ring_carrier k /\
        z IN ring_carrier(laurent_field k)
        ==> poly_extend (k,laurent_field k) (laurent_const k) (\v:1. z)
             (ring_mul (poly_ring k (:1)) (poly_const k c)
               (ring_pow (poly_ring k (:1))
                 (ring_sub (poly_ring k (:1)) (poly_var k one)
                     (poly_const k b0))
                 M)) =
            ring_mul (laurent_field k) (laurent_const k c)
             (ring_pow (laurent_field k)
               (ring_sub (laurent_field k) z (laurent_const k b0)) M)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,laurent_field k) (laurent_const
        (k:A ring))`
    ASSUME_TAC THENL [ASM_MESON_TAC[LAURENT_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring k (:1),laurent_field k)
        (poly_extend (k,laurent_field k) (laurent_const (k:A ring)) (\v:1. z))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_const k (c:A) IN ring_carrier(poly_ring k (:1)) /\
      poly_const k (b0:A) IN ring_carrier(poly_ring k (:1)) /\
      poly_var k (one:1) IN ring_carrier(poly_ring (k:A ring) (:1))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST] THEN
      REWRITE_TAC[RING_POLYNOMIAL; POLY_VAR_UNIV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_SUB th; RING_POW; RING_SUB;
                   POLY_EXTEND_CONST; POLY_EXTEND_VAR])) in
  let sbo_alg = prove
   (`!(k:A ring) (c:A) (M:num) z.
        field k /\ c IN ring_carrier k /\ ~(M = 0) /\
        z IN ring_carrier(laurent_field k) /\
        ring_mul (laurent_field k) (laurent_const k c)
                 (ring_pow (laurent_field k) z M) = ring_1 (laurent_field k)
        ==> algebraic_over (k,laurent_field k) (laurent_const k) z`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_const k (c:A) IN ring_carrier(poly_ring k (:1)) /\
      poly_const k (ring_0 k) IN ring_carrier(poly_ring k (:1)) /\
      poly_var k (one:1) IN ring_carrier(poly_ring (k:A ring) (:1))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_CONST; RING_0] THEN
      REWRITE_TAC[RING_POLYNOMIAL; POLY_VAR_UNIV];
      ALL_TAC] THEN
    ABBREV_TAC
     `p = ring_sub (poly_ring k (:1))
           (ring_mul (poly_ring k (:1)) (poly_const k c)
             (ring_pow (poly_ring k (:1))
               (ring_sub (poly_ring k (:1)) (poly_var k one)
                         (poly_const k (ring_0 k))) M))
           (ring_1 (poly_ring (k:A ring) (:1)))` THEN
    SUBGOAL_THEN `p IN ring_carrier(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if (try fst(dest_var(rhs(concl th))) = "p" with Failure _ -> false)
        then SUBST1_TAC(SYM th) else NO_TAC) THEN
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN ring_carrier(laurent_field k)
          ==> poly_extend (k,laurent_field k) (laurent_const k) (\v:1. w) p =
              ring_sub (laurent_field k)
                (ring_mul (laurent_field k) (laurent_const k c)
                  (ring_pow (laurent_field k) w M))
                (ring_1 (laurent_field (k:A ring)))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_homomorphism(poly_ring k (:1),laurent_field k)
          (poly_extend (k,laurent_field k) (laurent_const (k:A ring))
              (\v:1. w))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if (try fst(dest_var(rhs(concl th))) = "p" with Failure _ -> false)
        then SUBST1_TAC(SYM th) else NO_TAC) THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring k (:1)) (poly_const k c)
       (ring_pow (poly_ring k (:1))
         (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k
             (ring_0 k)))
         M) IN ring_carrier(poly_ring (k:A ring) (:1))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      let th' = MATCH_MP RING_HOMOMORPHISM_SUB th in
      ASM_SIMP_TAC[th'; MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    ASM_SIMP_TAC[sbo_eval; RING_0] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
      `ring_homomorphism(k,laurent_field k) (laurent_const (k:A ring))`)] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[algebraic_over] THEN EXISTS_TAC `p:(1->num)->A` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_0(laurent_field (k:A ring))`) THEN
    ASM_REWRITE_TAC[RING_0; RING_POW_ZERO] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring k (:1),laurent_field k)
        (poly_extend (k,laurent_field k) (laurent_const (k:A ring))
                     (\v:1. ring_0(laurent_field k)))`
    (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_LZERO; RING_1] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL; RING_NEG_EQ_0; RING_1]) in
  prove
   (`!(k:A ring) (M:num) (c:A) (b0:A).
       field k /\ ~(M = 0) /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
       b0 IN ring_carrier k /\
       ring_mul (laurent_field k)
        (poly_extend (k,laurent_field k) (laurent_const k) (\v. modular_jq k)
          (ring_mul (poly_ring k (:1)) (poly_const k c)
            (ring_pow (poly_ring k (:1))
              (ring_sub (poly_ring k (:1)) (poly_var k one) (poly_const k b0))
              M)))
        (ring_pow (laurent_field k)
          (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                             (poly_var integer_ring 0) modular_etaunit)) M) =
       ring_1 (laurent_field k)
       ==> ?g. g IN ring_carrier k /\ ~(g = ring_0 k) /\
               ring_mul (laurent_field k)
                (ring_sub (laurent_field k) (modular_jq k) (laurent_const k b0))
                (laurent_ofint k (ring_mul (powser_ring integer_ring {0})
                                   (poly_var integer_ring 0) modular_etaunit)) =
               laurent_const k g`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `D = laurent_ofint (k:A ring) (ring_mul (powser_ring integer_ring {0})
                               (poly_var integer_ring 0) modular_etaunit)` THEN
    MP_TAC(SPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `D IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_LAURENT_OFINT
                      (ASSUME `field (k:A ring)`)) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC RING_MUL THEN
      REWRITE_TAC[TATEJ_ETAUNIT_CARRIER; POWSER_VAR; IN_SING];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_jq k IN ring_carrier(laurent_field (k:A ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULAR_JQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const k (b0:A) IN ring_carrier(laurent_field k) /\
      laurent_const k (c:A) IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `b0:A`; `M:num`; `modular_jq (k:A ring)`]
           sbo_eval) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ABBREV_TAC
     `f = ring_mul (laurent_field k)
           (ring_sub (laurent_field k) (modular_jq k) (laurent_const k b0))
           (D:((1->num)->A)#((1->num)->A)->bool)` THEN
    SUBGOAL_THEN `f IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
     [EXPAND_TAC "f" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (laurent_const k c)
        (ring_pow (laurent_field k) f M) = ring_1 (laurent_field (k:A ring))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if (try fst(dest_var(rhs(concl th))) = "f" with Failure _ -> false)
        then SUBST1_TAC(SYM th) else NO_TAC) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_SUB] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `M:num`;
        `f:((1->num)->A)#((1->num)->A)->bool`] sbo_alg) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `f:((1->num)->A)#((1->num)->A)->bool`] LAURENT_ALGEBRAIC_EXISTS_CONST)
            THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul (laurent_field k) (laurent_const k c)
        (ring_pow (laurent_field k) f M) = ring_1 (laurent_field (k:A ring))`
            THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

