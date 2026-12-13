(* ========================================================================= *)
(* For a field k and a prime p: if j(q^p) is not the value at j of any       *)
(* polynomial over k, then j(q^p) is not in the subfield of k((q)) generated *)
(* by the constants and j. Route: j(q^p) satisfies a monic relation over     *)
(* k[j] (the modular polynomial, monic of degree psi(p) in its second        *)
(* variable); k[j] is a polynomial ring (j is transcendental), hence a PID,  *)
(* hence integrally closed, so a quotient a/b of elements of k[j] satisfying *)
(* a monic relation over k[j] lies in k[j]. The Laurent series over k are    *)
(* laurent_field k with the constants laurent_const k; j is modular_jq k;    *)
(* the value at j of a polynomial P is poly_extend (k,laurent_field k)       *)
(* (laurent_const k) (\v. modular_jq k) P; q -> q^p is laurent_qexpand k p.  *)
(* ========================================================================= *)

needs "ANT/integral.ml";;
needs "FLT/modcurve_phi.ml";;
needs "FLT/modcurve_jq.ml";;

let MODULAR_JQN_PRIME_NOT_IN_ADJOIN =
  let adj_mono = prove
   (`!k:A ring. field k
       ==> ring_monomorphism(poly_ring k (:1),laurent_field k)
            (poly_extend (k,laurent_field k) (laurent_const k)
               (\v:1. modular_jq k))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[transcendental_over; algebraic_over] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]) in
  let adj_sub = prove
   (`!k:A ring. field k
       ==> ring_carrier(subring_generated (laurent_field k)
             (IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq k}))
           SUBSET IMAGE (poly_extend (k,laurent_field k) (laurent_const k)
                           (\v:1. modular_jq k))
                  (ring_carrier(poly_ring k (:1)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      MATCH_MP adj_mono) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_SING] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [EXISTS_TAC `poly_const k (x':A):(1->num)->A` THEN
        ASM_SIMP_TAC[POLY_CONST; POLY_EXTEND_CONST];
        EXISTS_TAC `poly_var k (one:1):(1->num)->A` THEN
        ASM_SIMP_TAC[POLY_VAR_UNIV; POLY_EXTEND_VAR]];
      MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
      ASM_REWRITE_TAC[CARRIER_SUBRING_OF]]) in
  let adj_coef = prove
   (`!(k:A ring) (c:num->num->int) m a.
       field k
       ==> ring_sum (poly_ring k (:1)) (0..m)
            (\b. ring_mul (poly_ring k (:1)) (poly_const k (ring_of_int k (c a
                b)))
                   (ring_pow (poly_ring k (:1)) (poly_var k (one:1)) b))
           IN ring_carrier(poly_ring k (:1)) /\
           poly_extend (k,laurent_field k) (laurent_const k) (\v:1. modular_jq
               k)
            (ring_sum (poly_ring k (:1)) (0..m)
             (\b. ring_mul (poly_ring k (:1)) (poly_const k (ring_of_int k (c
                 a b)))
                    (ring_pow (poly_ring k (:1)) (poly_var k (one:1)) b))) =
           ring_sum (laurent_field k) (0..m)
            (\b. ring_mul (laurent_field k)
                  (laurent_const k (ring_of_int k (c a b)))
                  (ring_pow (laurent_field k) (modular_jq k) b))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      MATCH_MP adj_mono) THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN
    MP_TAC(ISPEC `k:A ring` MODULAR_JQ) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[RING_SUM];
      FIRST_ASSUM(fun th ->
        W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM
            th) o
          lhand o snd)) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[RING_POW; POLY_CONST; POLY_VAR_UNIV; RING_OF_INT];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      MP_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
        (MATCH_MP adj_mono (ASSUME `field(k:A ring)`))) THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_POW th;
                     RING_POW; POLY_CONST; POLY_VAR_UNIV; RING_OF_INT]) THEN
      ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_OF_INT]]) in
  let adj_split = prove
   (`!r (f:num->A) n m.
       n <= m /\ f n IN ring_carrier r /\
       (!a. n < a /\ a <= m ==> f a = ring_0 r)
       ==> ring_sum r (0..m) f = ring_add r (f n) (ring_sum r {i | i < n} f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_sum r (0..m) (f:num->A) =
                  ring_sum r (n INSERT {i | i < n}) f` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM; IN_NUMSEG] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]])
          in
  let adj_int = prove
   (`!(k:A ring) p.
       field k /\ prime p
       ==> ?n D. (!i. i < n ==> D i IN ring_carrier(poly_ring k (:1))) /\
             ring_add (laurent_field k)
              (ring_pow (laurent_field k) (laurent_qexpand k p (modular_jq k))
                  n)
              (ring_sum (laurent_field k) {i | i < n}
                (\i. ring_mul (laurent_field k)
                      (poly_extend (k,laurent_field k) (laurent_const k)
                         (\v:1. modular_jq k) (D i))
                      (ring_pow (laurent_field k)
                         (laurent_qexpand k p (modular_jq k)) i))) =
             ring_0 (laurent_field k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP MODULAR_JQ (ASSUME `field(k:A ring)`))) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `modular_jq(k:A ring)`]
      LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (CONJUNCT1(MATCH_MP LAURENT_CONST
      (ASSUME `field(k:A ring)`)))) THEN DISCH_TAC THEN
    MP_TAC(SPEC `p:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
      (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `dedekind_psi p <= m` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      MP_TAC(ASSUME `!b. (c:num->num->int) (dedekind_psi p) b =
                         if b = 0 then &1 else &0`) THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN
      MP_TAC(ASSUME `!a b. m < a \/ m < b ==> (c:num->num->int) a b = &0`) THEN
      DISCH_THEN(MP_TAC o SPECL [`dedekind_psi p`; `0`]) THEN
      REWRITE_TAC[ASSUME `m < dedekind_psi p`] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:num->num->int`; `m:num`; `p:num`; `1`]
      MODULAR_JQ_PHI_QEXPAND) THEN
    ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_1] THEN
    REWRITE_TAC[LAURENT_ZPOLY2] THEN
    DISCH_THEN(fun th ->
      EXISTS_TAC `dedekind_psi p` THEN
      EXISTS_TAC `\a. ring_sum (poly_ring k (:1)) (0..m)
            (\b. ring_mul (poly_ring k (:1))
                   (poly_const k (ring_of_int k ((c:num->num->int) a b)))
                   (ring_pow (poly_ring (k:A ring) (:1)) (poly_var k (one:1))
                       b))`
      THEN ASM_SIMP_TAC[adj_coef] THEN SUBST1_TAC(SYM th)) THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`laurent_field(k:A ring)`; rand(rand w);
      `dedekind_psi p`; `m:num`] adj_split)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUM; RING_POW];
        REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_POW; RING_SUM_0]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(MESON[] `!r x y:B. x = ring_1 r /\ ring_mul r (ring_1 r) y = y
                            ==> y = ring_mul r x y`) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL_LID; RING_POW]] THEN
    TRANS_TAC EQ_TRANS `ring_sum (laurent_field k) (0..m)
      (\b. if b = 0 then ring_1(laurent_field k)
           else ring_0(laurent_field (k:A ring)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_OF_INT_0; RING_OF_INT_1; LAURENT_CONST_1; RING_POW_0;
                   RING_MUL_LID; RING_MUL_LZERO; RING_POW; RING_1];
      REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; RING_1]]) in
  let adj_clear = prove
   (`!r (y:B) b n (e:num->B).
       y IN ring_carrier r /\ b IN ring_carrier r /\
       (!i. i < n ==> e i IN ring_carrier r) /\
       ring_add r (ring_pow r y n)
        (ring_sum r {i | i < n} (\i. ring_mul r (e i) (ring_pow r y i))) =
       ring_0 r
       ==> ring_add r (ring_pow r (ring_mul r y b) n)
            (ring_sum r {i | i < n}
              (\i. ring_mul r (e i)
                    (ring_mul r (ring_pow r (ring_mul r y b) i)
                                (ring_pow r b (n - i))))) =
           ring_0 r`,
    let id1 = RING_RULE
     `!r e Y B C:B. e IN ring_carrier r /\ Y IN ring_carrier r /\
                    B IN ring_carrier r /\ C IN ring_carrier r
       ==> ring_mul r e (ring_mul r (ring_mul r Y B) C) =
           ring_mul r (ring_mul r B C) (ring_mul r e Y)`
    and id2 = RING_RULE
     `!r Y P S:B. Y IN ring_carrier r /\ P IN ring_carrier r /\
                  S IN ring_carrier r
       ==> ring_add r (ring_mul r Y P) (ring_mul r P S) =
           ring_mul r P (ring_add r Y S)` in
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sum r {i | i < n}
       (\i. ring_mul r (e i) (ring_mul r (ring_pow r (ring_mul r y b) i)
                                         (ring_pow r b (n - i)))) =
      ring_sum r {i | i < n}
       (\i. ring_mul r (ring_pow r b n) (ring_mul r (e i) (ring_pow r (y:B)
           i)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_pow r b n =
                    ring_mul r (ring_pow r b i) (ring_pow r (b:B) (n - i))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD; ARITH_RULE `(i:num) < n ==> i + (n -
           i) = n`];
        ASM_SIMP_TAC[RING_MUL_POW] THEN MATCH_MP_TAC id1 THEN
        ASM_SIMP_TAC[RING_POW]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_LMUL; RING_POW; RING_MUL; FINITE_NUMSEG_LT;
        IN_ELIM_THM;
                 RING_MUL_POW] THEN
    ASM_SIMP_TAC[id2; RING_POW; RING_SUM; RING_MUL_RZERO]) in
  let adj_hom = prove
   (`!R L (f:B->C) u w n D.
       ring_homomorphism(R,L) f /\ u IN ring_carrier R /\
       w IN ring_carrier R /\ (!i. i < n ==> D i IN ring_carrier R)
       ==> f(ring_add R (ring_pow R u n)
              (ring_sum R {i | i < n}
                (\i. ring_mul R (D i)
                      (ring_mul R (ring_pow R u i) (ring_pow R w (n - i)))))) =
           ring_add L (ring_pow L (f u) n)
            (ring_sum L {i | i < n}
              (\i. ring_mul L (f(D i))
                    (ring_mul L (ring_pow L (f u) i)
                                (ring_pow L (f w) (n - i)))))`,
    (* ANT/integral.ml *)
    MATCH_ACCEPT_TAC INTEGRAL_HOMOGENEOUS_HOMOMORPHIC_IMAGE) in
  prove
   (`!(k:A ring) p.
          field k /\ prime p /\
          (!P. P IN ring_carrier(poly_ring k (:1))
               ==> ~(poly_extend (k,laurent_field k) (laurent_const k)
                       (\v:1. modular_jq k) P =
                     laurent_qexpand k p (modular_jq k)))
          ==> ~(laurent_qexpand k p (modular_jq k) IN
                ring_carrier(subfield_generated (laurent_field k)
                 (IMAGE (laurent_const k) (ring_carrier k) UNION
                  {modular_jq k})))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP LAURENT_FIELD) THEN
    ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
      (MATCH_MP adj_mono (ASSUME `field(k:A ring)`))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP MODULAR_JQ (ASSUME `field(k:A ring)`))) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `modular_jq(k:A ring)`]
      LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`laurent_field(k:A ring)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq(k:A ring)}`;
      `laurent_qexpand k p (modular_jq(k:A ring))`]
      SUBFIELD_GENERATED_QUOTIENTS) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:((1->num)->A)#((1->num)->A)->bool`;
                         `b:((1->num)->A)#((1->num)->A)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k) /\
      (b:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET]; ALL_TAC]
         THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k) (laurent_qexpand k p (modular_jq k)) b =
      (a:((1->num)->A)#((1->num)->A)->bool)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_div (laurent_field k) a b =
                   laurent_qexpand k p (modular_jq(k:A ring))` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP adj_sub (ASSUME `field(k:A ring)`)) THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:((1->num)->A)#((1->num)->A)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `b:((1->num)->A)#((1->num)->A)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(1->num)->A`
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    SUBGOAL_THEN `~(w = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] adj_int) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num`
      (X_CHOOSE_THEN `D:num->(1->num)->A` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPEC `poly_ring (k:A ring) (:1)` INTEGRALLY_CLOSED_ALT) THEN
    ASM_SIMP_TAC[PID_IMP_INTEGRALLY_CLOSED; PID_POLY_RING] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:(1->num)->A`; `w:(1->num)->A`;
      `D:num->(1->num)->A`; `n:num`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]
        (MATCH_MP adj_mono (ASSUME `field(k:A ring)`)))) THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) (ISPECL [`poly_ring (k:A ring) (:1)`;
        `laurent_field (k:A ring)`] adj_hom) o lhand o snd) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`laurent_field(k:A ring)`;
        `laurent_qexpand k p (modular_jq(k:A ring))`;
        `b:((1->num)->A)#((1->num)->A)->bool`; `n:num`;
        `\i. poly_extend (k,laurent_field k) (laurent_const k)
               (\v:1. modular_jq k) ((D:num->(1->num)->A) i)`] adj_clear) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_SIMP_TAC[];
        REWRITE_TAC[]];
      REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
      X_GEN_TAC `P:(1->num)->A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:(1->num)->A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `laurent_qexpand k p (modular_jq(k:A ring))`))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `poly_extend (k,laurent_field k) (laurent_const k)
         (\v:1. modular_jq k) (P:(1->num)->A) IN ring_carrier(laurent_field k)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `ring_div (laurent_field k) a b =
                   laurent_qexpand k p (modular_jq(k:A ring))` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `a = ring_mul (laurent_field k)
         (poly_extend (k,laurent_field k) (laurent_const k)
           (\v:1. modular_jq k) (P:(1->num)->A)) b` SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          lhs(concl th) = `u:(1->num)->A`)) THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          rhs(concl th) = `a:((1->num)->A)#((1->num)->A)->bool` &&
              is_comb(lhs(concl th)) &&
          rand(lhs(concl th)) = `ring_mul (poly_ring (k:A ring) (:1)) w P`))
              THEN
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])
            THEN
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN
        ASM_REWRITE_TAC[]]]);;
