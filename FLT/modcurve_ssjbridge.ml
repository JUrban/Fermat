(* ========================================================================= *)
(* The supersingular j-set bridge: over an algebraically closed field k of   *)
(* odd prime characteristic q, an elliptic curve has trivial q-torsion iff   *)
(* its Hasse invariant (FLT/eclegendrevr.ml) is 0, so the set ec_ssjset q k  *)
(* of FLT/ecsupersingj.ml equals the set ss_jset_hasse q k of                *)
(* FLT/modcurve_ssjhasse.ml.                                                 *)
(* ========================================================================= *)

needs "FLT/ecdivcomp.ml";;
needs "FLT/ecsupersingj.ml";;
needs "FLT/modcurve_ssjhasse.ml";;

(* ------------------------------------------------------------------------- *)
(* EC_PTORS_TRIVIAL_IFF_HASSE_INVARIANT_ZERO: over an algebraically closed   *)
(* field k of odd prime characteristic q, an elliptic curve has trivial      *)
(* q-torsion (ec_ptriv) iff its Hasse invariant is 0. Route: the curve is    *)
(* isomorphic to a Legendre curve E_lam (EC_LEGENDRE_FORM); both sides are   *)
(* isomorphism invariants (EC_PTRIV_ISOMORPHIC; ssjb_iso_hasse from          *)
(* EC_HASSE_INVARIANT_COV) and the Hasse invariant of E_lam is the Deuring   *)
(* polynomial at lam (ssjb_hasse_leg). If lam^(q^n) = lam for some n >= 1,   *)
(* lam lies in a finite subfield and ssjb_legendre_alg (SSE_LEGENDRE_PTRIV)  *)
(* applies.                                                                  *)
(* Otherwise ssjb_trans shows that the q-torsion is not trivial: the         *)
(* division polynomial ec_prepsi q of the generic Legendre curve over k[T]   *)
(* has Frobenius-fixed coefficients (ssjb_qt_frob), trivial q-torsion of     *)
(* E_lam forces all its nonconstant coefficients to vanish at lam            *)
(* (ssjb_ptriv_noroot) and so to be 0 (ssjb_frob_alg: a nonzero polynomial   *)
(* with Frobenius-fixed coefficients has only roots with lam^(q^n) = lam),   *)
(* and then every Legendre curve over k would have trivial q-torsion         *)
(* (ssjb_const_ptriv), so the Deuring polynomial would have the infinitely   *)
(* many roots of ssjb_alg_inf, against HASSE_POLY_ROOTS; and the Hasse       *)
(* invariant is nonzero by ssjb_frob_alg with the Frobenius-fixed            *)
(* coefficients of the Deuring polynomial (ssjb_hasse_frob).                 *)
(* ------------------------------------------------------------------------- *)

let EC_PTORS_TRIVIAL_IFF_HASSE_INVARIANT_ZERO =
  let ssjb_frob_alg = prove
   (`!(k:A ring) (c:(1->num)->A) (lam:A).
       integral_domain k /\ prime(ring_char k) /\
       c IN ring_carrier(poly_ring k (:1)) /\ ~(c = ring_0(poly_ring k (:1))) /\
       (!m. ring_pow k (c m) (ring_char k) = c m) /\
       lam IN ring_carrier k /\ poly_eval k c lam = ring_0 k
       ==> ?n. 1 <= n /\ ring_pow k lam (ring_char k EXP n) = lam`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `p = ring_char(k:A ring)` THEN
    SUBGOAL_THEN `!m. (c:(1->num)->A) m IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. ring_pow k (lam:A) (p EXP i) IN
                      {x | x IN ring_carrier k /\ poly_eval k c x = ring_0 k}`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_POW] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `lam:A`;
        `\x:A. ring_pow k x (p EXP i)`; `c:(1->num)->A`]
        POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
      MP_TAC(ISPECL [`k:A ring`; `i:num`]
        RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
      ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\x:A. ring_pow (k:A ring) x (p EXP i)) o
        (c:(1->num)->A) = c`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `m:1->num` THEN
        MP_TAC(ISPECL [`k:A ring`; `(c:(1->num)->A) m`; `1`; `i:num`]
          SSE_FROBENIUS_MULTIPLE) THEN
        ASM_REWRITE_TAC[EXP_1; MULT_CLAUSES];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO; EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c:(1->num)->A`] POLY_ROOT_BOUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `?i j. i < j /\ ring_pow k (lam:A) (p EXP i) = ring_pow k
      lam (p EXP j)`
    STRIP_ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
       PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_TAC THEN
      MP_TAC(ISPEC `\i. ring_pow k (lam:A) (p EXP i)` INFINITE_IMAGE_INJ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
        DISJ_CASES_TAC(SPECL [`i:num`; `j:num`] LT_CASES) THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `(:num)`) THEN REWRITE_TAC[num_INFINITE] THEN
      REWRITE_TAC[INFINITE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{x | x IN ring_carrier k /\ poly_eval k c x = ring_0 (k:A
        ring)}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LT_EXISTS]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    EXISTS_TAC `SUC d` THEN REWRITE_TAC[ARITH_RULE `1 <= SUC d`] THEN
    MP_TAC(ISPECL [`k:A ring`; `i:num`]
      RING_MONOMORPHISM_FROBENIUS_ITERATE) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN
    FIRST_X_ASSUM(MP_TAC o SYM) THEN
    REWRITE_TAC[EXP_ADD] THEN ASM_MESON_TAC[MULT_SYM]) in
  let ssjb_hasse_leg = prove
   (`!q (k:A ring) (lam:A).
       field k /\ prime q /\ ~(q = 2) /\ ring_char k = q /\
         lam IN ring_carrier k
       ==> (ec_hasse_invariant q (ec_legendre k lam) = ring_0 k <=>
            poly_eval k (hasse_poly k) lam = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ODD q` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_ODD];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q divides 4)` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 = 2 EXP 2`] THEN
      ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME; PRIME_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    ASM_SIMP_TAC[EC_HASSE_INVARIANT_LEGENDRE; SSC_HASSE_EVAL_SUM] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW; RING_NEG; RING_OF_NUM; RING_SUM] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_NEG; RING_NEG_EQ_0;
                 RING_OF_NUM; RING_OF_NUM_EQ_0]) in
  let ssjb_alg_inf = prove
   (`!k:A ring. algebraically_closed_field k /\ prime(ring_char k)
       ==> INFINITE {x | x IN ring_carrier k /\
                         ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x}`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[INFINITE] THEN
    ABBREV_TAC `s = {x | x IN ring_carrier k /\
                         ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) =
                           (x:A)}` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `CARD(s:A->bool) + 1`;
      `{x | x IN ring_carrier k /\
            ring_pow k x (ring_char k EXP (CARD(s:A->bool) + 1)) = (x:A)}`]
      SSA_FIXED_FIELD) THEN
    ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
      [`{x | x IN ring_carrier k /\
             ring_pow k x (ring_char k EXP (CARD(s:A->bool) + 1)) = (x:A)}`;
       `s:A->bool`] CARD_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET;
       IN_ELIM_THM] THEN
      MESON_TAC[ARITH_RULE `1 <= n + 1`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM NOT_LT] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (CARD(s:A->bool) + 1)` THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `CARD(s:A->bool) + 1` LT_POW2_REFL) THEN ARITH_TAC;
      MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_MESON_TAC[PRIME_GE_2]]) in
  let ssjb_legendre_alg = prove
   (`!k lam:A.
          algebraically_closed_field k /\ prime(ring_char k) /\
          ~(ring_char k = 2) /\
          (?n. 1 <= n /\ ring_pow k lam (ring_char k EXP n) = lam) /\
          lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k)
          ==> (ec_ptriv(ec_legendre k lam) <=>
               poly_eval k (hasse_poly k) lam = ring_0 k)`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      MP_TAC th THEN STRIP_ASSUME_TAC th) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `{lam:A}`] SSE_FINITE_SUBFIELD) THEN
    ASM_SIMP_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2; SING_SUBSET] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:A ring` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    MP_TAC(ISPECL [`f:A ring`; `k:A ring`; `\x:A. x`; `lam:A`]
      SSE_LEGENDRE_PTRIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[]) in
  let ssjb_qt_frob = prove
   (`!(k:A ring) (n:int).
       field k /\ prime(ring_char k)
       ==> !m m'. ring_pow k (ec_prepsi (ec_legendre (poly_ring k (:1))
                                           (poly_var k one)) n m m')
                           (ring_char k) =
                  ec_prepsi (ec_legendre (poly_ring k (:1)) (poly_var k one))
                    n m m'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_legendre] THEN
    ABBREV_TAC `R = poly_ring (k:A ring) (:1)` THEN
    ABBREV_TAC `t = poly_var (k:A ring) one` THEN
    ABBREV_TAC `frb = \p:(1->num)->A. (\x. ring_pow k x (ring_char k)) o p` THEN
    SUBGOAL_THEN `ring_homomorphism(R,R) (frb:((1->num)->A)->((1->num)->A))`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["R"; "frb"] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_RINGS THEN
      REWRITE_TAC[GSYM ring_endomorphism] THEN
      ASM_SIMP_TAC[RING_ENDOMORPHISM_FROBENIUS];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:(1->num)->A) IN ring_carrier R` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["R"; "t"] THEN
      REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(frb:((1->num)->A)->((1->num)->A)) t = t` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["frb"; "t"] THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; poly_var] THEN GEN_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_POW_ONE; RING_POW_ZERO] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:((1->num)->A) ring`; `R:((1->num)->A) ring`;
      `frb:((1->num)->A)->((1->num)->A)`; `ring_0 R:(1->num)->A`;
      `ring_neg R (ring_add R (ring_1 R) (t:(1->num)->A))`;
      `ring_0 R:(1->num)->A`; `t:(1->num)->A`; `ring_0 R:(1->num)->A`;
      `n:int`] EC_PREPSI_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_HOMOMORPHISM_0;
      RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_1] THEN
    FIRST_ASSUM(fun th -> let f l = MATCH_MP l th in
       ASM_SIMP_TAC[f RING_HOMOMORPHISM_0; f RING_HOMOMORPHISM_1;
                    f RING_HOMOMORPHISM_NEG; f RING_HOMOMORPHISM_ADD;
                    RING_ADD; RING_1; RING_NEG]) THEN
    EXPAND_TAC "frb" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    MESON_TAC[]) in
  let ssjb_ptriv_noroot = prove
   (`!(k:A ring) lam x.
       algebraically_closed_field k /\ lam IN ring_carrier k /\
       ~(ec_disc(ec_legendre k lam) = ring_0 k) /\
       ec_ptriv(ec_legendre k lam) /\ x IN ring_carrier k
       ==> ~(poly_eval k (ec_prepsi (ec_legendre k lam) (&(ring_char k))) x =
             ring_0 k)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_legendre; ec_ptriv] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`;
      `ring_neg k (ring_add k (ring_1 k) lam):A`; `ring_0 k:A`; `lam:A`;
      `ring_0 k:A`; `x:A`] EC_CURVE_ABOVE) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD] THEN
    DISCH_THEN(X_CHOOSE_TAC `y:A`) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`;
      `ring_neg k (ring_add k (ring_1 k) lam):A`; `ring_0 k:A`; `lam:A`;
      `ring_0 k:A`; `ring_char(k:A ring)`; `x:A`; `y:A`]
      EC_PREPSI_ROOT_IMP_TORSION) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
    ASM_MESON_TAC[option_DISTINCT]) in
  let ssjb_const_ptriv = prove
   (`!(k:A ring) mu.
       field k /\ prime(ring_char k) /\ ~(ring_char k = 2) /\
       mu IN ring_carrier k /\ ~(ec_disc(ec_legendre k mu) = ring_0 k) /\
       (!m. ~(m = monomial_1)
            ==> ec_prepsi (ec_legendre k mu) (&(ring_char k)) m = ring_0 k)
       ==> ec_ptriv(ec_legendre k mu)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_legendre; ec_ptriv] THEN STRIP_TAC THEN
    ABBREV_TAC `q = ring_char(k:A ring)` THEN
    ABBREV_TAC `a2 = ring_neg k (ring_add k (ring_1 k) mu):A` THEN
    SUBGOAL_THEN `(a2:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "a2" THEN ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_1];
       ALL_TAC] THEN
    ABBREV_TAC
     `Q = ec_prepsi (k,ring_0 k,a2,ring_0 k,mu,ring_0 k) (&q):(1->num)->A` THEN
    SUBGOAL_THEN `ODD q` ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_ODD];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Q = ring_0(poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN MATCH_MP_TAC EC_PREPSI_NONZERO_ODD THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Q:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN MATCH_MP_TAC EC_PREPSI_IN_POLY THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Q:(1->num)->A) monomial_1 IN ring_carrier k /\
                  ~(Q monomial_1 = ring_0 k)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(Q:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries];
        DISCH_TAC THEN
        UNDISCH_TAC `~(Q = ring_0(poly_ring (k:A ring) (:1)))` THEN
        REWRITE_TAC[] THEN
        REWRITE_TAC[POLY_RING_CLAUSES; poly_0; poly_const; COND_ID] THEN
        GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
        REWRITE_TAC[] THEN
        ASM_CASES_TAC `m:1->num = monomial_1` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `Q = poly_const k ((Q:(1->num)->A) monomial_1)`
      ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
      REWRITE_TAC[poly_const] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `P:(A#A)option` (cases "option")) THENL
     [REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`a:A#A`,`a:A#A`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    ASM_CASES_TAC `group_pow (ec_group(k,ring_0 k,a2,ring_0 k,mu,ring_0 k))
                     (SOME(x:A,y:A)) 2 = NONE` THENL
     [SUBGOAL_THEN `SOME(x:A,y:A) IN
         group_carrier(ec_group(k,ring_0 k,a2,ring_0 k,mu,ring_0 k))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; RING_0] THEN
        ASM_REWRITE_TAC[IN];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_id(ec_group(k,ring_0 k,a2,ring_0 k,mu,ring_0 k)) =
                    NONE:(A#A)option` ASSUME_TAC THENL
       [ASM_SIMP_TAC[EC_GROUP; RING_0]; ALL_TAC] THEN
      SUBGOAL_THEN `!d. d divides 2 /\ d divides q ==> d = 1` ASSUME_TAC THENL
       [GEN_TAC THEN STRIP_TAC THEN MP_TAC PRIME_2 THEN REWRITE_TAC[prime] THEN
        DISCH_THEN(MP_TAC o SPEC `d:num` o CONJUNCT2) THEN
          ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[DIVIDES_2; NOT_EVEN];
        ALL_TAC] THEN
      ABBREV_TAC `G = ec_group(k,ring_0 k,a2,ring_0 k,mu,ring_0 (k:A
        ring))` THEN
      MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`]
        GROUP_ELEMENT_ORDER_EQ_1) THEN
      MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`; `2`]
        GROUP_POW_EQ_ID) THEN
      MP_TAC(ISPECL [`G:((A#A)option)group`; `SOME(x:A,y:A)`; `q:num`]
        GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a2:A`; `ring_0 k:A`; `mu:A`;
        `ring_0 k:A`; `q:num`; `x:A`; `y:A`] EC_TORSION_IMP_PREPSI_ROOT) THEN
      ASM_REWRITE_TAC[RING_0] THEN
      ONCE_ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[POLY_EVAL_CONST]]) in
  let ssjb_trans = prove
   (`!(k:A ring) lam.
       algebraically_closed_field k /\ prime(ring_char k) /\
       ~(ring_char k = 2) /\
       lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
       ~(?n. 1 <= n /\ ring_pow k lam (ring_char k EXP n) = lam)
       ==> ~ec_ptriv(ec_legendre k lam)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `poly_var (k:A ring) one IN ring_carrier(poly_ring k (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!mu:A. mu IN ring_carrier k
        ==> ec_prepsi (ec_legendre k mu) (&(ring_char k)) IN
            ring_carrier(poly_ring k (:1))` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ec_legendre] THEN
      MATCH_MP_TAC EC_PREPSI_IN_POLY THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD];
      ALL_TAC] THEN
    ABBREV_TAC `QT = ec_prepsi (ec_legendre (poly_ring (k:A ring) (:1))
                       (poly_var k one)) (&(ring_char k))` THEN
    SUBGOAL_THEN `(QT:(1->num)->(1->num)->A) IN
                  ring_carrier(poly_ring (poly_ring k (:1)) (:1))`
    ASSUME_TAC THENL
     [EXPAND_TAC "QT" THEN REWRITE_TAC[ec_legendre] THEN
      MATCH_MP_TAC EC_PREPSI_IN_POLY THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `!mu m. mu IN ring_carrier k
        ==> poly_eval k ((QT:(1->num)->(1->num)->A) m) mu =
            ec_prepsi (ec_legendre k mu) (&(ring_char k)) m` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "QT" THEN REWRITE_TAC[ec_legendre] THEN
      MP_TAC(ISPECL [`k:A ring`; `(:1)`; `mu:A`]
        RING_HOMOMORPHISM_POLY_EVAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `k:A ring`;
        `\p:(1->num)->A. poly_eval k p mu`;
        `ring_0(poly_ring (k:A ring) (:1))`;
        `ring_neg (poly_ring k (:1)) (ring_add (poly_ring k (:1))
           (ring_1 (poly_ring k (:1))) (poly_var k one)):(1->num)->A`;
        `ring_0(poly_ring (k:A ring) (:1))`; `poly_var (k:A ring) one`;
        `ring_0(poly_ring (k:A ring) (:1))`; `&(ring_char (k:A ring)):int`]
        EC_PREPSI_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD] THEN
      FIRST_ASSUM(fun th -> let f l = BETA_RULE(MATCH_MP l th) in
         ASM_SIMP_TAC[f RING_HOMOMORPHISM_0; f RING_HOMOMORPHISM_1;
                      f RING_HOMOMORPHISM_NEG; f RING_HOMOMORPHISM_ADD;
                      RING_ADD; RING_1; RING_NEG; POLY_EVAL_VAR]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th; o_THM]);
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ec_disc(ec_legendre k lam) = ring_0 (k:A ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[EC_LEGENDRE_NONSINGULAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!m. ~(m = monomial_1)
        ==> ec_prepsi (ec_legendre k lam) (&(ring_char k)) m =
          ring_0 (k:A ring)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `poly_deg (k:A ring) (ec_prepsi (ec_legendre k (lam:A))
         (&(ring_char k))) = 0`
      MP_TAC THENL
       [MP_TAC(ASSUME `algebraically_closed_field (k:A ring)`) THEN
        REWRITE_TAC[algebraically_closed_field] THEN
        DISCH_THEN(MP_TAC o SPEC
          `ec_prepsi (ec_legendre k lam) (&(ring_char k)):(1->num)->A` o
          CONJUNCT2) THEN
        MATCH_MP_TAC(TAUT `a /\ ~c ==> (a /\ ~b ==> c) ==> b`) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
          X_GEN_TAC `x:A` THEN
        MP_TAC(ISPECL [`k:A ring`; `lam:A`; `x:A`] ssjb_ptriv_noroot) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
        `ec_prepsi (ec_legendre k lam) (&(ring_char k)):(1->num)->A`]
        POLY_DEG_EQ_0) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `!mu:A. mu IN ring_carrier k
          ==> ec_prepsi (ec_legendre k mu) (&(ring_char k)) IN
              ring_carrier(poly_ring k (:1))` THEN
        DISCH_THEN(MP_TAC o SPEC `lam:A`) THEN
        ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[poly_const] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. ~(m = monomial_1)
        ==> (QT:(1->num)->(1->num)->A) m = ring_0(poly_ring k (:1))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(?n. 1 <= n /\ ring_pow k lam (ring_char k EXP n) =
        (lam:A))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC ssjb_frob_alg THEN
      EXISTS_TAC `(QT:(1->num)->(1->num)->A) m` THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN FIRST
       [UNDISCH_TAC `(QT:(1->num)->(1->num)->A) IN
                     ring_carrier(poly_ring (poly_ring k (:1)) (:1))` THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries] THEN
        NO_TAC;
        EXPAND_TAC "QT" THEN ASM_SIMP_TAC[ssjb_qt_frob] THEN NO_TAC;
        ASM_SIMP_TAC[] THEN NO_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier k /\
           ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x} SUBSET
      ring_0 k INSERT ring_1 k INSERT
      {mu | mu IN ring_carrier k /\
            poly_eval k (hasse_poly k) mu = ring_0 (k:A ring)}` MP_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT] THEN X_GEN_TAC `mu:A` THEN
      STRIP_TAC THEN
      ASM_CASES_TAC `mu = ring_0 (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `mu = ring_1 (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `mu:A`] ssjb_legendre_alg) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ssjb_const_ptriv THEN
      ASM_SIMP_TAC[EC_LEGENDRE_NONSINGULAR] THEN
      X_GEN_TAC `m:1->num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `poly_eval k ((QT:(1->num)->(1->num)->A) m) mu =
                    ec_prepsi (ec_legendre k mu) (&(ring_char k)) m`
      (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC(ASSUME `!mu m. mu IN ring_carrier k
          ==> poly_eval k ((QT:(1->num)->(1->num)->A) m) mu =
              ec_prepsi (ec_legendre k mu) (&(ring_char k)) m`) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(SPEC `m:1->num` (ASSUME `!m. ~(m = monomial_1)
          ==> (QT:(1->num)->(1->num)->A) m = ring_0(poly_ring k (:1))`)) THEN
        REWRITE_TAC[ASSUME `~(m:1->num = monomial_1)`] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0]];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` ssjb_alg_inf) THEN
    MP_TAC(ISPEC `k:A ring` HASSE_POLY_ROOTS) THEN
    ASM_REWRITE_TAC[INFINITE] THEN STRIP_TAC THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      FINITE_SUBSET)) THEN
    ASM_REWRITE_TAC[FINITE_INSERT]) in
  let ssjb_hasse_frob = prove
   (`!(k:A ring) m.
       prime(ring_char k)
       ==> ring_pow k (hasse_poly k m) (ring_char k) = hasse_poly k m`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `m = (\v:1. (m:1->num) one)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(m:1->num) one`] SSC_COEFF_HASSE_POLY) THEN
    REWRITE_TAC[coeff] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_ENDOMORPHISM_FROBENIUS) THEN
    REWRITE_TAC[ring_endomorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    SIMP_TAC[]) in
  let ssjb_legendre = prove
   (`!(k:A ring) lam.
       algebraically_closed_field k /\ prime(ring_char k) /\
       ~(ring_char k = 2) /\
       lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k)
       ==> (ec_ptriv(ec_legendre k lam) <=>
            ec_hasse_invariant (ring_char k) (ec_legendre k lam) = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`ring_char(k:A ring)`; `k:A ring`; `lam:A`]
      ssjb_hasse_leg) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `?n. 1 <= n /\ ring_pow k (lam:A) (ring_char k EXP n) = lam` THENL
     [MATCH_MP_TAC ssjb_legendre_alg THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `lam:A`] ssjb_trans) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(?n. 1 <= n /\ ring_pow k (lam:A) (ring_char k EXP n) = lam)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ssjb_frob_alg THEN
    EXISTS_TAC `hasse_poly(k:A ring)` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; SSC_HASSE_POLY;
      ssjb_hasse_frob] THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` HASSE_POLY_ROOTS) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_EVAL_0]) in
  let ssjb_hasse_in = prove
   (`!q (f:A ring) a1 a2 a3 a4 a6.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_hasse_invariant q (f,a1,a2,a3,a4,a6) IN ring_carrier f`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ec_hasse_invariant] THEN
    MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    MATCH_MP_TAC(MESON[POLY_RING_CLAUSES; IN_ELIM_THM]
     `!x. x IN ring_carrier(poly_ring (f:A ring) (:1)) ==> ring_polynomial f x`)
    THEN
    REPEAT(((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
            CONJ_TAC) ORELSE MATCH_MP_TAC RING_POW) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM; RING_ADD; RING_MUL;
                 RING_POW; ec_b2; ec_b4; ec_b6]) in
  let ssjb_iso_hasse = prove
   (`!q (f:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
       field f /\ prime q /\ ring_char f = q /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6)
       ==> (ec_hasse_invariant q (f,b1,b2,b3,b4,b6) = ring_0 f <=>
            ec_hasse_invariant q (f,a1,a2,a3,a4,a6) = ring_0 f)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_isomorphic; IN_EC_COVS] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[EC_HASSE_INVARIANT_COV; FIELD_UNIT] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; FIELD_POW_EQ_0; RING_POW; RING_INV;
                 FIELD_INV_EQ_0; ssjb_hasse_in]) in
  prove
   (`!q (k:A ring) a1 a2 a3 a4 a6.
       algebraically_closed_field k /\ prime q /\ ~(q = 2) /\ ring_char k = q /\
       a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
       a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
       ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
       ==> (ec_ptriv(k,a1,a2,a3,a4,a6) <=>
            ec_hasse_invariant q (k,a1,a2,a3,a4,a6) = ring_0 k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_LEGENDRE_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `lam:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `lam:A`] ssjb_legendre) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_legendre]) THEN REWRITE_TAC[ec_legendre] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`;
       `ring_neg k (ring_add k (ring_1 k) lam):A`; `ring_0 k:A`; `lam:A`;
       `ring_0 k:A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_PTRIV_ISOMORPHIC) THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `ring_0 k:A`;
       `ring_neg k (ring_add k (ring_1 k) lam):A`; `ring_0 k:A`; `lam:A`;
       `ring_0 k:A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ssjb_iso_hasse) THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_1] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* EC_SSJSET_EQ_SS_JSET_HASSE: for an odd prime q and an algebraically       *)
(* closed field k of characteristic q the two descriptions of the            *)
(* supersingular j-invariants agree: ec_ssjset q k (trivial q-torsion in the *)
(* group form, ssjb_ptriv_group) equals ss_jset_hasse q k (Hasse invariant   *)
(* 0), curve by curve by EC_PTORS_TRIVIAL_IFF_HASSE_INVARIANT_ZERO.          *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_EQ_SS_JSET_HASSE =
  let ssjb_ptriv_group = prove
   (`!(f:A ring) a1 a2 a3 a4 a6.
       field f /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
       ==> (ec_ptriv(f,a1,a2,a3,a4,a6) <=>
            !P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (ring_char f) =
                group_id(ec_group(f,a1,a2,a3,a4,a6))
                ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6)))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    ASM_SIMP_TAC[EC_GROUP; ec_ptriv; IN]) in
  prove
   (`!q (k:A ring).
       prime q /\ ~(q = 2) /\ algebraically_closed_field k /\ ring_char k = q
       ==> ec_ssjset q k = ss_jset_hasse q k`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    REWRITE_TAC[ec_ssjset; ss_jset_hasse; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `j:A` THEN AP_TERM_TAC THEN
    REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
    MATCH_MP_TAC(TAUT `(h ==> (x <=> y)) ==> (h ==> x <=> h ==> y)`) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      ssjb_ptriv_group) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EC_PTORS_TRIVIAL_IFF_HASSE_INVARIANT_ZERO THEN
    ASM_REWRITE_TAC[]);;
