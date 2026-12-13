(* ========================================================================= *)
(* Places of X0(N) over j = 0 and j = 1728 (the s0 and s1 hypotheses of      *)
(* X0_FULL_GENUS_GE_FORMULA_OF_PLACES, FLT/modcurve_x0genuslb.ml).           *)
(*                                                                           *)
(* Part U0b: point embeddings of x0_function_field_full complex_ring N       *)
(* into laurent_field complex_ring at points P of the upper half-plane       *)
(* (X0_FULL_POINT_EMBEDDING); at rho the places of the embeddings for g      *)
(* and g ST agree (X0_FULL_POINT_PLACE_GAMMA0; MOEBIUS_ST_RHO: ST fixes      *)
(* rho, with nonzero derivative); the embeddings sg M at a zero P of klein_j *)
(* and their places (X0_J0_PLACE_POINT); FINITE s0 and 3 CARD s0 <= psi +    *)
(* 2 nu3 for the places s0 with 0 < ord(jq) (X0_J0_PLACES_LE).               *)
(*                                                                           *)
(* Part U1: klein_j ii = 1728 (JINV_I_1728); S fixes ii, with nonzero        *)
(* derivative (MOEBIUS_S_I); at ii the places of the point embeddings for    *)
(* g and g S agree (X0_FULL_POINT_PLACE_GAMMA0_S); the embeddings sg M at    *)
(* a point P of the upper half-plane with klein_j P = c (any c) and their    *)
(* places (X0_JC_PLACE_POINT); FINITE s1 and 2 CARD s1 <= psi + nu2 for the  *)
(* places s1 with 0 < ord(jq - 1728) (X0_J1728_PLACES_LE).                   *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/cauchy.ml";;
needs "Library/pocklington.ml";;
needs "100/perfect.ml";;
needs "Library/primitive.ml";;
needs "FLT/modcurve_j0places.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/mf_gamma0counts.ml";;

(* ------------------------------------------------------------------------- *)
(* COMPLEX_TAYLOR_LAURENT_JINV_TRANSCENDENTAL                                *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_TAYLOR_LAURENT_JINV_TRANSCENDENTAL = prove
 (`!P:complex. P IN upper_halfplane
        ==> transcendental_over (complex_ring,laurent_field complex_ring)
              (laurent_const complex_ring) (complex_taylor_laurent klein_j P)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TRANSCENDENTAL_OVER_ALGEBRAICALLY_CLOSED THEN
  REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT;
              IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  CONJ_TAC THENL
   [SIMP_TAC[field_extension; ring_monomorphism; FIELD_COMPLEX_RING;
             LAURENT_FIELD; LAURENT_CONST] THEN
    MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0)`) THEN
    SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
             IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN
   `!n. higher_complex_derivative n (\w. klein_j w - (c:complex)) P = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff complex_ring (&n:int)`) THEN
    SIMP_TAC[COMPLEX_TAYLOR_LAURENT; LAURENT_CONST; FIELD_COMPLEX_RING;
             COMPLEX_RING_CLAUSES; IN_UNIV; INT_POS; NUM_OF_INT_OF_NUM;
             INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL
           [`klein_j`; `\w:complex. (c:complex)`; `upper_halfplane`; `n:num`;
                   `P:complex`] HIGHER_COMPLEX_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J;
                    HOLOMORPHIC_ON_CONST;
                    ETA_AX] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[HIGHER_COMPLEX_DERIVATIVE_CONST] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[higher_complex_derivative; FACT; COMPLEX_DIV_1] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    SIMP_TAC[COMPLEX_DIV_EQ_0; CX_INJ; REAL_OF_NUM_EQ; FACT_NZ] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`\w:complex. klein_j w -
          (c:complex)`; `upper_halfplane`; `P:complex`]
    HOLOMORPHIC_FUN_EQ_0_ON_CONNECTED) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
               HOLOMORPHIC_ON_SUB;
               HOLOMORPHIC_ON_KLEIN_J; HOLOMORPHIC_ON_CONST; ETA_AX] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `\y:complex. y - (c:complex)` CPOLYFUN_JINV_ZERO) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\w:complex. Cx(&1) * w pow 1`; `\w:complex. (c:complex)`]
      CPOLYFUN_SUB) THEN
    REWRITE_TAC[CPOLYFUN_MONOMIAL; CPOLYFUN_CONST; COMPLEX_POW_1;
                COMPLEX_MUL_LID; ETA_AX];
    DISCH_THEN(MP_TAC o SPEC `(c:complex) + Cx(&1)`) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_POINT_EMBEDDING                                                   *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_POINT_EMBEDDING =
  let imfp_tmap = prove
   (`!k l l' (h:A->B) (h':A->C) x x'.
          field_extension (k,l) h /\ transcendental_over (k,l) h x /\
          field_extension (k,l') h' /\ transcendental_over (k,l') h' x'
          ==> ?f. ring_homomorphism
                   (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l')
                   f /\
                  (!c. c IN ring_carrier k ==> f(h c) = h' c) /\
                  f x = x'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      RATFUNC_SUBFIELD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:(((1->num)->A)#((1->num)->A)->bool)->B`
      (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1':B->(((1->num)->A)#((1->num)->A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `x':C`]
      RATFUNC_SUBFIELD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g2:(((1->num)->A)#((1->num)->A)->bool)->C`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism (fraction_ring(poly_ring k (:1)),l')
        (g2:(((1->num)->A)#((1->num)->A)->bool)->C)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`g2:(((1->num)->A)#((1->num)->A)->bool)->C`;
                     `fraction_ring(poly_ring (k:A ring) (:1))`; `l':C ring`;
                     `ring_carrier(subfield_generated l'
                        ((x':C) INSERT IMAGE (h':A->C) (ring_carrier k)))`]
        RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
      ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                   RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    EXISTS_TAC `(g2:(((1->num)->A)#((1->num)->A)->bool)->C) o
                (g1':B->(((1->num)->A)#((1->num)->A)->bool))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN
       `(h:A->B) c =
        (g1:(((1->num)->A)#((1->num)->A)->bool)->B)
         (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
         ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
          (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y}
           (poly_const (k:A ring) c))) =
        ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
        ASM_REWRITE_TAC[POLY_CONST];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `x:B`)) THEN
      SUBGOAL_THEN
       `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
         ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
          (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y}
           (poly_var (k:A ring) one))) =
        ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
        ASM_REWRITE_TAC[POLY_VAR_UNIV];
        ASM_REWRITE_TAC[]]]) in
  let imfp_base = prove
   (`!N (P:complex). P IN upper_halfplane
       ==> ?f. ring_homomorphism
                (subfield_generated (x0_function_field_full complex_ring N)
                  (modular_jq complex_ring INSERT
                   IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring)),
                 laurent_field complex_ring) f /\
               (!c. c IN ring_carrier complex_ring
                    ==> f(laurent_const complex_ring c) =
                        laurent_const complex_ring c) /\
               f(modular_jq complex_ring) = complex_taylor_laurent klein_j P`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC imfp_tmap THEN
    ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT_JINV_TRANSCENDENTAL;
        X0_FULL_JQ_TRANSCENDENTAL; FIELD_COMPLEX_RING;
                 X0_FULL_FIELD_EXTENSION] THEN
    SIMP_TAC[field_extension; ring_monomorphism; FIELD_COMPLEX_RING;
             LAURENT_FIELD; LAURENT_CONST] THEN
    MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0)`) THEN
    SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV])
        in
  let imfp_tsum = prove
   (`!(f:num->complex->complex) (s:num->bool) (P:complex).
       FINITE s /\ P IN upper_halfplane /\
           (!k. k IN s ==> f k holomorphic_on upper_halfplane)
       ==> complex_taylor_laurent (\z. vsum s (\k. f k z)) P =
           ring_sum (laurent_field complex_ring) s
             (\k. complex_taylor_laurent (f k) P)`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES; RING_SUM_CLAUSES; COMPLEX_VEC_0;
                  COMPLEX_TAYLOR_LAURENT_CONST] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `s:num->bool`] THEN STRIP_TAC THEN
    X_GEN_TAC `P:complex` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT
        STRIP_TAC THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; RING_SUM_CLAUSES; COMPLEX_TAYLOR_LAURENT] THEN
    MP_TAC(ISPECL [`(f:num->complex->complex) k`;
                   `\z. vsum s (\k. (f:num->complex->complex) k z)`;
                   `upper_halfplane`; `P:complex`] COMPLEX_TAYLOR_LAURENT_ADD)
                   THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_VSUM; ETA_AX]) in
  let imfp_tpow = prove
   (`!(f:complex->complex) (P:complex) n.
       f holomorphic_on upper_halfplane /\ P IN upper_halfplane
       ==> complex_taylor_laurent (\z. f z pow n) P =
           ring_pow (laurent_field complex_ring) (complex_taylor_laurent f P)
               n`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    STRIP_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[complex_pow; ring_pow; COMPLEX_TAYLOR_LAURENT_CONST] THENL
     [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o CONJUNCT1) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES];
      MP_TAC(ISPECL [`f:complex->complex`; `\z. (f:complex->complex) z pow n`;
                     `upper_halfplane`; `P:complex`]
                     COMPLEX_TAYLOR_LAURENT_MUL) THEN
      ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_POW; ETA_AX]]) in
  let imfp_hol1 = prove
   (`!N k. (\z. vsum (0..N * CARD(hnf_prim N))
                 (\i. modular_polynomial N k i * klein_j z pow i))
                     holomorphic_on
                     upper_halfplane`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J]) in
  let imfp_hol3 = prove
   (`!N k (g:complex->complex). g holomorphic_on upper_halfplane
       ==> (\z. vsum (0..N * CARD(hnf_prim N))
                 (\i. modular_polynomial N k i * klein_j z pow i) *
                g z pow k) holomorphic_on upper_halfplane`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[imfp_hol1] THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    ASM_REWRITE_TAC[ETA_AX]) in
  let imfp_hol2 = prove
   (`!N (g:complex->complex). g holomorphic_on upper_halfplane
       ==> (\z. vsum (0..CARD(hnf_prim N))
                 (\k. vsum (0..N * CARD(hnf_prim N))
                       (\i. modular_polynomial N k i * klein_j z pow i) *
                      g z pow k)) holomorphic_on upper_halfplane`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; imfp_hol3]) in
  let imfp_troot = prove
   (`!N (P:complex) (g:complex->complex).
       P IN upper_halfplane /\ g holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane
            ==> vsum (0..CARD(hnf_prim N))
                 (\k. vsum (0..N * CARD(hnf_prim N))
                       (\i. modular_polynomial N k i * klein_j z pow i) *
                      g z pow k) = Cx(&0))
       ==> ring_sum (laurent_field complex_ring) (0..CARD(hnf_prim N))
            (\k. ring_mul (laurent_field complex_ring)
                  (ring_sum (laurent_field complex_ring) (0..N * CARD(hnf_prim
                      N))
                    (\i. ring_mul (laurent_field complex_ring)
                          (laurent_const complex_ring
                           (modular_polynomial N k i)
                              )
                          (ring_pow (laurent_field complex_ring)
                             (complex_taylor_laurent klein_j P) i)))
                  (ring_pow (laurent_field complex_ring)
                     (complex_taylor_laurent g P) k)) =
           ring_0 (laurent_field complex_ring)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `complex_taylor_laurent
       (\z. vsum (0..CARD(hnf_prim N))
             (\k. vsum (0..N * CARD(hnf_prim N))
                   (\i. modular_polynomial N k i * klein_j z pow i) *
                  (g:complex->complex) z pow k)) P =
      complex_taylor_laurent (\z. Cx(&0)) P`
    MP_TAC THENL
     [REWRITE_TAC[complex_taylor_laurent] THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_CONST; imfp_hol2];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_TAYLOR_LAURENT_CONST] THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`\k z. vsum (0..N * CARD(hnf_prim N))
              (\i. modular_polynomial N k i * klein_j z pow i) *
             (g:complex->complex) z pow k`;
      `0..CARD(hnf_prim N)`; `P:complex`] imfp_tsum) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; imfp_hol3] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\z. vsum (0..N * CARD(hnf_prim N))
            (\i. modular_polynomial N k i * klein_j z pow i)`;
      `\z. (g:complex->complex) z pow k`; `upper_halfplane`; `P:complex`]
     COMPLEX_TAYLOR_LAURENT_MUL) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; imfp_hol1; HOLOMORPHIC_ON_POW; ETA_AX]
    THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[imfp_tpow] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `!i. (\z. modular_polynomial N k i * klein_j z pow i) holomorphic_on
         upper_halfplane`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN MATCH_MP_TAC HOLOMORPHIC_ON_POW
          THEN
      REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_KLEIN_J];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\i z. modular_polynomial N k i * klein_j z pow i`;
      `0..N * CARD(hnf_prim N)`; `P:complex`] imfp_tsum) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\z:complex. modular_polynomial N k i`; `\z. klein_j z pow
      i`; `upper_halfplane`;
      `P:complex`] COMPLEX_TAYLOR_LAURENT_MUL) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_POW;
                 HOLOMORPHIC_ON_CONST;
                 HOLOMORPHIC_ON_KLEIN_J; ETA_AX; imfp_tpow;
                 COMPLEX_TAYLOR_LAURENT_CONST]) in
  let imfp_mpdeg = prove
   (`!(h:A->B) k l x q.
          field_extension (k,l) h /\ algebraic_over (k,l) h x /\
          q IN ring_carrier(poly_ring k (:1)) /\ monic k q /\
          poly_deg k q <= poly_deg k (minimal_polynomial (k,l) h x) /\
          poly_extend (k,l) h (\v. x) q = ring_0 l
          ==> minimal_polynomial (k,l) h x = q`,
    (* Library/fieldtheory.ml *)
    ACCEPT_TAC MINIMAL_POLYNOMIAL_UNIQUE_DEG) in
  let imfp_ext_gl = `!(k:A ring) (l:B ring) (l':C ring) (f:A->B) (g:A->C)
        (a:num->A)
      (x:B) (b:C) (N:num).
     field_extension(k,l) f /\ algebraic_over(k,l) f x /\
     N <= poly_deg k (minimal_polynomial(k,l) f x) /\
     (!i. a i IN ring_carrier k) /\ a N = ring_1 k /\
     ring_sum l (0..N) (\i. ring_mul l (f(a i)) (ring_pow l x i)) = ring_0 l /\
     ring_homomorphism(k,l') g /\ b IN ring_carrier l' /\
     ring_sum l' (0..N) (\i. ring_mul l' (g(a i)) (ring_pow l' b i)) = ring_0 l'
     ==> ?h. ring_homomorphism
               (subring_generated l (x INSERT IMAGE f (ring_carrier k)), l') h
                   /\
             (!y. y IN ring_carrier k ==> h(f y) = g y) /\ h x = b` in
  let imfp_ext_root = prove(imfp_ext_gl,
   REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_OVER_IN_CARRIER) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10]; ALL_TAC] THEN
    ABBREV_TAC `p = ring_sum (poly_ring k (:1)) {t:num | t < N + 1}
       (\t. ring_mul (poly_ring k (:1)) (poly_const k ((a:num->A) t))
              (ring_pow (poly_ring k (:1)) (poly_var k one) t))` THEN
    SUBGOAL_THEN `!j:num. coeff j (p:(1->num)->A) =
                   if j < N + 1 then a j else ring_0 k` ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "p" THEN MATCH_MP_TAC COEFF_RING_SUM_MONOMIALS
         THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` ASSUME_TAC
    THENL [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg k (p:(1->num)->A) = N` ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
      ASM_REWRITE_TAC[ARITH_RULE `(N:num) < N + 1`] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
        UNDISCH_TAC `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))` THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM];
        ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      DISCH_THEN(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `minimal_polynomial(k,l) (f:A->B) x = p` ASSUME_TAC THENL
     [MATCH_MP_TAC imfp_mpdeg THEN
      ASM_REWRITE_TAC[monic; ARITH_RULE `(N:num) < N + 1`] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `f:A->B`; `(\v:1. (x:B))`;
        `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sum l (0..N) (\i. ring_mul l ((f:A->B)(a i))
                    (ring_pow l (x:B) i))` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(i:num) <= N ==> i < N + 1`];
      ALL_TAC] THEN
    MATCH_MP_TAC SIMPLE_ALGEBRAIC_EXTEND_HOMOMORPHISM_ROOT THEN
    ASM_REWRITE_TAC[poly_eval] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `g:A->C`; `(\v:1. (b:C))`;
      `p:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `g:A->C`; `(\v:1. (b:C))`;
      `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum l' (0..N) (\i. ring_mul l' ((g:A->C)(a i))
                  (ring_pow l' (b:C) i))` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `(i:num) <= N ==> i < N + 1`]) in
  let imfp_coefhom = prove
   (`!(N:num) (f:(((1->num)->complex)#((1->num)->complex)->bool)->
               (((1->num)->complex)#((1->num)->complex)->bool)) t (k:num).
       ring_homomorphism
         (subfield_generated (x0_function_field_full complex_ring N)
           (modular_jq complex_ring INSERT
            IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
          laurent_field complex_ring) f /\
       (!c. c IN ring_carrier complex_ring
            ==> f(laurent_const complex_ring c) = laurent_const complex_ring c)
                /\
       f(modular_jq complex_ring) = t
       ==> f(ring_sum (laurent_field complex_ring) (0..N * CARD(hnf_prim N))
              (\s:num. ring_mul (laurent_field complex_ring)
                 (laurent_const complex_ring (modular_polynomial N k s))
                 (ring_pow (laurent_field complex_ring)
                    (modular_jq complex_ring) s))) =
           ring_sum (laurent_field complex_ring) (0..N * CARD(hnf_prim N))
              (\s:num. ring_mul (laurent_field complex_ring)
                 (laurent_const complex_ring (modular_polynomial N k s))
                 (ring_pow (laurent_field complex_ring) t s))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `K0 = subfield_generated (x0_function_field_full complex_ring N)
           (modular_jq complex_ring INSERT
            IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`
                THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier K0 /\
                  (!c. laurent_const complex_ring c IN ring_carrier K0)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "K0" THEN CONJ_TAC THEN TRY GEN_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      REWRITE_TAC[X0F_S0_SUB; IN_INSERT; IN_IMAGE] THEN
      MESON_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s:num. ring_mul (laurent_field complex_ring)
         (laurent_const complex_ring (modular_polynomial N k s))
         (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) s) =
       ring_mul K0 (laurent_const complex_ring (modular_polynomial N k s))
         (ring_pow K0 (modular_jq complex_ring) s) /\
       ring_mul K0 (laurent_const complex_ring (modular_polynomial N k s))
         (ring_pow K0 (modular_jq complex_ring) s) IN ring_carrier K0`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THENL
       [EXPAND_TAC "K0" THEN
        REWRITE_TAC(x0_function_field_full :: RING_POW_SUBFIELD_GENERATED ::
                    x0f_sgops_thl);
        ASM_SIMP_TAC[RING_MUL; RING_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier K0 SUBSET
      ring_carrier (x0_function_field_full complex_ring N)`
    ASSUME_TAC THENL
     [EXPAND_TAC "K0" THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`laurent_field complex_ring`;
      `IMAGE (laurent_const complex_ring) (ring_carrier complex_ring) UNION
       {x | ?d. ~(d = 0) /\ d divides N /\
            x = laurent_qexpand complex_ring d (modular_jq complex_ring)}`;
      `0..N * CARD(hnf_prim N)`;
      `\s:num. ring_mul K0 (laurent_const complex_ring (modular_polynomial N k
          s))
         (ring_pow K0 (modular_jq complex_ring) s)`]
      RING_SUM_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[FINITE_NUMSEG; GSYM x0_function_field_full] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[SUBSET]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`x0_function_field_full complex_ring N`;
      `modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)`;
      `0..N * CARD(hnf_prim N)`;
      `\s:num. ring_mul K0 (laurent_const complex_ring (modular_polynomial N k
          s))
         (ring_pow K0 (modular_jq complex_ring) s)`]
      RING_SUM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun hom ->
       ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM hom; FINITE_NUMSEG;
         RING_MUL; RING_POW; o_THM; MATCH_MP RING_HOMOMORPHISM_MUL hom;
         MATCH_MP RING_HOMOMORPHISM_POW hom; COMPLEX_RING_CLAUSES; IN_UNIV])
             THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(fun hom ->
       ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL hom;
         MATCH_MP RING_HOMOMORPHISM_POW hom; RING_POW; COMPLEX_RING_CLAUSES;
         IN_UNIV])) in
  prove
   (`!(N:num) (P:complex) (g:complex->complex).
       ~(N = 0) /\ P IN upper_halfplane /\ g holomorphic_on upper_halfplane /\
       (!z. z IN upper_halfplane
            ==> vsum (0..CARD(hnf_prim N))
                 (\k. vsum (0..N * CARD(hnf_prim N))
                       (\i. modular_polynomial N k i * klein_j z pow i) *
                      g z pow k) = Cx(&0))
       ==> ?emb. ring_homomorphism(x0_function_field_full complex_ring N,
                                   laurent_field complex_ring) emb /\
                 (!c. c IN ring_carrier complex_ring
                      ==> emb(laurent_const complex_ring c) =
                          laurent_const complex_ring c) /\
                 emb(modular_jq complex_ring) =
                     complex_taylor_laurent klein_j P /\
                 emb(laurent_qexpand complex_ring N (modular_jq complex_ring))
                     =
                 complex_taylor_laurent g P`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `P:complex`] imfp_base) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(((1->num)->complex)#((1->num)->complex)->bool)
        ->
               (((1->num)->complex)#((1->num)->complex)->bool)`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier(
        subfield_generated (x0_function_field_full complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))) /\
                  (!c. laurent_const complex_ring c IN ring_carrier(
        subfield_generated (x0_function_field_full complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN TRY GEN_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      REWRITE_TAC[X0F_S0_SUB; IN_INSERT; IN_IMAGE] THEN
      MESON_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0_FULL_FINITE_OVER_JQ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    MP_TAC(SPECL [`N:num`; `N:num`] X0F_ALG_GEN) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand complex_ring N (modular_jq complex_ring) IN
      ring_carrier(x0_function_field_full complex_ring N)`
    ASSUME_TAC THENL
     [MP_TAC(SPEC `N:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `subfield_generated (x0_function_field_full complex_ring N)
       (laurent_qexpand complex_ring N (modular_jq complex_ring) INSERT
        IMAGE I (ring_carrier (subfield_generated
         (x0_function_field_full complex_ring N)
         (modular_jq complex_ring INSERT
          IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))))) =
      x0_function_field_full complex_ring N`
    ASSUME_TAC THENL
     [MP_TAC(MATCH_MP X0_FULL_JN_GENERATES (ASSUME `~(N = 0)`)) THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] THEN
        GEN_REWRITE_TAC RAND_CONV [th] THEN ASSUME_TAC(SYM th)) THEN
      MATCH_MP_TAC IMFR_GEN_EQ THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[IMAGE_I] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`x0_function_field_full complex_ring N`;
          `modular_jq complex_ring INSERT
           IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)`]
          SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
        MP_TAC(SPEC `N:num` X0F_S0_SUB) THEN SET_TAC[];
        ASM_REWRITE_TAC[INSERT_SUBSET; RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD(hnf_prim N) <= poly_deg (subfield_generated
        (x0_function_field_full complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
       (minimal_polynomial (subfield_generated (x0_function_field_full
           complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
             x0_function_field_full complex_ring N) (I:(((1->num)->complex)#
                 ((1->
             num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->
             bool)) (laurent_qexpand complex_ring N (modular_jq complex_ring)))`
             ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
         num)->complex)#((1->num)->complex)->bool)`; `subfield_generated
         (x0_function_field_full complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
             `x0_function_field_full complex_ring N`; `laurent_qexpand
             complex_ring N (modular_jq complex_ring)`] EXTENSION_DEGREE_SIMPLE)
             THEN
      MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
          num)->complex)#((1->num)->complex)->bool)`; `subfield_generated
          (x0_function_field_full complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
             `x0_function_field_full complex_ring N`; `laurent_qexpand
             complex_ring N (modular_jq complex_ring)`]
        SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[X0_FULL_DEGREE_EQ; CARD_HNF_PRIM] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated (x0_function_field_full complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
             `x0_function_field_full complex_ring N`; `laurent_field
             complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)->bool)->
      (((1->num)->complex)#((1->num)->complex)->bool)`;
      `f:(((1->num)->complex)#((1->num)->complex)->bool)->
      (((1->num)->complex)#((1->num)->complex)->bool)`; `\i:num. ring_sum
          (laurent_field
          complex_ring) (0..N * CARD(hnf_prim N))
        (\s:num. ring_mul (laurent_field complex_ring)
           (laurent_const complex_ring (modular_polynomial N i s))
           (ring_pow (laurent_field complex_ring) (modular_jq complex_ring) s))
               `;
               `laurent_qexpand complex_ring N (modular_jq complex_ring)`;
               `complex_taylor_laurent (g:complex->complex) P`;
            `CARD(hnf_prim N)`]
      imfp_ext_root) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[I_THM] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[X0F_COEF_K];
        REWRITE_TAC(x0_function_field_full :: x0f_sgops_thl) THEN
        ASM_SIMP_TAC[X0F_LEAD];
        ASM_SIMP_TAC[X0F_ROOT_L; DIVIDES_REFL];
        REWRITE_TAC[COMPLEX_TAYLOR_LAURENT];
        MP_TAC(SPECL [`N:num`; `P:complex`; `g:complex->complex`] imfp_troot)
            THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC imfp_coefhom THEN REWRITE_TAC[ETA_AX] THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->
      (((1->num)->complex)#((1->num)->complex)->bool)`; `subfield_generated
          (x0_function_field_full complex_ring N)
        (modular_jq complex_ring INSERT
         IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
             `x0_function_field_full complex_ring N`; `laurent_qexpand
             complex_ring N (modular_jq complex_ring)`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[I_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `emb:(((1->num)->complex)#((1->num)->complex)->
          bool)->
      (((1->num)->complex)#((1->num)->complex)->bool)`
      STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `emb:(((1->num)->complex)#((1->num)->complex)->bool)->
      (((1->num)->complex)#((1->num)->complex)->bool)` THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* MOEBIUS_ST_RHO                                                            *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_ST_RHO = prove
 (`(--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2) IN upper_halfplane /\
   fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t)
       ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)) =
   (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2) /\
   ~(complex_derivative
     (fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t))
       ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)) = Cx(&0))`,
  ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
  SUBGOAL_THEN `Cx(sqrt(&3)) pow 2 = Cx(&3)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_POW] THEN SIMP_TAC[SQRT_POW_2; REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `rho pow 2 + rho + Cx(&1) = Cx(&0)` ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    UNDISCH_TAC `Cx(sqrt(&3)) pow 2 = Cx(&3)` THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho:complex) IN upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_DIV_CX; IM_ADD; IM_NEG; IM_CX;
                IM_MUL_II; RE_CX] THEN
    MP_TAC(SPEC `&3:real` SQRT_POS_LT) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[] THEN
    MP_TAC(SPECL [`sl2_s`; `sl2_t`; `rho:complex`] FRACTIONAL_LINEAR_MUL_POS)
    THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[SL2Z_DET_POS; MAT2_S_IN_SL2Z; MAT2_T_IN_SL2Z;
                    INT_LT_REFL];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_S; FRACTIONAL_LINEAR_T] THEN
    UNDISCH_TAC `rho pow 2 + rho + Cx(&1) = Cx(&0)` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
  `~(automorphy_factor (ring_matrix_mul integer_ring sl2_s sl2_t) rho =
     Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[JFAC_NONZERO_UHP; SL2Z_DET_POS; MAT2_ST_IN_SL2Z];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring
      (ring_matrix_mul integer_ring sl2_s sl2_t) = &1` SUBST1_TAC THENL
   [MP_TAC MAT2_ST_IN_SL2Z THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[int_of_num_th] THEN
  UNDISCH_TAC
  `~(automorphy_factor (ring_matrix_mul integer_ring sl2_s sl2_t) rho =
     Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* COMPLEX_TAYLOR_LAURENT_EQ                                                 *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_TAYLOR_LAURENT_EQ = prove
 (`!(f:complex->complex) (g:complex->complex) (s:complex->bool) (z:complex).
     open s /\ z IN s /\ f holomorphic_on s /\ (!w. w IN s ==> f w = g w)
     ==> complex_taylor_laurent f z = complex_taylor_laurent g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_taylor_laurent] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  EXISTS_TAC `s:complex->bool` THEN ASM_MESON_TAC[HOLOMORPHIC_TRANSFORM]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_POINT_ORD_COMPOSE                                                 *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_POINT_ORD_COMPOSE =
  let imfp_hom_nz = prove
   (`!(k:A ring) (l:B ring) f x.
       field k /\ field l /\ ring_homomorphism (k,l) f /\
       x IN ring_carrier k /\ ~(x = ring_0 k) ==> ~(f x = ring_0 l)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->B)(ring_mul k x (ring_inv k x)) = ring_1 l` MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL]) in
  let imfp_tz = prove
   (`!(a:complex->complex) (P:complex).
       a analytic_on {P} /\ eventually (\w. a w = Cx(&0)) (at P)
       ==> complex_taylor_laurent a P = ring_0(laurent_field complex_ring)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:complex->complex) continuous at P` ASSUME_TAC THENL
     [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC ANALYTIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `{P:complex}` THEN ASM_REWRITE_TAC[IN_SING];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:complex->complex) P = Cx(&0)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPEC `at (P:complex)` LIM_UNIQUE) THEN
      EXISTS_TAC `a:complex->complex` THEN REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
      ASM_REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
      MATCH_MP_TAC LIM_EVENTUALLY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [analytic_on]) THEN
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `eventually (\w. (a:complex->complex) w = Cx(&0)) (at P)` THEN
    REWRITE_TAC[EVENTUALLY_AT] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!i. higher_complex_derivative i (a:complex->complex) P =
          higher_complex_derivative i (\w:complex. Cx(&0)) P`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MATCH_MP_TAC HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `ball(P:complex,min r d)` THEN
      ASM_REWRITE_TAC[OPEN_BALL; CENTRE_IN_BALL; REAL_LT_MIN;
                      HOLOMORPHIC_ON_CONST] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
        EXISTS_TAC `ball(P:complex,r)` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
        X_GEN_TAC `w:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
        STRIP_TAC THEN ASM_CASES_TAC `w:complex = P` THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_MESON_TAC[DIST_SYM; DIST_NZ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_taylor_laurent a P =
      complex_taylor_laurent (\w:complex. Cx(&0)) P`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[complex_taylor_laurent]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_TAYLOR_LAURENT_CONST] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
      (CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING))) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES]) in
  let imfp_aocomp = prove
   (`!(f:complex->complex) (h:complex->complex) (P:complex).
       f analytic_on {P} /\ ~(eventually (\w. f w = Cx(&0)) (at P)) /\
       h analytic_on {P} /\ h P = P /\ ~(complex_derivative h P = Cx(&0))
       ==> (f o h) analytic_on {P} /\
           ~(eventually (\w. (f o h) w = Cx(&0)) (at P)) /\
           analytic_order (f o h) P = analytic_order f P`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `((f:complex->complex) o (h:complex->complex)) analytic_on {P}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ANALYTIC_ON_COMPOSE THEN ASM_REWRITE_TAC[IMAGE_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:complex->complex`; `h:complex->complex`; `P:complex`;
                   `&(analytic_order (f:complex->complex) P):int`]
      HAS_MEROMORPHIC_ORDER_COMPOSE) THEN
    ASM_SIMP_TAC[HAS_MEROMORPHIC_ORDER_ANALYTIC] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~(eventually (\w. ((f:complex->complex) o (h:complex->complex)) w =
                        Cx(&0)) (at P))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP HAS_MEROMORPHIC_ORDER_EVENTUALLY_NONZERO)
          THEN
      UNDISCH_TAC
       `eventually (\w. ((f:complex->complex) o (h:complex->complex)) w =
                        Cx(&0)) (at P)` THEN
      REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND; TAUT `p /\ ~p <=> F`] THEN
      REWRITE_TAC[EVENTUALLY_FALSE; TRIVIAL_LIMIT_AT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC HAS_MEROMORPHIC_ORDER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`(f:complex->complex) o (h:complex->complex)`;
                          `P:complex`] THEN
    ASM_SIMP_TAC[HAS_MEROMORPHIC_ORDER_ANALYTIC]) in
  let imfp_rn1 = prove
   (`!r:A ring u v. u IN ring_carrier r /\ v IN ring_carrier r
       ==> ring_mul r (ring_neg r (ring_1 r)) (ring_mul r u v) =
           ring_mul r (ring_neg r u) v`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let imfp_ra1 = prove
   (`!r:A ring u v p q.
       u IN ring_carrier r /\ v IN ring_carrier r /\
       p IN ring_carrier r /\ q IN ring_carrier r
       ==> ring_add r (ring_mul r (ring_mul r u p) q)
                      (ring_mul r (ring_mul r v q) p) =
           ring_mul r (ring_add r u v) (ring_mul r p q)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let imfp_rm1 = prove
   (`!r:A ring u v p q.
       u IN ring_carrier r /\ v IN ring_carrier r /\
       p IN ring_carrier r /\ q IN ring_carrier r
       ==> ring_mul r (ring_mul r u p) (ring_mul r v q) =
           ring_mul r (ring_mul r u v) (ring_mul r p q)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let imfp_quot = prove
   (`!(n:num) (s1:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
       complex)#((1->num)->complex)->bool)) (s2:(((1->num)->complex)#((1->num)->
       complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))
       (h:complex->complex) (U:complex->bool)
      (P:complex) (fq:complex->complex) (fn:complex->complex).
     ~(n = 0) /\ open U /\ P IN U /\ h holomorphic_on U /\ IMAGE h U SUBSET U /\
     fq holomorphic_on U /\ fn holomorphic_on U /\
     ring_homomorphism(x0_function_field_full complex_ring n,laurent_field
         complex_ring) s1 /\ ring_homomorphism(x0_function_field_full
             complex_ring
         n,laurent_field complex_ring) s2 /\
     (!c. c IN ring_carrier complex_ring
          ==> s1 (laurent_const complex_ring c) = laurent_const complex_ring c
              /\
              s2 (laurent_const complex_ring c) = laurent_const complex_ring c)
                  /\
     s1 (modular_jq complex_ring) = complex_taylor_laurent fq P /\
     s2 (modular_jq complex_ring) = complex_taylor_laurent (fq o h) P /\
     s1 (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
     complex_taylor_laurent fn P /\
     s2 (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
     complex_taylor_laurent (fn o h) P
     ==> !y. y IN ring_carrier(x0_function_field_full complex_ring n)
             ==> ?a b. a holomorphic_on U /\ b holomorphic_on U /\
                       ~(complex_taylor_laurent b P = ring_0(laurent_field
                           complex_ring)) /\
                       complex_taylor_laurent a P =
                       ring_mul (laurent_field complex_ring) (s1 y)
                           (complex_taylor_laurent b P) /\
                       complex_taylor_laurent (a o h) P =
                       ring_mul (laurent_field complex_ring) (s2 y)
                           (complex_taylor_laurent (b o h) P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
     [SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:(((1->num)->complex)#((1->num)->complex)->bool). y IN
         ring_carrier(x0_function_field_full complex_ring n) /\ ~(y =
         ring_0(x0_function_field_full complex_ring n))
             ==> ~(s1 y = ring_0(laurent_field complex_ring)) /\ ~(s2 y =
                 ring_0(laurent_field complex_ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`x0_function_field_full complex_ring n`; `laurent_field
         complex_ring`; `s1:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`]
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      MP_TAC(ISPECL [`x0_function_field_full complex_ring n`; `laurent_field
          complex_ring`; `s2:(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool)`]
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL] THEN
      REWRITE_TAC[RING_MONOMORPHISM; ring_kernel; EXTENSION; IN_ELIM_THM;
                  IN_SING] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:(((1->num)->complex)#((1->num)->complex)->bool). y IN
         ring_carrier(x0_function_field_full complex_ring n) /\ ~(y =
         ring_0(x0_function_field_full complex_ring n))
             ==> s1(ring_inv (x0_function_field_full complex_ring n) y) =
                 ring_inv
                 (laurent_field complex_ring) (s1 y) /\
                 s2(ring_inv (x0_function_field_full complex_ring n) y) =
                     ring_inv
                     (laurent_field complex_ring) (s2 y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:complex->complex. a holomorphic_on U ==> (a o h)
        holomorphic_on U`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `U:complex->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f g:complex->complex.
        f holomorphic_on U /\ g holomorphic_on U
        ==> complex_taylor_laurent (\w. f w + g w) P =
            ring_add (laurent_field complex_ring) (complex_taylor_laurent f P)
                (complex_taylor_laurent g P) /\
            complex_taylor_laurent (\w. f w * g w) P =
            ring_mul (laurent_field complex_ring) (complex_taylor_laurent f P)
                (complex_taylor_laurent g P)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_ADD;
        MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_MUL] THEN
      EXISTS_TAC `U:complex->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `complex_taylor_laurent (\w:complex. Cx(&0)) P =
        ring_0(laurent_field complex_ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC imfp_tz THEN REWRITE_TAC[ANALYTIC_ON_CONST; EVENTUALLY_TRUE];
      ALL_TAC] THEN
    SUBGOAL_THEN `complex_taylor_laurent (\w:complex. Cx(&1)) P =
        ring_1(laurent_field complex_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLEX_TAYLOR_LAURENT_CONST] THEN
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST_1) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const complex_ring (--Cx(&1)) = ring_neg (laurent_field
         complex_ring) (ring_1(laurent_field complex_ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `laurent_field complex_ring`;
         `laurent_const
         complex_ring`]
        RING_HOMOMORPHISM_NEG) THEN
      SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 complex_ring`) THEN
      SIMP_TAC[RING_1; LAURENT_CONST_1; FIELD_COMPLEX_RING] THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `!c:complex. (\w:complex. c) o (h:complex->complex) = (\w. c)`
    ASSUME_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:(((1->num)->complex)#((1->num)->complex)->bool). x IN
         ring_carrier(x0_function_field_full complex_ring n) /\ y IN
         ring_carrier(x0_function_field_full complex_ring n)
               ==> ring_add (x0_function_field_full complex_ring n) x y IN
                   ring_carrier(x0_function_field_full complex_ring n) /\
                   ring_mul (x0_function_field_full complex_ring n) x y IN
                       ring_carrier(x0_function_field_full complex_ring n) /\
                   ring_neg (x0_function_field_full complex_ring n) x IN
                       ring_carrier(x0_function_field_full complex_ring n) /\
                   ring_inv (x0_function_field_full complex_ring n) x IN
                       ring_carrier(x0_function_field_full complex_ring n) /\
                   x IN ring_carrier(laurent_field complex_ring)`
    ASSUME_TAC THENL
     [SIMP_TAC[RING_ADD; RING_MUL; RING_NEG; RING_INV] THEN
      ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:(((1->num)->complex)#((1->num)->complex)->bool). x IN
         ring_carrier(x0_function_field_full complex_ring n) /\ ~(x =
         ring_0(laurent_field complex_ring))
               ==> ring_inv (x0_function_field_full complex_ring n) x = ring_inv
                   (laurent_field complex_ring) x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN UNDISCH_TAC `(x:(((1->num)->complex)#((1->num)->
         complex)->bool)) IN ring_carrier(x0_function_field_full complex_ring n)
             `
         THEN
      UNDISCH_TAC `field(x0_function_field_full complex_ring n)` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP X0_FULL_JN_GENERATES th]) THEN
      REPEAT DISCH_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_0(x0_function_field_full complex_ring n) = ring_0(laurent_field
         complex_ring) /\ ring_1(x0_function_field_full complex_ring n) =
         ring_1(laurent_field complex_ring) /\
      ring_neg(x0_function_field_full complex_ring n) = ring_neg(laurent_field
          complex_ring) /\ ring_add(x0_function_field_full complex_ring n) =
          ring_add(laurent_field complex_ring) /\
      ring_mul(x0_function_field_full complex_ring n) = ring_mul(laurent_field
          complex_ring)`
    (LABEL_TAC "OPS") THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP X0_FULL_JN_GENERATES th]) THEN
      REWRITE_TAC[SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0(laurent_field complex_ring) IN
        ring_carrier(x0_function_field_full complex_ring n) /\
        ring_1(laurent_field complex_ring) IN
            ring_carrier(x0_function_field_full
        complex_ring n)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "OPS" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
        THEN
    USE_THEN "OPS" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM]) THEN
    ABBREV_TAC `S = {y | y IN ring_carrier(x0_function_field_full complex_ring
        n)
        /\
     ?a b. a holomorphic_on U /\ b holomorphic_on U /\
     ~(complex_taylor_laurent b P = ring_0(laurent_field complex_ring)) /\
     complex_taylor_laurent a P = ring_mul (laurent_field complex_ring) (s1 y)
         (complex_taylor_laurent b P) /\
     complex_taylor_laurent (a o h) P =
     ring_mul (laurent_field complex_ring) (s2 y) (complex_taylor_laurent (b o
         h)
         P)}` THEN
    SUBGOAL_THEN `ring_carrier(x0_function_field_full complex_ring n) SUBSET S`
        MP_TAC THENL
     [ALL_TAC; EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
         MESON_TAC[]] THEN
    SUBGOAL_THEN `ring_0(laurent_field complex_ring) IN S /\
        ring_1(laurent_field
        complex_ring) IN S` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_0; RING_1] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`\w:complex. Cx(&0)`; `\w:complex. Cx(&1)`];
        MAP_EVERY EXISTS_TAC [`\w:complex. Cx(&1)`; `\w:complex. Cx(&1)`]] THEN
      ASM_REWRITE_TAC[o_DEF; HOLOMORPHIC_ON_CONST] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:(((1->num)->complex)#((1->num)->complex)->bool). x IN S ==>
        ring_neg (laurent_field complex_ring) x IN S` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:(((1->num)
         ->
         complex)#((1->num)->complex)->bool)` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex->complex`
        (X_CHOOSE_THEN `b:complex->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`\w:complex. --Cx(&1) * (a:complex->complex) w`;
                            `b:complex->complex`] THEN
      SUBGOAL_THEN `(\w:complex. --Cx(&1) * (a:complex->complex) w) o
                    (h:complex->complex) = (\w. --Cx(&1) * (a o h) w)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      SUBGOAL_THEN `((a:complex->complex) o (h:complex->complex))
                    holomorphic_on U` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]
                        THEN
      SUBGOAL_THEN `(s1:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
          num)->complex)#((1->num)->complex)->bool)) x IN
          ring_carrier(laurent_field complex_ring) /\
                    (s2:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                        num)->complex)#((1->num)->complex)->bool)) x IN
                        ring_carrier(laurent_field complex_ring)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
                   COMPLEX_TAYLOR_LAURENT_CONST; ETA_AX] THEN
      ASM_SIMP_TAC[imfp_rn1; COMPLEX_TAYLOR_LAURENT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:(((1->num)->complex)#((1->num)->complex)->bool). x IN S /\ y IN S
               ==> ring_add (laurent_field complex_ring) x y IN S /\ ring_mul
                   (laurent_field complex_ring) x y IN S`
    ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:(((1->num)->complex)#((1->num)->complex)->bool)`;
          `y:(((1->num)->complex)#((1->num)->complex)->bool)`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a1:complex->complex`
         (X_CHOOSE_THEN `b1:complex->complex` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a2:complex->complex`
         (X_CHOOSE_THEN `b2:complex->complex` STRIP_ASSUME_TAC)))) THEN
      SUBGOAL_THEN `ring_add (laurent_field complex_ring) x y IN
          ring_carrier(x0_function_field_full complex_ring n) /\
                    ring_mul (laurent_field complex_ring) x y IN
                        ring_carrier(x0_function_field_full complex_ring n)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN `(s1:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
          num)->complex)#((1->num)->complex)->bool)) x IN
          ring_carrier(laurent_field complex_ring) /\
                    (s1:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                        num)->complex)#((1->num)->complex)->bool)) y IN
                        ring_carrier(laurent_field complex_ring) /\
                    (s2:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                        num)->complex)#((1->num)->complex)->bool)) x IN
                        ring_carrier(laurent_field complex_ring) /\
                    (s2:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                        num)->complex)#((1->num)->complex)->bool)) y IN
                        ring_carrier(laurent_field complex_ring)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\w:complex. (b1:complex->complex) w * (b2:complex->complex) w) o
        (h:complex->complex) = (\w. (b1 o h) w * (b2 o h) w) /\
        (\w:complex. (a1:complex->complex) w * (b2:complex->complex) w +
                     (a2:complex->complex) w * (b1:complex->complex) w) o h =
        (\w. (a1 o h) w * (b2 o h) w + (a2 o h) w * (b1 o h) w) /\
        (\w:complex. (a1:complex->complex) w * (a2:complex->complex) w) o h =
        (\w. (a1 o h) w * (a2 o h) w)`
      (LABEL_TAC "OH") THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      SUBGOAL_THEN `((a1:complex->complex) o (h:complex->complex))
                      holomorphic_on U /\
                    ((b1:complex->complex) o h) holomorphic_on U /\
                    ((a2:complex->complex) o h) holomorphic_on U /\
                    ((b2:complex->complex) o h) holomorphic_on U`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`\w:complex. (a1:complex->complex) w * (b2:complex->complex) w +
                       (a2:complex->complex) w * (b1:complex->complex) w`;
          `\w:complex. (b1:complex->complex) w * (b2:complex->complex) w`];
        MAP_EVERY EXISTS_TAC
         [`\w:complex. (a1:complex->complex) w * (a2:complex->complex) w`;
          `\w:complex. (b1:complex->complex) w * (b2:complex->complex) w`]] THEN
      USE_THEN "OH" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ADD; ETA_AX] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   COMPLEX_TAYLOR_LAURENT] THEN
      ASM_SIMP_TAC[imfp_ra1; imfp_rm1; COMPLEX_TAYLOR_LAURENT];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:(((1->num)->complex)#((1->num)->complex)->bool). x IN S ==>
        ring_inv (laurent_field complex_ring) x IN S` ASSUME_TAC THENL
     [X_GEN_TAC `x:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
         ASM_CASES_TAC `x = ring_0(laurent_field complex_ring)` THEN
      ASM_REWRITE_TAC[RING_INV_0] THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:complex->complex`
        (X_CHOOSE_THEN `b:complex->complex` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `ring_inv (laurent_field complex_ring) x = ring_inv
          (x0_function_field_full complex_ring n) x` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`b:complex->complex`; `a:complex->complex`] THEN
      ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   COMPLEX_TAYLOR_LAURENT; RING_MUL_ASSOC; RING_INV;
                   RING_MUL_LINV; FIELD_UNIT; RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `S SUBSET ring_carrier(laurent_field complex_ring)` ASSUME_TAC
        THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `S subfield_of (laurent_field complex_ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[subring_of] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [MATCH_MP X0_FULL_JN_GENERATES th]) THEN
    ONCE_REWRITE_TAC[SUBFIELD_GENERATED_RESTRICT] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:(((1->num)->complex)#((1->
        num)
        ->complex)->bool)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN ring_carrier(x0_function_field_full complex_ring n)`
        ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP X0_FULL_JN_GENERATES th]) THEN
      ONCE_REWRITE_TAC[SUBFIELD_GENERATED_RESTRICT] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_INTER; INTER_SUBSET];
      ALL_TAC] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      can (find_term ((=) `modular_jq complex_ring`)) (concl th) &&
      not (is_imp(concl th)) && not (is_eq(concl th)) &&
      not (is_forall(concl th)))) THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC)
      (DISJ_CASES_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC [`\w:complex. (c:complex)`; `\w:complex. Cx(&1)`];
      MAP_EVERY EXISTS_TAC [`fq:complex->complex`; `\w:complex. Cx(&1)`];
      MAP_EVERY EXISTS_TAC [`fn:complex->complex`; `\w:complex. Cx(&1)`]] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_TAYLOR_LAURENT_CONST;
                 RING_MUL_RID; COMPLEX_TAYLOR_LAURENT; LAURENT_CONST;
                 FIELD_COMPLEX_RING; FIELD_NONTRIVIAL]) in
  let imfp_ordc = prove
   (`!(a:complex->complex) (b:complex->complex) (h:complex->complex) (P:complex)
      (u:((1->num)->complex)#((1->num)->complex)->bool)
      (v:((1->num)->complex)#((1->num)->complex)->bool).
       a analytic_on {P} /\ b analytic_on {P} /\
       h analytic_on {P} /\ h P = P /\ ~(complex_derivative h P = Cx(&0)) /\
       u IN ring_carrier(laurent_field complex_ring) /\
       v IN ring_carrier(laurent_field complex_ring) /\
       ~(u = ring_0(laurent_field complex_ring)) /\
       ~(v = ring_0(laurent_field complex_ring)) /\
       ~(complex_taylor_laurent b P = ring_0(laurent_field complex_ring)) /\
       complex_taylor_laurent a P =
       ring_mul (laurent_field complex_ring) u (complex_taylor_laurent b P) /\
       complex_taylor_laurent (a o h) P =
       ring_mul (laurent_field complex_ring) v
                (complex_taylor_laurent (b o h) P)
       ==> laurent_ord complex_ring u = laurent_ord complex_ring v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
     [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `~(eventually (\w. (b:complex->complex) w = Cx(&0)) (at P))`
    ASSUME_TAC THENL [ASM_MESON_TAC[imfp_tz]; ALL_TAC] THEN
    MP_TAC(ISPECL [`b:complex->complex`; `h:complex->complex`; `P:complex`]
      imfp_aocomp) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`b:complex->complex`; `P:complex`]
      COMPLEX_TAYLOR_LAURENT_ORD) THEN
    MP_TAC(ISPECL [`(b:complex->complex) o (h:complex->complex)`; `P:complex`]
      COMPLEX_TAYLOR_LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `~(complex_taylor_laurent (a:complex->complex) P =
        ring_0(laurent_field complex_ring))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                    COMPLEX_TAYLOR_LAURENT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(eventually (\w. (a:complex->complex) w = Cx(&0)) (at P))`
    ASSUME_TAC THENL [ASM_MESON_TAC[imfp_tz]; ALL_TAC] THEN
    MP_TAC(ISPECL [`a:complex->complex`; `h:complex->complex`; `P:complex`]
      imfp_aocomp) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:complex->complex`; `P:complex`]
      COMPLEX_TAYLOR_LAURENT_ORD) THEN
    MP_TAC(ISPECL [`(a:complex->complex) o (h:complex->complex)`; `P:complex`]
      COMPLEX_TAYLOR_LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `u:((1->num)->complex)#((1->num)->complex)->bool`;
      `complex_taylor_laurent (b:complex->complex) P`] LAURENT_ORD_MUL) THEN
    MP_TAC(ISPECL
     [`complex_ring`; `v:((1->num)->complex)#((1->num)->complex)->bool`;
      `complex_taylor_laurent ((b:complex->complex) o (h:complex->complex)) P`]
     LAURENT_ORD_MUL) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_TAYLOR_LAURENT] THEN
    INT_ARITH_TAC) in
  prove
   (`!(n:num) s1 s2 (h:complex->complex) (U:complex->bool) (P:complex)
      (fq:complex->complex) (fn:complex->complex).
     ~(n = 0) /\ open U /\ P IN U /\ h holomorphic_on U /\ IMAGE h U SUBSET U /\
     h P = P /\ ~(complex_derivative h P = Cx(&0)) /\
     fq holomorphic_on U /\ fn holomorphic_on U /\
     ring_homomorphism(x0_function_field_full complex_ring n,
                       laurent_field complex_ring) s1 /\
     ring_homomorphism(x0_function_field_full complex_ring n,
                       laurent_field complex_ring) s2 /\
     (!c. c IN ring_carrier complex_ring
          ==> s1 (laurent_const complex_ring c) = laurent_const complex_ring c
              /\
              s2 (laurent_const complex_ring c) = laurent_const complex_ring c)
                  /\
     s1 (modular_jq complex_ring) = complex_taylor_laurent fq P /\
     s2 (modular_jq complex_ring) = complex_taylor_laurent (fq o h) P /\
     s1 (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
     complex_taylor_laurent fn P /\
     s2 (laurent_qexpand complex_ring n (modular_jq complex_ring)) =
     complex_taylor_laurent (fn o h) P
     ==> (!y. y IN ring_carrier(x0_function_field_full complex_ring n) /\
              ~(y = ring_0(x0_function_field_full complex_ring n))
              ==> laurent_ord complex_ring (s1 y) =
                  laurent_ord complex_ring (s2 y)) /\
         {y | y IN ring_carrier(x0_function_field_full complex_ring n) /\
              (y = ring_0(x0_function_field_full complex_ring n) \/
               &0 <= laurent_ord complex_ring (s1 y))} =
         {y | y IN ring_carrier(x0_function_field_full complex_ring n) /\
              (y = ring_0(x0_function_field_full complex_ring n) \/
               &0 <= laurent_ord complex_ring (s2 y))}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL imfp_quot) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "Q")] THEN
    SUBGOAL_THEN `!f:complex->complex. f holomorphic_on U ==> f analytic_on {P}`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[ANALYTIC_ON_OPEN; ANALYTIC_ON_SUBSET; SING_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `field(x0_function_field_full complex_ring n) /\
                  field(laurent_field complex_ring)` STRIP_ASSUME_TAC THENL
     [SMT_TAC[X0_FULL_FIELD_EXTENSION; field_extension; LAURENT_FIELD;
                FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(x0_function_field_full complex_ring n)
          ==> s1 x IN ring_carrier(laurent_field complex_ring) /\
              s2 x IN ring_carrier(laurent_field complex_ring)`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
      THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      STRIP_TAC THEN
      REMOVE_THEN "Q" (MP_TAC o SPEC
        `y:((1->num)->complex)#((1->num)->complex)->bool`) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:complex->complex`; `b:complex->complex`] THEN
      STRIP_TAC THEN MATCH_MP_TAC imfp_ordc THEN
      MAP_EVERY EXISTS_TAC [`a:complex->complex`; `b:complex->complex`;
                            `h:complex->complex`; `P:complex`] THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[imfp_hom_nz];
      DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `y:((1->num)->complex)#((1->num)->complex)->bool` THEN
      ASM_CASES_TAC `y = ring_0(x0_function_field_full complex_ring n)` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `y IN ring_carrier(x0_function_field_full complex_ring n)`
      THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_POINT_PLACE_GAMMA0                                                *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_POINT_PLACE_GAMMA0 =
  let imfp_hst = prove
   (`!(n:num) (g:mat2) (z:complex).
       ~(n = 0) /\ g IN group_carrier modular_group /\ z IN upper_halfplane
       ==>
       klein_j(fractional_linear
            (hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                                    (ring_matrix_mul integer_ring g
                                     (ring_matrix_mul integer_ring sl2_s
                                      sl2_t)))) z) =
           klein_j(fractional_linear
                (hnfrep n
                 (ring_matrix_mul integer_ring
                  (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                  g))
                        (fractional_linear
                         (ring_matrix_mul integer_ring sl2_s sl2_t) z))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!(A:mat2) (B:mat2) (w:complex).
        A IN group_carrier modular_group /\
            &0 < ring_matrix_det integer_ring B /\ w IN upper_halfplane
        ==> klein_j(fractional_linear (ring_matrix_mul integer_ring A B) w) =
            klein_j(fractional_linear B w)`
    (LABEL_TAC "J") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `~(ring_matrix_det integer_ring (A:mat2) = &0)` ASSUME_TAC
      THENL
       [ASM_MESON_TAC[SL2Z_DET_POS; INT_LT_REFL]; ALL_TAC] THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_MUL_POS] THEN
      MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t)
        z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
                    MAT2_ST_IN_SL2Z]; ALL_TAC] THEN
    ABBREV_TAC `X =
        ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
            (g:mat2)`
        THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
         (ring_matrix_mul integer_ring (g:mat2)
          (ring_matrix_mul integer_ring sl2_s sl2_t)) =
      ring_matrix_mul integer_ring X
          (ring_matrix_mul integer_ring sl2_s sl2_t)`
    SUBST1_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring
        (ring_matrix_mul integer_ring sl2_s sl2_t) = &1` ASSUME_TAC THENL
     [MP_TAC MAT2_ST_IN_SL2Z THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (X:mat2) = &n` ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN
      UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MUL;
               INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring
        (ring_matrix_mul integer_ring (X:mat2)
         (ring_matrix_mul integer_ring sl2_s sl2_t)) = &n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_RID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear
         (ring_matrix_mul integer_ring (X:mat2)
          (ring_matrix_mul integer_ring sl2_s sl2_t)) z =
      fractional_linear X
          (fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t) z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_LT_01];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `X:mat2`] HNFREP) THEN
    MP_TAC(SPECL
           [`n:num`; `ring_matrix_mul integer_ring (X:mat2)
            (ring_matrix_mul integer_ring sl2_s sl2_t)`] HNFREP) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `M = hnfrep n (X:mat2)` THEN
    ABBREV_TAC `M' =
        hnfrep n
            (ring_matrix_mul integer_ring (X:mat2)
             (ring_matrix_mul integer_ring sl2_s sl2_t))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h2:mat2` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h1:mat2` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (M:mat2) /\
        &0 < ring_matrix_det integer_ring (M':mat2)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HNF_DET_POS]; ALL_TAC] THEN
    REMOVE_THEN "J" (fun th ->
      MP_TAC(SPECL [`h2:mat2`; `M':mat2`; `z:complex`] th) THEN
      MP_TAC(SPECL
             [`h1:mat2`; `M:mat2`; `fractional_linear
              (ring_matrix_mul integer_ring sl2_s sl2_t) z`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ring_matrix_mul integer_ring (X:mat2)
        (ring_matrix_mul integer_ring sl2_s sl2_t) =
            ring_matrix_mul integer_ring h2 (M':mat2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(X:mat2) = ring_matrix_mul integer_ring h1 (M:mat2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(n:num) sg (g:mat2).
       ~(n = 0) /\ g IN group_carrier modular_group /\
       (!M. M IN hnf_prim n
            ==> ring_homomorphism(x0_function_field_full complex_ring n,
                                  laurent_field complex_ring) (sg M) /\
                (!c. c IN ring_carrier complex_ring
                     ==> sg M (laurent_const complex_ring c) =
                         laurent_const complex_ring c) /\
                sg M (modular_jq complex_ring) =
                complex_taylor_laurent klein_j
                  ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)) /\
                sg M (laurent_qexpand complex_ring n
                       (modular_jq complex_ring)) =
                complex_taylor_laurent (\z. klein_j(fractional_linear M z))
                  ((--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)))
       ==> {y | y IN ring_carrier(x0_function_field_full complex_ring n) /\
                (y = ring_0(x0_function_field_full complex_ring n) \/
                 &0 <= laurent_ord complex_ring
                         (sg
                          (hnfrep n
                           (ring_matrix_mul integer_ring
                            (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                                         g)) y))} =
           {y | y IN ring_carrier(x0_function_field_full complex_ring n) /\
                (y = ring_0(x0_function_field_full complex_ring n) \/
                 &0 <= laurent_ord complex_ring
                         (sg
                          (hnfrep n
                           (ring_matrix_mul integer_ring
                            (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                                         (ring_matrix_mul integer_ring g
                                             (ring_matrix_mul integer_ring
                                                 sl2_s sl2_t)))) y))}`,
    let imfp_ordeq2 =
      GEN_ALL(DISCH_ALL(CONJUNCT2(UNDISCH(SPEC_ALL X0_FULL_POINT_ORD_COMPOSE))))
          in
    REPEAT GEN_TAC THEN MP_TAC MOEBIUS_ST_RHO THEN
    ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
    STRIP_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SG"))) THEN
    MP_TAC(SPECL [`n:num`; `g:mat2`] imfp_hst) THEN
    MP_TAC(SPECL [`n:num`; `g:mat2`] DIAG_HNFREP_PRIM) THEN
    MP_TAC(SPECL
           [`n:num`; `ring_matrix_mul integer_ring (g:mat2)
            (ring_matrix_mul integer_ring sl2_s sl2_t)`] DIAG_HNFREP_PRIM) THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ST_IN_SL2Z] THEN
    ABBREV_TAC
     `M =
         hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
              (g:mat2))` THEN
    ABBREV_TAC
     `M' =
         hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                       (ring_matrix_mul integer_ring (g:mat2)
                        (ring_matrix_mul integer_ring sl2_s sl2_t)))` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (M:mat2) /\
        &0 < ring_matrix_det integer_ring (M':mat2)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[HNF_PRIM_SUBSET; SUBSET; HNF_DET_POS]; ALL_TAC] THEN
    REMOVE_THEN "SG" (fun th ->
      MP_TAC(SPEC `M:mat2` th) THEN MP_TAC(SPEC `M':mat2` th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t)
        holomorphic_on upper_halfplane` ASSUME_TAC THENL
     [MP_TAC(SPEC `ring_matrix_mul integer_ring sl2_s sl2_t`
             HOLOMORPHIC_ON_MOEBIUS) THEN
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[SL2Z_DET_POS; MAT2_ST_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE
        (fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t))
            upper_halfplane SUBSET upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
               MAT2_ST_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN `!A:mat2. &0 < ring_matrix_det integer_ring A
                           ==> (\z. klein_j(fractional_linear A z))
                               holomorphic_on
                               upper_halfplane`
    ASSUME_TAC THENL
     [SIMP_TAC[HOLOMORPHIC_ON_MOEBIUS_COMPOSE; HOLOMORPHIC_ON_KLEIN_J];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_taylor_laurent klein_j rho =
      complex_taylor_laurent
          (klein_j o
           fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t))
              rho`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_EQ THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J; o_THM] THEN
      SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR; MAT2_ST_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_taylor_laurent (\z. klein_j(fractional_linear (M':mat2) z)) rho =
      complex_taylor_laurent ((\z. klein_j(fractional_linear (M:mat2) z)) o
                              fractional_linear
                                  (ring_matrix_mul integer_ring sl2_s sl2_t))
                                      rho`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_EQ THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; o_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC imfp_ordeq2 THEN
    MAP_EVERY EXISTS_TAC
     [`upper_halfplane`; `klein_j`; `\z.
      klein_j(fractional_linear (M:mat2) z)`;
      `fractional_linear (ring_matrix_mul integer_ring sl2_s sl2_t)`;
      `rho:complex`] THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_POINT_EMBEDDINGS                                                  *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_POINT_EMBEDDINGS =
  let imfp_tmap = prove
   (`!k l l' (h:A->B) (h':A->C) x x'.
          field_extension (k,l) h /\ transcendental_over (k,l) h x /\
          field_extension (k,l') h' /\ transcendental_over (k,l') h' x'
          ==> ?f. ring_homomorphism
                   (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l')
                   f /\
                  (!c. c IN ring_carrier k ==> f(h c) = h' c) /\
                  f x = x'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      RATFUNC_SUBFIELD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:(((1->num)->A)#((1->num)->A)->bool)->B`
      (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1':B->(((1->num)->A)#((1->num)->A)->bool)`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `h':A->C`; `x':C`]
      RATFUNC_SUBFIELD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g2:(((1->num)->A)#((1->num)->A)->bool)->C`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism (fraction_ring(poly_ring k (:1)),l')
        (g2:(((1->num)->A)#((1->num)->A)->bool)->C)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`g2:(((1->num)->A)#((1->num)->A)->bool)->C`;
                     `fraction_ring(poly_ring (k:A ring) (:1))`; `l':C ring`;
                     `ring_carrier(subfield_generated l'
                        ((x':C) INSERT IMAGE (h':A->C) (ring_carrier k)))`]
        RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN) THEN
      ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                   RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    EXISTS_TAC `(g2:(((1->num)->A)#((1->num)->A)->bool)->C) o
                (g1':B->(((1->num)->A)#((1->num)->A)->bool))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring(poly_ring (k:A ring) (:1))` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN
       `(h:A->B) c =
        (g1:(((1->num)->A)#((1->num)->A)->bool)->B)
         (ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
         ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
          (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y}
           (poly_const (k:A ring) c))) =
        ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_const (k:A ring) c)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
        ASM_REWRITE_TAC[POLY_CONST];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `x:B`)) THEN
      SUBGOAL_THEN
       `(g1':B->(((1->num)->A)#((1->num)->A)->bool))
         ((g1:(((1->num)->A)#((1->num)->A)->bool)->B)
          (ring_fractionate (poly_ring k (:1))
           {y | ring_regular (poly_ring k (:1)) y}
           (poly_var (k:A ring) one))) =
        ring_fractionate (poly_ring k (:1))
         {y | ring_regular (poly_ring k (:1)) y} (poly_var (k:A ring) one)`
      SUBST1_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `poly_ring (k:A ring) (:1)` THEN
        ASM_REWRITE_TAC[POLY_VAR_UNIV];
        ASM_REWRITE_TAC[]]]) in
  let imfp_base = prove
   (`!N (P:complex). P IN upper_halfplane
       ==> ?f. ring_homomorphism
                (subfield_generated (x0_function_field_full complex_ring N)
                  (modular_jq complex_ring INSERT
                   IMAGE (laurent_const complex_ring) (ring_carrier
                       complex_ring)),
                 laurent_field complex_ring) f /\
               (!c. c IN ring_carrier complex_ring
                    ==> f(laurent_const complex_ring c) =
                        laurent_const complex_ring c) /\
               f(modular_jq complex_ring) = complex_taylor_laurent klein_j P`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC imfp_tmap THEN
    ASM_SIMP_TAC[COMPLEX_TAYLOR_LAURENT_JINV_TRANSCENDENTAL;
        X0_FULL_JQ_TRANSCENDENTAL; FIELD_COMPLEX_RING;
                 X0_FULL_FIELD_EXTENSION] THEN
    SIMP_TAC[field_extension; ring_monomorphism; FIELD_COMPLEX_RING;
             LAURENT_FIELD; LAURENT_CONST] THEN
    MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0)`) THEN
    SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV])
        in
  let imfp_mroot = prove
   (`!(N:num) (M:mat2) (z:complex). ~(N = 0) /\ M IN hnf_prim N /\
    z IN upper_halfplane
       ==> vsum (0..CARD(hnf_prim N))
            (\k. vsum (0..N * CARD(hnf_prim N))
                   (\i. modular_polynomial N k i * klein_j z pow i) *
                 klein_j(fractional_linear M z) pow k) = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_POLYNOMIAL) THEN
    DISCH_THEN(MP_TAC o SPECL [`klein_j(fractional_linear M z)`; `z:complex`] o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0; FINITE_HNF_PRIM] THEN
    EXISTS_TAC `M:mat2` THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL]) in
  let imfp_conjs = prove
   (`!(N:num) (P:complex). ~(N = 0) /\ P IN upper_halfplane
       ==> ?sg. !M. M IN hnf_prim N
             ==> ring_homomorphism(x0_function_field_full complex_ring N,
                                   laurent_field complex_ring) (sg M) /\
                 (!c. c IN ring_carrier complex_ring
                      ==> sg M (laurent_const complex_ring c) =
                          laurent_const complex_ring c) /\
                 sg M (modular_jq complex_ring) =
                 complex_taylor_laurent klein_j P /\
                 sg M
                     (laurent_qexpand complex_ring N (modular_jq complex_ring))
                     =
                 complex_taylor_laurent (\z. klein_j(fractional_linear M z))
                     P`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM]
        THEN
    X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC X0_FULL_POINT_EMBEDDING THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_JINV_MOEBIUS THEN
      ASM_MESON_TAC[HNF_DET_POS; HNF_PRIM_SUBSET; SUBSET];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC imfp_mroot THEN ASM_REWRITE_TAC[]]) in
  let imfp_norm_prod = prove
   (`!(h:A->B) (g:A->C) (sig:D->B->C) k l r s.
       finite_extension(k,l) h /\ separable_extension(k,l) h /\ field r /\
       ring_homomorphism(k,r) g /\ FINITE s /\ extension_degree(k,l) h <= CARD s
           /\
       (!c. c IN s ==> ring_homomorphism(l,r) (sig c) /\
                       !y. y IN ring_carrier k ==> sig c (h y) = g y) /\
       (!c c'. c IN s /\ c' IN s /\
               (!x. x IN ring_carrier l ==> sig c x = sig c' x) ==> c = c')
       ==> !x. x IN ring_carrier l
               ==> g(algebra_norm(k,l) h x) = ring_product r s (\c. sig c x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `r:C ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
    ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:(C#num) ring`
      (X_CHOOSE_THEN `j:C->C#num` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_homomorphism(k,m) ((j:C->C#num) o (g:A->C))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      ASM_SMT_TAC[ring_monomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN s ==> !x:B. x IN ring_carrier l
       ==> (sig:D->B->C) c x IN ring_carrier r` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `(c:D) IN s`)) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!c c'. c IN s /\ c' IN s /\
       RESTRICTION (ring_carrier l) ((j:C->C#num) o (sig:D->B->C) c) =
       RESTRICTION (ring_carrier l) (j o sig c') ==> c = c'` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
         THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `y:B`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `(j:C->C#num) o (g:A->C)`; `k:A ring`; `l:B ring`;
      `m:(C#num) ring`; `x:B`] ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[o_THM]
        THEN
    DISCH_THEN(LABEL_TAC "nm") THEN
    SUBGOAL_THEN
     `FINITE(ring_homomorphism_extensions(k,l,m) (h:A->B,(j:C->C#num) o (g:A->
         C))) /\
      CARD(ring_homomorphism_extensions(k,l,m) (h,j o g)) <= CARD(s:D->bool)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `(j:C->C#num) o (g:A->C)`; `k:A ring`; `l:B
         ring`;
        `m:(C#num) ring`] SEPARABLE_DEGREE) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
      SUBGOAL_THEN `separable_degree(k,l) (h:A->B) = extension_degree(k,l) h`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[SEPARABLE_DEGREE_EQ_EXTENSION_DEGREE]; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] EXTENSION_DEGREE_EQ_0)
          THEN
      ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism_extensions(k,l,m) (h:A->B,(j:C->C#num) o (g:A->C)) =
      IMAGE (\c. RESTRICTION (ring_carrier l) (j o (sig:D->B->C) c)) s`
    (fun th -> REMOVE_THEN "nm" MP_TAC THEN REWRITE_TAC[th]) THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[]
         THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:D` THEN DISCH_TAC
           THEN
        MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
        REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension;
                        ring_monomorphism];
          MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          ASM_SMT_TAC[ring_monomorphism];
          ASM_SIMP_TAC[o_THM]];
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(s:D->bool)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV
            THEN
        MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_product m (IMAGE (\c. RESTRICTION (ring_carrier l)
         ((j:C->C#num) o (sig:D->B->C) c)) s) (\t. t x) =
      j(ring_product r s (\c. sig c x))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:(C#num) ring`;
        `\c. RESTRICTION (ring_carrier l) ((j:C->C#num) o (sig:D->B->C) c)`;
        `\t:B->C#num. t x`; `s:D->bool`] RING_PRODUCT_IMAGE) THEN
      ANTS_TAC THENL [BETA_TAC THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism(r,m) (j:C->C#num)` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
      MP_TAC(ISPECL [`\c. (sig:D->B->C) c x`; `s:D->bool`]
        (MATCH_MP RING_HOMOMORPHISM_PRODUCT
          (ASSUME `ring_homomorphism(r,m) (j:C->C#num)`))) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[o_THM; RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN `!u v. u IN ring_carrier r /\ v IN ring_carrier r /\
        (j:C->C#num) u = j v ==> u = v` MATCH_MP_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    REWRITE_TAC[RING_PRODUCT] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
        ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
      UNDISCH_TAC `ring_homomorphism(k,r) (g:A->C)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
      ASM_SMT_TAC[]]) in
  let imfp_teq = prove
   (`!(f:complex->complex) (g:complex->complex) (P:complex).
       f holomorphic_on upper_halfplane /\ g holomorphic_on upper_halfplane /\
           P IN upper_halfplane /\
       complex_taylor_laurent f P = complex_taylor_laurent g P
       ==> !z. z IN upper_halfplane ==> f z = g z`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_FUN_EQ_ON_CONNECTED THEN
    MAP_EVERY EXISTS_TAC [`P:complex`; `upper_halfplane`] THEN
    ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff complex_ring (&n:int)`) THEN
    REWRITE_TAC[COMPLEX_TAYLOR_LAURENT; INT_POS; NUM_OF_INT_OF_NUM] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(c = Cx(&0)) ==> (x:complex) / c = y / c ==> x = y`) THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; FACT_NZ]) in
  let imfp_qjlim = prove
   (`!e:real. &0 < e
              ==> ?c. &0 < c /\
                      !z. c <= Im z
                          ==> norm(nome (&1) z * klein_j z - Cx(&1)) < e`,
    (* FLT/mf_modpolymin.ml *)
    ACCEPT_TAC QJ_LIMIT_GEN) in
  let imfp_qn_norm = prove
   (`!w:complex. norm(nome (&1) w) = exp(--(&2 * pi * Im w))`,
    GEN_TAC THEN
    REWRITE_TAC[nome; NORM_CEXP; COMPLEX_DIV_1; RE_MUL_CX; RE_MUL_II] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC) in
  let imfp_qn_add = prove
   (`!(w:complex) (c:real).
       nome (&1) (w + Cx c) =
       nome (&1) w * cexp(Cx(&2) * Cx pi * ii * Cx c)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[nome; COMPLEX_DIV_1; GSYM CEXP_ADD] THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING) in
  let imfp_rate_le = prove
   (`!(c1:real) (c2:real) (r1:real) (r2:real).
       &0 < r1 /\ &0 < r2 /\
       (!t:real. &0 < t
          ==> klein_j(Cx c1 + ii * Cx(r1 * t)) =
              klein_j(Cx c2 + ii * Cx(r2 * t)))
       ==> ~(r2 < r1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `&1 / &2:real` imfp_qjlim) THEN
    REWRITE_TAC[REAL_ARITH `&0:real < &1 / &2`] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < &2 * pi * ((r1:real) - r2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS] THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `u = (c:real) / (r2:real)` THEN
    ABBREV_TAC `s = inv(&2 * pi * ((r1:real) - r2))` THEN
    SUBGOAL_THEN `&0 < (u:real) /\ &0 < (s:real) /\ (r2:real) * u = c /\
                  (&2 * pi * ((r1:real) - r2)) * s = &1` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u"; "s"] THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_INV; REAL_DIV_LMUL; REAL_MUL_RINV;
                   REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    ABBREV_TAC `t = (u:real) + &2 * (s:real)` THEN
    SUBGOAL_THEN `&0 < (t:real) /\ (c:real) <= r2 * t /\ c <= r1 * t /\
                  &2 <= (&2 * pi * ((r1:real) - r2)) * t` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN
      SUBGOAL_THEN `&0 <= (r2:real) * (s:real) /\
                    &0 <= ((r1:real) - r2) * ((u:real) + &2 * s) /\
                    &0 <= (&2 * pi * ((r1:real) - r2)) * u` MP_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `Cx c1 + ii * Cx((r1:real) * t)` th) THEN
      MP_TAC(SPEC `Cx c2 + ii * Cx((r2:real) * t)` th)) THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID] THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `J = klein_j(Cx c2 + ii * Cx((r2:real) * t))` THEN
    SUBGOAL_THEN `!x:complex. norm(x - Cx(&1)) < &1 / &2
                    ==> &1 / &2 < norm x /\ norm x < &3 / &2` MP_TAC THENL
     [GEN_TAC THEN MP_TAC(SPEC `&1:real` COMPLEX_NORM_CX) THEN
      REWRITE_TAC[REAL_ABS_NUM] THEN CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP th)))
        THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COMPLEX_NORM_MUL; imfp_qn_norm; IM_ADD; IM_CX;
                                IM_MUL_II; RE_CX; REAL_ADD_LID]) THEN
    SUBGOAL_THEN `exp(--(&2 * pi * (r2:real) * t)) =
                  exp((&2 * pi * ((r1:real) - r2)) * t) *
                  exp(--(&2 * pi * r1 * t))`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASSUME_TAC(SPEC `(&2 * pi * ((r1:real) - r2)) * t` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `&0 <= (exp((&2 * pi * ((r1:real) - r2)) * t) - &3) *
                       (exp(--(&2 * pi * r1 * t)) * norm(J:complex))`
     MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]) in
  let imfp_jshift = prove
   (`!(c1:real) (c2:real) (r1:real) (r2:real).
       &0 < r1 /\ &0 < r2 /\
       (!t:real. &0 < t
          ==> klein_j(Cx c1 + ii * Cx(r1 * t)) =
              klein_j(Cx c2 + ii * Cx(r2 * t)))
       ==> r1 = r2 /\ ?m:real. integer m /\ c2 - c1 = m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r1:real) = r2` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `~((r2:real) < r1) /\ ~(r1 < r2) ==> r1 = r2`)
         THEN
      CONJ_TAC THEN MATCH_MP_TAC imfp_rate_le THENL
       [MAP_EVERY EXISTS_TAC [`c1:real`; `c2:real`];
        MAP_EVERY EXISTS_TAC [`c2:real`; `c1:real`]] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[]] THEN
    ABBREV_TAC `z0 = cexp(Cx(&2) * Cx pi * ii * Cx((c2:real) - c1))` THEN
    SUBGOAL_THEN `z0 = Cx(&1)` MP_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      ABBREV_TAC `e = norm(z0 - Cx(&1)) / &8` THEN
      SUBGOAL_THEN `&0 < (e:real) /\ e <= &1 / &4` STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `norm(z0:complex) = &1` MP_TAC THENL
         [EXPAND_TAC "z0" THEN
          REWRITE_TAC[NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                      REAL_MUL_RZERO; REAL_EXP_0];
          ALL_TAC] THEN
        MP_TAC(SPEC `&1:real` COMPLEX_NORM_CX) THEN REWRITE_TAC[REAL_ABS_NUM]
            THEN
        MP_TAC(SPEC `z0 - Cx(&1)` COMPLEX_NORM_NZ) THEN
        ASM_REWRITE_TAC[COMPLEX_SUB_0] THEN
        UNDISCH_TAC `norm(z0 - Cx(&1)) / &8 = e` THEN CONV_TAC NORM_ARITH;
        ALL_TAC] THEN
      SUBGOAL_THEN `!x:complex. norm(z0 * x - Cx(&1)) < e /\ norm(x - Cx(&1)) <
          e
                                ==> F` ASSUME_TAC THENL
       [GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `norm(z0 * x - x:complex) = norm(z0 - Cx(&1)) * norm x`
         ASSUME_TAC THENL
         [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN AP_TERM_TAC THEN
          CONV_TAC COMPLEX_RING;
          ALL_TAC] THEN
        SUBGOAL_THEN `norm(z0 * x - x:complex) < &2 * e /\
                      &3 / &4 < norm(x:complex)` STRIP_ASSUME_TAC THENL
         [MP_TAC(SPEC `&1:real` COMPLEX_NORM_CX) THEN
          REWRITE_TAC[REAL_ABS_NUM] THEN
          UNDISCH_TAC `norm(z0 * x - Cx(&1)) < e` THEN
          UNDISCH_TAC `norm(x - Cx(&1)) < e` THEN
          UNDISCH_TAC `(e:real) <= &1 / &4` THEN CONV_TAC NORM_ARITH;
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= norm(z0 - Cx(&1)) * (norm(x:complex) - &3 / &4)`
         MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
          ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      MP_TAC(SPEC `e:real` imfp_qjlim) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(c:real) / r2`) THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN DISCH_TAC
          THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC `Cx c1 + ii * Cx c` th) THEN
        MP_TAC(SPEC `Cx c2 + ii * Cx c` th)) THEN
      REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID;
                  REAL_LE_REFL] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `nome (&1) (Cx c2 + ii * Cx c) =
                    nome (&1) (Cx c1 + ii * Cx c) * z0` SUBST1_TAC THENL
       [EXPAND_TAC "z0" THEN REWRITE_TAC[GSYM imfp_qn_add] THEN AP_TERM_TAC THEN
        REWRITE_TAC[CX_SUB] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_RING `((a:complex) * z0) * b = z0 * (a * b)`] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "z0" THEN
    REWRITE_TAC[CEXP_EQ_1; RE_MUL_CX; IM_MUL_CX; RE_MUL_II; IM_MUL_II;
                RE_CX; IM_CX] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP REAL_LT_IMP_NZ PI_POS) THEN
    UNDISCH_TAC `&2 * pi * ((c2:real) - c1) = &2 * n * pi` THEN
    CONV_TAC REAL_RING) in
  let imfp_hnf_jinj = prove
   (`!(N:num) (M:mat2) (M':mat2).
       ~(N = 0) /\ M IN hecke_matrices N /\ M' IN hecke_matrices N /\
       (!z. z IN upper_halfplane
        ==> klein_j(fractional_linear M z) = klein_j(fractional_linear M' z))
       ==> M = M'`,
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; hecke_matrices;
                FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `0 < a /\ 0 < a' /\ 0 < d /\ 0 < d'` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC) THEN
      ASM_SMT_TAC[LT_NZ; MULT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&d = &0:real) /\ ~(&d' = &0:real)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!x y w t:real. ~(w = &0)
        ==> (Cx x * ii * Cx t + Cx y) / Cx w = Cx(y / w) + ii * Cx(x / w * t)`
     ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[CX_DIV; CX_MUL] THEN
      UNDISCH_TAC `~(w = &0:real)` THEN REWRITE_TAC[GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&b / &d:real`; `&b' / &d':real`; `&a / &d:real`;
                   `&a' / &d':real`] imfp_jshift) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT] THEN
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx t`) THEN
      ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX; MOEBIUS_HNF];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `a':num = a /\ d':num = d` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      MATCH_MP_TAC(REAL_FIELD
       `~((u:real) = &0) /\ ~((v:real) = &0) /\ ~(u + v = &0) /\
        ~((x:real) = &0) /\
        x / u = y / v /\ x * u = y * v ==> y = x /\ v = u`) THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_EQ] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `m * &d = &b' - &b:real` ASSUME_TAC THENL
     [UNDISCH_TAC `&b' / &d - &b / &d = m:real` THEN
      UNDISCH_TAC `~(&d = &0:real)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `m = &0:real` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_EQ_INTEGERS_IMP THEN
      ASM_REWRITE_TAC[INTEGER_CLOSED; REAL_SUB_RZERO] THEN
      SUBGOAL_THEN `abs((m:real) * &d) = abs m * &d /\ (&b:real) < &d /\
                    (&b':real) < &d /\ &0 <= (&b:real) /\ &0 <= (&b':real)`
       STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM];
          ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_POS]];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 <= (abs m - &1) * &d:real` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `b':num = b` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      UNDISCH_TAC `m * &d = &b' - &b:real` THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN REAL_ARITH_TAC;
      REWRITE_TAC[]]) in
  let imfp_sg_dist = prove
   (`!(N:num) (P:complex) sg.
       ~(N = 0) /\ P IN upper_halfplane /\
       (!M. M IN hnf_prim N
            ==> sg M (laurent_qexpand complex_ring N (modular_jq complex_ring))
                =
                complex_taylor_laurent (\z. klein_j(fractional_linear M z)) P)
       ==> !M M'. M IN hnf_prim N /\ M' IN hnf_prim N /\
                  sg M (laurent_qexpand complex_ring N
                         (modular_jq complex_ring)) =
                  sg M' (laurent_qexpand complex_ring N
                          (modular_jq complex_ring))
                  ==> M = M'`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC imfp_hnf_jinj THEN EXISTS_TAC `N:num` THEN
    SUBGOAL_THEN `(M:mat2) IN hecke_matrices N /\
        (M':mat2) IN hecke_matrices N` STRIP_ASSUME_TAC
        THENL
     [ASM_MESON_TAC[HNF_PRIM_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC imfp_teq THEN EXISTS_TAC `P:complex` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_JINV_MOEBIUS THEN ASM_MESON_TAC[HNF_DET_POS];
      MATCH_MP_TAC HOLOMORPHIC_ON_JINV_MOEBIUS THEN ASM_MESON_TAC[HNF_DET_POS];
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]) in
  let imfp_sfg_eq = prove
   (`!(c:C ring) (l:D ring) s f1 f2.
          field c /\ field l /\ s SUBSET ring_carrier c /\
          ring_homomorphism(subfield_generated c s,l) f1 /\
          ring_homomorphism(subfield_generated c s,l) f2 /\
          (!x. x IN s ==> f1 x = f2 x)
          ==> !x. x IN ring_carrier(subfield_generated c s) ==> f1 x = f2 x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated c (s:C->bool)`; `l:D ring`;
                   `f1:C->D`; `f2:C->D`]
      SUBFIELD_OF_HOMOMORPHIC_EQUALITIES) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated c (s:C->bool)`;
      `{x | x IN ring_carrier(subfield_generated c s) /\
            (f1:C->D) x = f2 x}`;
      `s:C->bool`] SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `s:C->bool`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]) in
  prove
   (`!(N:num) (P:complex). ~(N = 0) /\ P IN upper_halfplane
       ==> ?f sg.
         ring_homomorphism(subfield_generated (x0_function_field_full
             complex_ring N)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
                 laurent_field complex_ring) f /\
         (!c. c IN ring_carrier complex_ring
              ==> f(laurent_const complex_ring c) =
                  laurent_const complex_ring c) /\
         f(modular_jq complex_ring) = complex_taylor_laurent klein_j P /\
         (!M. M IN hnf_prim N
              ==> ring_homomorphism(x0_function_field_full complex_ring N,
                                    laurent_field complex_ring) (sg M) /\
                  (!y. y IN ring_carrier(subfield_generated
                      (x0_function_field_full complex_ring N)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
                 ==> sg M y = f y) /\
                  sg M (laurent_qexpand complex_ring N
                         (modular_jq complex_ring)) =
                  complex_taylor_laurent (\z. klein_j(fractional_linear M z))
                      P)
                      /\
         (!y. y IN ring_carrier(x0_function_field_full complex_ring N)
              ==> f(algebra_norm(subfield_generated (x0_function_field_full
                  complex_ring N)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
                 x0_function_field_full complex_ring N)
                     I y) =
                  ring_product (laurent_field complex_ring) (hnf_prim N)
                    (\M. sg M y))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `P:complex`] imfp_base) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(((1->num)->complex)#((1->num)->complex)->
        bool)->(((1->num)->complex)#((1->num)->complex)->bool)`
            STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `P:complex`] imfp_conjs) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:mat2->(((1->num)->complex)#((1->num)->
        complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool)`
            (LABEL_TAC "c")) THEN
    SUBGOAL_THEN `!M. M IN hnf_prim N
                      ==> !y. y IN ring_carrier(subfield_generated
                          (x0_function_field_full complex_ring N)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)))
                              ==> (sg:mat2->(((1->num)->complex)#((1->num)->
                                  complex)->bool)->(((1->num)->complex)#((1->
                                      num)->complex)->bool)) M y = f y`
     ASSUME_TAC THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "c" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(M:mat2) IN hnf_prim N`))) THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`x0_function_field_full complex_ring N`;
                     `laurent_field complex_ring`;
                     `modular_jq complex_ring INSERT
                      IMAGE (laurent_const complex_ring)
                            (ring_carrier complex_ring)`;
                     `(sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                         bool)->(((1->num)->complex)#((1->num)->complex)->
                             bool)) M`; `f:(((1->num)->complex)#((1->num)->
                                 complex)->bool)->(((1->num)->complex)#((1->
                                     num)->complex)->bool)`] imfp_sfg_eq) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[X0_FULL_SUBFIELD; LAURENT_FIELD; FIELD_COMPLEX_RING;
                     X0F_S0_SUB; RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED] THEN
        REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        DISCH_THEN MATCH_ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool)`; `f:(((1->num)->
            complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
                num)->complex)->bool)`; `sg:mat2->(((1->num)->complex)#((1->
                    num)->complex)->bool)->(((1->num)->complex)#((1->num)->
                        complex)->bool)`;
                   `subfield_generated (x0_function_field_full complex_ring N)
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring))`;
                 `x0_function_field_full complex_ring N`;
                   `laurent_field complex_ring`; `hnf_prim N`] imfp_norm_prod)
                       THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[X0_FULL_FINITE_OVER_JQ];
        MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
        ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; X0_FULL_FINITE_OVER_JQ;
                     RING_CHAR_SUBFIELD_GENERATED] THEN
        MP_TAC(MATCH_MP X0_FULL_FIELD_EXTENSION FIELD_COMPLEX_RING) THEN
        DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
        REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`laurent_const complex_ring`; `complex_ring`;
                       `x0_function_field_full complex_ring N`]
          PRIME_SUBFIELD_TOWER_LAW) THEN
        ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING] THEN MESON_TAC[];
        SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[FINITE_HNF_PRIM];
        ASM_SIMP_TAC[X0_FULL_DEGREE_EQ; CARD_HNF_PRIM; LE_REFL];
        X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
        USE_THEN "c" (MP_TAC o SPEC `M:mat2`) THEN ASM_SIMP_TAC[I_THM];
        MAP_EVERY X_GEN_TAC [`M:mat2`; `M':mat2`] THEN STRIP_TAC THEN
        MP_TAC(SPECL [`N:num`; `P:complex`; `sg:mat2->(((1->num)->
            complex)#((1->num)->complex)->bool)->(((1->num)->complex)#((1->
                num)->complex)->bool)`]
          imfp_sg_dist) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC(SPEC `N:num` X0F_B_SUB) THEN REWRITE_TAC[SUBSET; IN_ELIM_THM]
            THEN
        DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `N:num` THEN
        ASM_REWRITE_TAC[DIVIDES_REFL]];
      DISCH_TAC] THEN
    MAP_EVERY EXISTS_TAC [`f:(((1->num)->complex)#((1->num)->complex)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool)`; `sg:mat2->(((1->
            num)->complex)#((1->num)->complex)->bool)->(((1->num)->
                complex)#((1->num)->complex)->bool)`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `M:mat2`) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* CURVE_PLACE_TRANSCENDENTAL_ZERO_UNIQUE                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_TRANSCENDENTAL_ZERO_UNIQUE =
  let imfp_tinv = prove
   (`!k l (h:A->B) x.
          field_extension (k,l) h /\ transcendental_over (k,l) h x
          ==> transcendental_over (k,l) h (ring_inv l x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
      `ring_0 (k:A ring)`] TRANSCENDENTAL_OVER_INV_SUB_IMAGE) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_MESON_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO]) in
  let imfp_kplace = prove
   (`!(k:A ring) (l:B ring) h x v1 v2.
       field_extension (k,l) h /\ transcendental_over (k,l) h x /\
       curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
           h
           v1 /\
       curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
           h
           v2 /\
       ~(x IN v1) /\ ~(x IN v2)
       ==> v1 = v2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      RATFUNC_SUBFIELD_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(((1->num)->A)#((1->num)->A)->bool)->B`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `k:A ring` RATFUNC_BASICS) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!v. curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)
         ))
            (h:A->B) v /\ ~(x IN v)
          ==> {y | y IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
                   (g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v} =
              ratfunc_place_infty k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RATFUNC_PLACE_NOT_X THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
      EXISTS_TAC `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
          k))` THEN
      ASM_SIMP_TAC[ALGEBRAIC_EXTENSION_ISOMORPHISM] THEN
      MP_TAC(ISPECL [`k:A ring`;
        `subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))`;
        `h:A->B`;
        `(g:(((1->num)->A)#((1->num)->A)->bool)->B) o
         ring_fractionate (poly_ring k (:1))
          {y | ring_regular (poly_ring k (:1)) y} o poly_const k`]
        CURVE_PLACE_CONG) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[o_THM]; ALL_TAC]
          THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(v1:B->bool) SUBSET
        ring_carrier(subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
            k))) /\
      (v2:B->bool) SUBSET
        ring_carrier(subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
            k)))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (g:(((1->num)->A)#((1->num)->A)->bool)->B)
        (ring_carrier(fraction_ring(poly_ring k (:1)))) =
      ring_carrier(subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier
          k)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_ISOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN ring_carrier(fraction_ring(poly_ring k (:1))) /\
           (g:(((1->num)->A)#((1->num)->A)->bool)->B) y IN v1} =
      {y | y IN ring_carrier(fraction_ring(poly_ring k (:1))) /\ g y IN v2}`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `z:B` THEN EQ_TAC THEN DISCH_TAC THEN
    (SUBGOAL_THEN
      `?y. y IN ring_carrier(fraction_ring(poly_ring (k:A ring) (:1))) /\
           (g:(((1->num)->A)#((1->num)->A)->bool)->B) y = z`
     STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
    ASM_SMT_TAC[]) in
  let imfp_kinv = prove
   (`!(l:B ring) (x:B) (s:B->bool).
       field l /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
       s SUBSET ring_carrier l
       ==> subfield_generated l (ring_inv l x INSERT s) =
           subfield_generated l (x INSERT s)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    MP_TAC(ISPECL [`l:B ring`; `(x:B) INSERT s`]
      SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_inv l (x:B) INSERT s`]
      SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    ASM_SIMP_TAC[INSERT_SUBSET; RING_INV] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_INV THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
      SUBGOAL_THEN `ring_inv l (ring_inv l (x:B)) IN
         ring_carrier (subfield_generated l (ring_inv l x INSERT s))` MP_TAC
      THENL
       [MATCH_MP_TAC IN_SUBFIELD_INV THEN
        ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
        ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]]]) in
  prove
   (`!(k:A ring) (l:B ring) h x v1 v2.
       field_extension (k,l) h /\ transcendental_over (k,l) h x /\
       curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
           h
           v1 /\
       curve_place (k,subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
           h
           v2 /\
       ~(ring_inv l x IN v1) /\ ~(ring_inv l x IN v2)
       ==> v1 = v2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv l (x:B)`;
      `v1:B->bool`; `v2:B->bool`] imfp_kplace) THEN
    SUBGOAL_THEN
     `subfield_generated l (ring_inv l x INSERT IMAGE (h:A->B) (ring_carrier k))
         =
      subfield_generated l (x INSERT IMAGE h (ring_carrier k))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC imfp_kinv THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[field_extension];
        ASM_MESON_TAC[transcendental_over];
        ASM_MESON_TAC[transcendental_over; ALGEBRAIC_OVER_0];
        ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism]];
      ASM_MESON_TAC[imfp_tinv]]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_EMBEDDING_PLACE_INDEX                                             *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EMBEDDING_PLACE_INDEX = prove
 (`!(k:A ring) (l:B ring) h (emb:B->((1->num)->A)#((1->num)->A)->bool) x.
     field k /\ field_extension (k,l) h /\
     ring_homomorphism (l,laurent_field k) emb /\
     (!c. c IN ring_carrier k ==> emb(h c) = laurent_const k c) /\
     x IN ring_carrier l /\ ~(x = ring_0 l) /\
     &0 < laurent_ord k (emb x)
     ==> ?e. 0 < e /\
             curve_place (k,l) h
              {y | y IN ring_carrier l /\
                   (y = ring_0 l \/ &0 <= laurent_ord k (emb y))} /\
             ~(ring_inv l x IN
               {y | y IN ring_carrier l /\
                    (y = ring_0 l \/ &0 <= laurent_ord k (emb y))}) /\
             !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                 ==> laurent_ord k (emb y) =
                     &e * curve_ord l
                           {y | y IN ring_carrier l /\
                                (y = ring_0 l \/
                                 &0 <= laurent_ord k (emb y))} y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l,laurent_field k)
     (emb:B->((1->num)->A)#((1->num)->A)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_REWRITE_TAC[TRIVIAL_RING_10] THEN ASM_SMT_TAC[field; LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
    `emb:B->((1->num)->A)#((1->num)->A)->bool`; `x:B`]
    LAURENT_ORD_MONOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv l (x:B) IN ring_carrier l /\
                ~(ring_inv l x = ring_0 l)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:B`] RING_MUL_RINV) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL_RZERO] THEN ASM_SMT_TAC[field];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `emb:B->((1->num)->A)#((1->num)->A)->bool`; `ring_inv l (x:B)`]
    LAURENT_EMBEDDING_CURVE_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_ORD_RING_PRODUCT_0                                                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ORD_RING_PRODUCT_0 = prove
 (`!(k:A ring) (s:X->bool) (f:X->((1->num)->A)#((1->num)->A)->bool).
     field k /\ FINITE s /\
     (!i. i IN s ==> f i IN ring_carrier(laurent_field k) /\
                     ~(f i = ring_0(laurent_field k)) /\ laurent_ord k (f i) =
                         &0)
     ==> ring_product (laurent_field k) s f IN ring_carrier(laurent_field k) /\
         ~(ring_product (laurent_field k) s f = ring_0(laurent_field k)) /\
         laurent_ord k (ring_product (laurent_field k) s f) = &0`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(laurent_field(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SPEC_TAC(`s:X->bool`,`s:X->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_1(laurent_field(k:A ring))`;
                   `ring_1(laurent_field(k:A ring))`] LAURENT_ORD_MUL) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_LID] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:X`; `s:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; LAURENT_ORD_MUL] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* CURVE_ORD_SUB_1_POS                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_SUB_1_POS = prove
 (`!k l (h:A->B) w f.
     field_extension (k,l) h /\ curve_place (k,l) h w /\ f IN ring_carrier l /\
     ~(ring_sub l f (ring_1 l) = ring_0 l) /\
     &0 < curve_ord l w (ring_sub l f (ring_1 l))
     ==> ~(f = ring_0 l) /\ curve_ord l w f = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `curve_ord l w (ring_1 l:B) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_1 l:B`] CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_1; RING_INV_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < curve_ord l w (ring_sub l (ring_0 l) (ring_1 l:B))` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_1 l:B`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_1] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `f = ring_add l (ring_1 l) (ring_sub l f (ring_1 l:B))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(f:B) IN ring_carrier l` THEN RING_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                 `ring_1 l:B`; `ring_sub l f (ring_1 l:B)`]
    CURVE_ORD_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_1; RING_SUB; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* X0_J0_PLACE_POINT                                                         *)
(* ------------------------------------------------------------------------- *)

let X0_J0_PLACE_POINT =
  let imfp_tpos = prove
   (`!P:complex. P IN upper_halfplane /\ klein_j P = Cx(&0)
       ==> complex_taylor_laurent klein_j P IN
           ring_carrier(laurent_field complex_ring) /\
           ~(complex_taylor_laurent klein_j P =
             ring_0(laurent_field complex_ring)) /\
           &0 < laurent_ord complex_ring (complex_taylor_laurent klein_j P)`,
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_TAYLOR_LAURENT] THEN
    SUBGOAL_THEN
     `~(complex_taylor_laurent klein_j P = ring_0(laurent_field complex_ring))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPEC `P:complex` COMPLEX_TAYLOR_LAURENT_JINV_TRANSCENDENTAL) THEN
      ASM_REWRITE_TAC[transcendental_over] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_0 THEN
      SIMP_TAC[field_extension; ring_monomorphism; FIELD_COMPLEX_RING;
               LAURENT_FIELD; LAURENT_CONST] THEN
      MAP_EVERY X_GEN_TAC [`a:complex`; `b:complex`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff complex_ring (&0:int)`) THEN
      SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
               IN_UNIV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `complex_taylor_laurent klein_j P`]
      LAURENT_ORD) THEN
    ASM_REWRITE_TAC[COMPLEX_TAYLOR_LAURENT; FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    ASM_CASES_TAC
     `laurent_ord complex_ring (complex_taylor_laurent klein_j P) =
         &0:int` THEN
    ASM_REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM;
                    higher_complex_derivative;
                    complex_div; COMPLEX_MUL_LZERO] THEN
    ASM_CASES_TAC
     `&0:int <=
         laurent_ord complex_ring (complex_taylor_laurent klein_j P)` THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC) in
  let imfp_hom_nz = prove
   (`!(k:A ring) (l:B ring) f x.
       field k /\ field l /\ ring_homomorphism (k,l) f /\
       x IN ring_carrier k /\ ~(x = ring_0 k) ==> ~(f x = ring_0 l)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->B)(ring_mul k x (ring_inv k x)) = ring_1 l` MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL]) in
  prove
   (`!(n:num) (P:complex). ~(n = 0) /\ P IN upper_halfplane /\
    klein_j P = Cx(&0)
     ==> ?sg. (!M. M IN hnf_prim n
                   ==> ring_homomorphism(x0_function_field_full complex_ring n,
                                         laurent_field complex_ring) (sg M) /\
                       (!c. c IN ring_carrier complex_ring
                            ==> sg M (laurent_const complex_ring c) =
                                laurent_const complex_ring c) /\
                       sg M (modular_jq complex_ring) =
                       complex_taylor_laurent klein_j P /\
                       sg M (laurent_qexpand complex_ring n
                              (modular_jq complex_ring)) =
                       complex_taylor_laurent
                           (\z. klein_j(fractional_linear M z))
                           P) /\
              (!w. curve_place
               (complex_ring,x0_function_field_full complex_ring
                  n)
                     (laurent_const complex_ring) w /\
                   &0 < curve_ord (x0_function_field_full complex_ring n) w
                          (modular_jq complex_ring)
                   ==> ?M. M IN hnf_prim n /\
                           w = {y | y IN ring_carrier(x0_function_field_full
                                           complex_ring n) /\
                                    (y = ring_0(x0_function_field_full
                                                complex_ring n) \/
                                     &0 <= laurent_ord complex_ring (sg M y))})
                                         `,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `P:complex` imfp_tpos) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    MP_TAC(SPECL [`n:num`; `P:complex`] X0_FULL_POINT_EMBEDDINGS) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
            complex)#((1->num)->complex)->bool)` (X_CHOOSE_THEN
                `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
                    (((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 (LABEL_TAC "FH") (CONJUNCTS_THEN2 (LABEL_TAC "FC")
       (CONJUNCTS_THEN2 (LABEL_TAC "FJ")
        (CONJUNCTS_THEN2 (LABEL_TAC "S1") (LABEL_TAC "S2"))))))) THEN
    EXISTS_TAC
        `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
            complex)#((1->num)->complex)->bool)` THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_JQ_TRANSCENDENTAL) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN
    MP_TAC(SPEC `n:num` X0_FULL_SEPARABLE_OVER_JQ) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    SUBGOAL_THEN `ring_0(x0_function_field_full complex_ring n) =
                  ring_0(laurent_field complex_ring)` ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    ABBREV_TAC `l = x0_function_field_full complex_ring n` THEN
    ABBREV_TAC `K = subfield_generated l (modular_jq complex_ring INSERT
                     IMAGE (laurent_const complex_ring) (ring_carrier
                         complex_ring))` THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `field(l:(((1->num)->complex)#((1->num)->complex)->bool) ring)`
        ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 K = ring_0
        (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)` ASSUME_TAC
            THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `(modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)) SUBSET
       ring_carrier(l:(((1->num)->complex)#((1->num)->complex)->bool) ring)`
           ASSUME_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];
         ALL_TAC]
         THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o check
          (fun
          th ->
        concl th = `field_extension
            (complex_ring,l:(((1->num)->complex)#((1->num)->complex)->bool)
                ring)
                      (laurent_const complex_ring)`)) THEN
      SIMP_TAC[ring_monomorphism; ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier K /\
      (!c. c IN ring_carrier complex_ring
           ==> laurent_const complex_ring c IN ring_carrier K)` STRIP_ASSUME_TAC
               THENL
     [EXPAND_TAC "K" THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT;
          IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (complex_ring,K) (laurent_const complex_ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED
         THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(modular_jq complex_ring = ring_0
        (l:(((1->num)->complex)#((1->num)->complex)->bool) ring))` ASSUME_TAC
    THENL [ASM_SMT_TAC[transcendental_over; ALGEBRAIC_OVER_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (modular_jq complex_ring) IN ring_carrier
         (l:(((1->num)->complex)#((1->num)->complex)->bool) ring) /\
      ring_inv l (modular_jq complex_ring) IN ring_carrier K /\
      ring_inv K (modular_jq complex_ring) = ring_inv l (modular_jq
          complex_ring)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_inv K (modular_jq complex_ring) =
                    ring_inv (l:(((1->num)->complex)#((1->num)->complex)->bool)
                        ring) (modular_jq complex_ring)`
      ASSUME_TAC THENL
       [EXPAND_TAC "K" THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field_extension];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "S1" (MP_TAC o SPEC `M:mat2`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
        STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "NW" o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
    SUBGOAL_THEN
     `!M. M IN hnf_prim n
          ==> ring_homomorphism(l,laurent_field complex_ring) (sg M) /\
              (!y. y IN ring_carrier K ==> sg M y =
                  (fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                      num)->complex)#((1->num)->complex)->bool)) y) /\
              ~(w0 = {y | y IN ring_carrier l /\
                          (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                             ((sg:mat2->(((1->num)->complex)#((1->num)->
                                 complex)->bool)->(((1->num)->complex)#((1->
                                     num)->complex)->bool)) M y))})`
    (LABEL_TAC "PM") THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "S1" (MP_TAC o SPEC `M:mat2`) THEN
      USE_THEN "NW" (MP_TAC o SPEC `M:mat2`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!M. M IN hnf_prim n
          ==> ?e. 0 < e /\
                  curve_place (complex_ring,l) (laurent_const complex_ring)
                   {y | y IN ring_carrier l /\
                        (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                           ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                               bool)->(((1->num)->complex)#((1->num)->complex)->
                                   bool)) M y))} /\
                  ~(ring_inv l (modular_jq complex_ring) IN
                    {y | y IN ring_carrier l /\
                        (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                           (sg M y))}) /\
                  !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                      ==> laurent_ord complex_ring (sg M y) =
                          &e * curve_ord l
                            {y | y IN ring_carrier l /\
                                 (y = ring_0 l \/
                                  &0 <= laurent_ord complex_ring (sg M y))} y`
    (LABEL_TAC "WM") THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "PM" (STRIP_ASSUME_TAC o C MP (ASSUME `(M:mat2) IN hnf_prim n`) o
                     SPEC `M:mat2`) THEN
      MATCH_MP_TAC LAURENT_EMBEDDING_PLACE_INDEX THEN
          ASM_SIMP_TAC[FIELD_COMPLEX_RING; ETA_AX];
      ALL_TAC] THEN
    ABBREV_TAC `S = {w | curve_place (complex_ring,l) (laurent_const
        complex_ring) w /\
                         ~(ring_inv l (modular_jq complex_ring) IN w)}` THEN
    SUBGOAL_THEN
        `FINITE(S:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
            bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `modular_jq complex_ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
        S` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`complex_ring`;
          `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
              `laurent_const complex_ring`;
        `w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `ring_inv l
            (modular_jq complex_ring)`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`complex_ring`;
          `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
              `laurent_const complex_ring`;
        `w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `modular_jq
            complex_ring`] CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->complex)->
        bool) ring`; `laurent_const complex_ring`;
      `S:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->bool`;
          `\w:(((1->num)->complex)#((1->num)->complex)->bool)->bool. if w = w0
          then ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)
          else ring_1 l`;
      `\w:(((1->num)->complex)#((1->num)->complex)->bool)->bool. --(&1):int`]
          CURVE_PLACES_APPROX_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1] THEN
      UNDISCH_TAC `ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool)
          ring) = ring_0(laurent_field complex_ring)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[INT_NEG_NEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(((1->num)->complex)#((1->num)->complex)->bool)`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "AP"))) THEN
    USE_THEN "AP" (MP_TAC o C MP (ASSUME `(w0:(((1->num)->complex)#((1->num)->
        complex)->bool)->bool) IN S`) o
                   SPEC `w0:(((1->num)->complex)#((1->num)->complex)->bool)->
                       bool`) THEN
    REWRITE_TAC[] THEN SIMP_TAC[RING_SUB_RZERO; ASSUME `(f:(((1->num)->
        complex)#((1->num)->complex)->bool)) IN ring_carrier l`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!w. w IN S /\ ~(w = w0) ==> curve_ord l w (f:(((1->num)->
        complex)#((1->num)->complex)->bool)) = &0`
    (LABEL_TAC "O0") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "AP" (MP_TAC o C MP (ASSUME `(w:(((1->num)->complex)#((1->num)->
          complex)->bool)->bool) IN S`) o
                     SPEC `w:(((1->num)->complex)#((1->num)->complex)->bool)->
                         bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->
          complex)->bool) ring`; `laurent_const complex_ring`;
        `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `f:(((1->
            num)->complex)#((1->num)->complex)->bool)`] CURVE_ORD_SUB_1_POS)
                THEN
      UNDISCH_TAC `(w:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
          S` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[INT_LT_01];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `hnf_prim n`;
      `\M.
          (sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
              num)->complex)#((1->num)->complex)->bool)) M f`]
                  LAURENT_ORD_RING_PRODUCT_0)
                  THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_COMPLEX_RING; FINITE_HNF_PRIM] THEN
      X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "PM" (STRIP_ASSUME_TAC o C MP (ASSUME `(M:mat2) IN hnf_prim n`) o
          SPEC `M:mat2`) THEN
      USE_THEN "WM" (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC o
                     C MP (ASSUME `(M:mat2) IN hnf_prim n`) o SPEC `M:mat2`)
                         THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
        MATCH_MP_TAC imfp_hom_nz THEN EXISTS_TAC
            `l:(((1->num)->complex)#((1->num)->complex)->bool) ring` THEN
        ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
        SUBGOAL_THEN `laurent_ord complex_ring
            ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                num)->complex)#((1->num)->complex)->bool)) M f) =
            &e * curve_ord l {y | y IN ring_carrier l /\
               (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                     ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                         bool)->(((1->num)->complex)#((1->num)->complex)->bool))
                             M y))}
                                 (f:(((1->num)->complex)#((1->num)->complex)->
                                     bool))` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `curve_ord l {y | y IN ring_carrier l /\
               (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                     ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                         bool)->(((1->num)->complex)#((1->num)->complex)->bool))
                             M y))}
                                 (f:(((1->num)->complex)#((1->num)->complex)->
                                     bool)) = &0`
          (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
        USE_THEN "O0" MATCH_MP_TAC THEN EXPAND_TAC "S" THEN
        ONCE_REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN
    USE_THEN "S2" (MP_TAC o C MP (ASSUME
        `(f:(((1->num)->complex)#((1->num)->complex)->bool)) IN ring_carrier l`)
            o
                   SPEC `f:(((1->num)->complex)#((1->num)->complex)->bool)`)
                       THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
    ABBREV_TAC `N = algebra_norm(K,l) I
        (f:(((1->num)->complex)#((1->num)->complex)->bool))` THEN
    SUBGOAL_THEN `(N:(((1->num)->complex)#((1->num)->complex)->bool)) IN
        ring_carrier K` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]
         THEN
    SUBGOAL_THEN `~((N:(((1->num)->complex)#((1->num)->complex)->bool)) = ring_0
        K)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
       `~((fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
           complex)#((1->num)->complex)->bool))
               (N:(((1->num)->complex)#((1->num)->complex)->bool)) = ring_0
                   (laurent_field complex_ring))` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`;
        `K:(((1->num)->complex)#((1->num)->complex)->bool) ring`; `laurent_const
            complex_ring`;
      `fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
          complex)#((1->num)->complex)->bool)`; `modular_jq complex_ring`]
              LAURENT_EMBEDDING_PLACE_INDEX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `V = {y | y IN ring_carrier K /\
       (y = ring_0 K \/ &0 <= laurent_ord complex_ring
           ((fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
               complex)#((1->num)->complex)->bool)) y))}` THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `curve_ord K V
        (N:(((1->num)->complex)#((1->num)->complex)->bool)) = &0` ASSUME_TAC
            THENL
     [SUBGOAL_THEN `laurent_ord complex_ring
         ((fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
             complex)#((1->num)->complex)->bool))
                 (N:(((1->num)->complex)#((1->num)->complex)->bool))) =
                    &e * curve_ord K V N` MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((N:(((1->num)->complex)#((1->num)->complex)->bool)) =
            ring_0 K)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
      ASM_CASES_TAC `e = 0` THENL
       [UNDISCH_TAC `0 < e` THEN ASM_REWRITE_TAC[LT_REFL]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_inv l (modular_jq complex_ring) IN
        (V:(((1->num)->complex)#((1->num)->complex)->bool)->bool))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `~(ring_inv K (modular_jq complex_ring) IN
         (V:(((1->num)->complex)#((1->num)->complex)->bool)->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (complex_ring,K) (laurent_const complex_ring)
                    {y | y IN ring_carrier K /\ I y IN
                        (w0:(((1->num)->complex)#((1->num)->complex)->bool)->
                            bool)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC
         `l:(((1->num)->complex)#((1->num)->complex)->bool) ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; I_O_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`;
        `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`; `laurent_const
            complex_ring`;
      `modular_jq complex_ring`;
          `V:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `{y | y IN ring_carrier (K:(((1->num)->complex)#((1->num)->complex)->bool)
          ring) /\ I y IN
              (w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool)}`]
      CURVE_PLACE_TRANSCENDENTAL_ZERO_UNIQUE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> F) ==> ~(p ==> q)`) THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `curve_place (complex_ring,K) (laurent_const complex_ring)
          {y | y IN ring_carrier K /\ I y IN
              (w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool)}` THEN
        REWRITE_TAC[I_THM];
        UNDISCH_TAC `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool)
            IN S` THEN EXPAND_TAC "S" THEN
        SIMP_TAC[IN_ELIM_THM]];
      DISCH_THEN(ASSUME_TAC o SYM)] THEN
    MP_TAC(ISPECL [`complex_ring`; `K:(((1->num)->complex)#((1->num)->complex)->
        bool) ring`; `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
      `laurent_const complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)
          ->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)`; `V:(((1->
          num)->complex)#((1->num)->complex)->bool)->bool`; `f:(((1->num)->
          complex)#((1->num)->complex)->bool)`]
      CURVE_ORD_NORM) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
    ABBREV_TAC `TT = {w | curve_place (complex_ring,l) (laurent_const
        complex_ring) w /\
                         (!y. y IN ring_carrier K ==> (y IN w <=> y IN V))}`
                             THEN
    SUBGOAL_THEN `(TT:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
        bool) SUBSET S /\ w0 IN TT` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["TT"; "S"] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM]
         THEN
      CONJ_TAC THENL
       [X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
           STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv l (modular_jq complex_ring)`) THEN
        MP_TAC(ASSUME `~(ring_inv l (modular_jq complex_ring) IN
            (V:(((1->num)->complex)#((1->
            num)->complex)->bool)->bool))`) THEN
        MP_TAC(ASSUME `ring_inv l (modular_jq complex_ring) IN ring_carrier
            (K:(((1->num)->
            complex)#((1->num)->complex)->bool) ring)`) THEN
        MESON_TAC[];
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `y:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
            DISCH_TAC THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          aconv (lhs(concl th))
            `{y | y IN ring_carrier (K:(((1->num)->complex)#((1->num)->complex)
                ->
                bool) ring) /\ y IN (w0:(((1->num)->complex)#((1->num)->
                complex)->bool)->bool)}`)) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `K:(((1->num)->complex)#((1->num)->complex)->
        bool) ring`; `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
      `laurent_const complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)
          ->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)`; `V:(((1->
          num)->complex)#((1->num)->complex)->bool)->bool`; `w0:(((1->num)->
          complex)#((1->num)->complex)->bool)->bool`]
      CURVE_INERTIA_DEGREE_POS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
      UNDISCH_TAC `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
          TT` THEN EXPAND_TAC "TT" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_TAC THEN
    W(MP_TAC o INST [`{w0:(((1->num)->complex)#((1->num)->complex)->bool)->
        bool}`,`u:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
            bool`]
        o
      PART_MATCH (lhand o rand) ISUM_SUPERSET o rand o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN USE_THEN "O0" MATCH_MP_TAC
          THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(TT:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
          bool) SUBSET S` THEN
      UNDISCH_TAC `(x:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
          TT` THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ISUM_SING; INT_MUL_RID; INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC(ARITH_RULE `0 < x ==> ~(0 = x)`) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool) ring) =
          ring_0(laurent_field complex_ring)`)) THEN
    FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* CARD_IMAGE_LE_FACTOR                                                      *)
(* ------------------------------------------------------------------------- *)

let CARD_IMAGE_LE_FACTOR = prove
 (`!(f:A->B) (g:A->C) s.
     FINITE(IMAGE f s) /\
     (!x y. x IN s /\ y IN s /\ f x = f y ==> g x = g y)
     ==> FINITE(IMAGE g s) /\ CARD(IMAGE g s) <= CARD(IMAGE f s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (g:A->C) s = IMAGE (\u:B. g(@x:A. x IN s /\ f x = u)) (IMAGE f s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `c:C` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(f:A->B) x` THEN
      ABBREV_TAC `y = @y:A. y IN s /\ (f:A->B) y = f x` THEN
      SUBGOAL_THEN `(y:A) IN s /\ (f:A->B) y = f x` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC))) THEN
      ABBREV_TAC `y = @y:A. y IN s /\ (f:A->B) y = u` THEN
      SUBGOAL_THEN `(y:A) IN s /\ (f:A->B) y = u` STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[]]];
    ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE]]);;

(* ------------------------------------------------------------------------- *)
(* X0_J0_PLACES_LE                                                           *)
(* ------------------------------------------------------------------------- *)

let X0_J0_PLACES_LE =
  let imfp_orbw = prove
   (`!(n:num) (W:mat2->A) (x:mat2) (y:mat2).
       ~(n = 0) /\
       (!g. g IN group_carrier modular_group
            ==>
            W(hnfrep n
              (ring_matrix_mul integer_ring
               (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                              (ring_matrix_mul integer_ring g
                               (ring_matrix_mul integer_ring sl2_s sl2_t)))) =
                W(hnfrep n
                  (ring_matrix_mul integer_ring
                   (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                   g))) /\
       x IN group_carrier modular_group /\ y IN group_carrier modular_group /\
       {right_coset modular_group (congruence_subgroup_0 n) x,
        right_coset modular_group
            (right_coset modular_group (congruence_subgroup_0 n) x)
                (ring_matrix_mul integer_ring sl2_s sl2_t),
        right_coset modular_group
         (right_coset modular_group
          (right_coset modular_group (congruence_subgroup_0 n) x)
           (ring_matrix_mul integer_ring sl2_s sl2_t))
               (ring_matrix_mul integer_ring sl2_s sl2_t)} =
       {right_coset modular_group (congruence_subgroup_0 n) y,
        right_coset modular_group
            (right_coset modular_group (congruence_subgroup_0 n) y)
                (ring_matrix_mul integer_ring sl2_s sl2_t),
        right_coset modular_group
         (right_coset modular_group
          (right_coset modular_group (congruence_subgroup_0 n) y)
           (ring_matrix_mul integer_ring sl2_s sl2_t))
               (ring_matrix_mul integer_ring sl2_s sl2_t)}
       ==>
       W(hnfrep n
         (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) x))
             =
           W(hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
              y))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "W")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "O"))))) THEN
    SUBGOAL_THEN
     `!g h:mat2. g IN group_carrier modular_group /\
         h IN group_carrier modular_group
                 ==> right_coset modular_group
                     (right_coset modular_group (congruence_subgroup_0 n)
                     g)
                       h =
                       right_coset modular_group (congruence_subgroup_0 n)
                           (ring_matrix_mul integer_ring g h)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RIGHT_COSET_RIGHT_COSET; SL2Z_GROUP; GAMMA0_SUBSET_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset modular_group (congruence_subgroup_0 n) y IN
      {right_coset modular_group (congruence_subgroup_0 n) x,
       right_coset modular_group (congruence_subgroup_0 n)
           (ring_matrix_mul integer_ring x
            (ring_matrix_mul integer_ring sl2_s sl2_t)),
       right_coset modular_group (congruence_subgroup_0 n)
         (ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring x
           (ring_matrix_mul integer_ring sl2_s sl2_t))
               (ring_matrix_mul integer_ring sl2_s sl2_t))}`
    MP_TAC THENL
     [REMOVE_THEN "O" MP_TAC THEN
      ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ST_IN_SL2Z] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[GSYM DIAG_HNFREP_COSET_EQ; MAT2_MUL_IN_SL2Z;
                 MAT2_ST_IN_SL2Z] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ST_IN_SL2Z]) in
  prove
   (`!N. ~(N = 0)
         ==> FINITE
              {w | curve_place
               (complex_ring,x0_function_field_full complex_ring
                  N)
                     (laurent_const complex_ring) w /\
                   &0 < curve_ord (x0_function_field_full complex_ring N) w
                          (modular_jq complex_ring)} /\
             3 * CARD
              {w | curve_place
               (complex_ring,x0_function_field_full complex_ring
                  N)
                     (laurent_const complex_ring) w /\
                   &0 < curve_ord (x0_function_field_full complex_ring N) w
                          (modular_jq complex_ring)} <=
             CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                 2 * gamma0_nu3 N`,
    GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC
     `s0 = {w | curve_place (complex_ring,x0_function_field_full complex_ring N)
                  (laurent_const complex_ring) w /\
             &0 < curve_ord (x0_function_field_full complex_ring N) w
                    (modular_jq complex_ring)}` THEN
    MP_TAC MOEBIUS_ST_RHO THEN MP_TAC JINV_RHO_ZERO THEN
    ABBREV_TAC `rho = (--Cx(&1) + ii * Cx(sqrt(&3))) / Cx(&2)` THEN
    DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL [`N:num`; `rho:complex`] X0_J0_PLACE_POINT) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R"))) THEN
    SUBGOAL_THEN
     `!g:mat2. g IN group_carrier modular_group
       ==> {y | y IN ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2)
                         (ring_matrix_mul integer_ring g
                          (ring_matrix_mul integer_ring sl2_s sl2_t)))) y))} =
           {y | y IN ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2) g)) y))}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC X0_FULL_POINT_PLACE_GAMMA0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s0 SUBSET
      IMAGE
          (\g:mat2. {y | y IN ring_carrier(x0_function_field_full complex_ring
          N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2) g)) y))})
                         (group_carrier modular_group)`
    ASSUME_TAC THENL
     [EXPAND_TAC "s0" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
          DISCH_TAC THEN
      REMOVE_THEN "R" (MP_TAC o SPEC `w:(((1->num)->complex)#((1->num)->complex)
          ->
          bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:mat2` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`N:num`; `M:mat2`] DIAG_HNFREP_SURJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `g:mat2` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\g:mat2. {right_coset modular_group (congruence_subgroup_0 N) g,
         right_coset modular_group
             (right_coset modular_group (congruence_subgroup_0 N) g)
           (ring_matrix_mul integer_ring sl2_s sl2_t),
         right_coset modular_group
          (right_coset modular_group
           (right_coset modular_group (congruence_subgroup_0 N) g)
            (ring_matrix_mul integer_ring sl2_s sl2_t))
                (ring_matrix_mul integer_ring sl2_s sl2_t)}`;
      `\g:mat2.
          {y | y IN ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2) g)) y))}`;
      `group_carrier modular_group`] CARD_IMAGE_LE_FACTOR) THEN
    SUBGOAL_THEN
     `IMAGE (\g:mat2. {right_coset modular_group (congruence_subgroup_0 N) g,
         right_coset modular_group
             (right_coset modular_group (congruence_subgroup_0 N) g)
           (ring_matrix_mul integer_ring sl2_s sl2_t),
         right_coset modular_group
          (right_coset modular_group
           (right_coset modular_group (congruence_subgroup_0 N) g)
            (ring_matrix_mul integer_ring sl2_s sl2_t))
                (ring_matrix_mul integer_ring sl2_s sl2_t)})
                    (group_carrier modular_group) =
      {{x, right_coset modular_group x
        (ring_matrix_mul integer_ring sl2_s sl2_t),
        right_coset modular_group
            (right_coset modular_group x
             (ring_matrix_mul integer_ring sl2_s sl2_t))
                 (ring_matrix_mul integer_ring sl2_s sl2_t)} |
       x IN group_cosets modular_group (congruence_subgroup_0 N)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_cosets; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:mat2`; `b:mat2`] THEN BETA_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`N:num`; `\M:mat2. {y | y IN
          ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <= laurent_ord complex_ring (sg (M) y))}`; `a:mat2`;
                     `b:mat2`]
                     imfp_orbw) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(SPEC `N:num` GAMMA0_ST_ORBITS_COUNT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE (s0:((((1->num)->complex)#((1->num)->complex)->bool)->
        bool)->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET) o
      check (fun th -> is_binary "SUBSET" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE
     `!(b:num) (c:num). (a:num) <= b /\ b <= c /\ 3 * c = (d:num)
                        ==> 3 * a <= d`) THEN
    ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* JINV_I_1728                                                               *)
(* ------------------------------------------------------------------------- *)

let JINV_I_1728 = prove
 (`klein_j ii = Cx(&1728)`,
  SUBGOAL_THEN `ii IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]; ALL_TAC] THEN
  SUBGOAL_THEN `eisenstein_g 6 ii = Cx(&0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`6:num`; `ii`] EISENSTEIN_S) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    SUBGOAL_THEN `--inv ii = ii` SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_INV_II; COMPLEX_NEG_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN `ii pow 6 = --Cx(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `6 = 2 * 3`; GSYM COMPLEX_POW_POW;
                  COMPLEX_POW_II_2] THEN
      CONV_TAC COMPLEX_RING;
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `eisenstein_e 6 ii = Cx(&0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EISENSTEIN_E_EISENSTEIN_G; ARITH; complex_div;
                 COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_EISENSTEIN_E) THEN
  MP_TAC(SPEC `ii` MODULAR_DISCRIMINANT_NONZERO) THEN
  ASM_REWRITE_TAC[klein_j] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* MOEBIUS_S_I                                                               *)
(* ------------------------------------------------------------------------- *)

let MOEBIUS_S_I = prove
 (`ii IN upper_halfplane /\ fractional_linear sl2_s ii = ii /\
   ~(complex_derivative (fractional_linear sl2_s) ii = Cx(&0))`,
  SUBGOAL_THEN `ii IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[FRACTIONAL_LINEAR_S; COMPLEX_INV_II; COMPLEX_NEG_NEG]; ALL_TAC]
   THEN
  SUBGOAL_THEN `~(automorphy_factor sl2_s ii = Cx(&0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[JFAC_NONZERO_UHP; SL2Z_DET_POS; MAT2_S_IN_SL2Z];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring sl2_s = &1` SUBST1_TAC THENL
   [MP_TAC MAT2_S_IN_SL2Z THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[int_of_num_th] THEN
  UNDISCH_TAC `~(automorphy_factor sl2_s ii = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* X0_FULL_POINT_PLACE_GAMMA0_S                                              *)
(* ------------------------------------------------------------------------- *)

let X0_FULL_POINT_PLACE_GAMMA0_S =
  let imfq_hs = prove
   (`!(n:num) (g:mat2) (z:complex).
       ~(n = 0) /\ g IN group_carrier modular_group /\ z IN upper_halfplane
       ==>
       klein_j(fractional_linear
            (hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                                    (ring_matrix_mul integer_ring g sl2_s))) z)
                                        =
           klein_j(fractional_linear
                (hnfrep n
                 (ring_matrix_mul integer_ring
                  (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                  g))
                        (fractional_linear sl2_s z))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!(A:mat2) (B:mat2) (w:complex).
        A IN group_carrier modular_group /\
            &0 < ring_matrix_det integer_ring B /\ w IN upper_halfplane
        ==> klein_j(fractional_linear (ring_matrix_mul integer_ring A B) w) =
            klein_j(fractional_linear B w)`
    (LABEL_TAC "J") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `~(ring_matrix_det integer_ring (A:mat2) = &0)` ASSUME_TAC
      THENL
       [ASM_MESON_TAC[SL2Z_DET_POS; INT_LT_REFL]; ALL_TAC] THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_MUL_POS] THEN
      MATCH_MP_TAC KLEIN_J_FRACTIONAL_LINEAR THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear sl2_s z IN
        upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
                    MAT2_S_IN_SL2Z]; ALL_TAC] THEN
    ABBREV_TAC `X =
        ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
            (g:mat2)`
        THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
         (ring_matrix_mul integer_ring (g:mat2) sl2_s) =
      ring_matrix_mul integer_ring X sl2_s`
    SUBST1_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (sl2_s) = &1` ASSUME_TAC THENL
     [MP_TAC MAT2_S_IN_SL2Z THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (X:mat2) = &n` ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN
      UNDISCH_TAC `(g:mat2) IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INTEGER_MATRIX_DET_MUL;
               INTEGER_MATRIX_DET_MAT2] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring
        (ring_matrix_mul integer_ring (X:mat2) sl2_s) = &n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INT_MUL_RID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear (ring_matrix_mul integer_ring (X:mat2) sl2_s) z =
      fractional_linear X (fractional_linear sl2_s z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_LT_01];
      ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `X:mat2`] HNFREP) THEN
    MP_TAC(SPECL [`n:num`; `ring_matrix_mul integer_ring (X:mat2) sl2_s`]
           HNFREP) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `M = hnfrep n (X:mat2)` THEN
    ABBREV_TAC `M' =
        hnfrep n (ring_matrix_mul integer_ring (X:mat2) sl2_s)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h2:mat2` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h1:mat2` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (M:mat2) /\
        &0 < ring_matrix_det integer_ring (M':mat2)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HNF_DET_POS]; ALL_TAC] THEN
    REMOVE_THEN "J" (fun th ->
      MP_TAC(SPECL [`h2:mat2`; `M':mat2`; `z:complex`] th) THEN
      MP_TAC(SPECL [`h1:mat2`; `M:mat2`; `fractional_linear sl2_s z`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ring_matrix_mul integer_ring (X:mat2) sl2_s =
        ring_matrix_mul integer_ring h2 (M':mat2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(X:mat2) = ring_matrix_mul integer_ring h1 (M:mat2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(n:num) sg (g:mat2).
       ~(n = 0) /\ g IN group_carrier modular_group /\
       (!M. M IN hnf_prim n
            ==> ring_homomorphism(x0_function_field_full complex_ring n,
                                  laurent_field complex_ring) (sg M) /\
                (!c. c IN ring_carrier complex_ring
                     ==> sg M (laurent_const complex_ring c) =
                         laurent_const complex_ring c) /\
                sg M (modular_jq complex_ring) =
                complex_taylor_laurent klein_j
                  (ii) /\
                sg M (laurent_qexpand complex_ring n
                       (modular_jq complex_ring)) =
                complex_taylor_laurent (\z. klein_j(fractional_linear M z))
                  (ii))
       ==> {y | y IN ring_carrier(x0_function_field_full complex_ring n) /\
                (y = ring_0(x0_function_field_full complex_ring n) \/
                 &0 <= laurent_ord complex_ring
                         (sg
                          (hnfrep n
                           (ring_matrix_mul integer_ring
                            (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                                         g)) y))} =
           {y | y IN ring_carrier(x0_function_field_full complex_ring n) /\
                (y = ring_0(x0_function_field_full complex_ring n) \/
                 &0 <= laurent_ord complex_ring
                         (sg
                          (hnfrep n
                           (ring_matrix_mul integer_ring
                            (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                                         (ring_matrix_mul integer_ring g
                                             sl2_s))) y))}`,
    let imfp_ordeq2 =
      GEN_ALL(DISCH_ALL(CONJUNCT2(UNDISCH(SPEC_ALL X0_FULL_POINT_ORD_COMPOSE))))
          in
    REPEAT GEN_TAC THEN MP_TAC MOEBIUS_S_I THEN
    ABBREV_TAC `rho = ii` THEN
    STRIP_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "SG"))) THEN
    MP_TAC(SPECL [`n:num`; `g:mat2`] imfq_hs) THEN
    MP_TAC(SPECL [`n:num`; `g:mat2`] DIAG_HNFREP_PRIM) THEN
    MP_TAC(SPECL [`n:num`; `ring_matrix_mul integer_ring (g:mat2) sl2_s`]
           DIAG_HNFREP_PRIM) THEN
    ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z] THEN
    ABBREV_TAC
     `M =
         hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
              (g:mat2))` THEN
    ABBREV_TAC
     `M' =
         hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                       (ring_matrix_mul integer_ring (g:mat2) sl2_s))` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (M:mat2) /\
        &0 < ring_matrix_det integer_ring (M':mat2)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[HNF_PRIM_SUBSET; SUBSET; HNF_DET_POS]; ALL_TAC] THEN
    REMOVE_THEN "SG" (fun th ->
      MP_TAC(SPEC `M:mat2` th) THEN MP_TAC(SPEC `M':mat2` th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `fractional_linear sl2_s holomorphic_on
        upper_halfplane` ASSUME_TAC THENL
     [MP_TAC(SPEC `sl2_s` HOLOMORPHIC_ON_MOEBIUS) THEN
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[SL2Z_DET_POS; MAT2_S_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (fractional_linear sl2_s) upper_halfplane SUBSET
        upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
               MAT2_S_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN `!A:mat2. &0 < ring_matrix_det integer_ring A
                           ==> (\z. klein_j(fractional_linear A z))
                               holomorphic_on
                               upper_halfplane`
    ASSUME_TAC THENL
     [SIMP_TAC[HOLOMORPHIC_ON_MOEBIUS_COMPOSE; HOLOMORPHIC_ON_KLEIN_J];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_taylor_laurent klein_j rho =
      complex_taylor_laurent (klein_j o fractional_linear sl2_s) rho`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_EQ THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J; o_THM] THEN
      SIMP_TAC[KLEIN_J_FRACTIONAL_LINEAR; MAT2_S_IN_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `complex_taylor_laurent (\z. klein_j(fractional_linear (M':mat2) z)) rho =
      complex_taylor_laurent ((\z. klein_j(fractional_linear (M:mat2) z)) o
                              fractional_linear sl2_s) rho`
    ASSUME_TAC THENL
     [MATCH_MP_TAC COMPLEX_TAYLOR_LAURENT_EQ THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; o_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC imfp_ordeq2 THEN
    MAP_EVERY EXISTS_TAC
     [`upper_halfplane`; `klein_j`; `\z.
      klein_j(fractional_linear (M:mat2) z)`;
      `fractional_linear sl2_s`;
      `rho:complex`] THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_KLEIN_J; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* X0_JC_PLACE_POINT                                                         *)
(* ------------------------------------------------------------------------- *)

let X0_JC_PLACE_POINT =
  let imfq_xtr = prove
   (`!(k:A ring) (l:B ring) (h:A->B) x c.
       field_extension (k,l) h /\ transcendental_over (k,l) h x /\
       c IN ring_carrier k
       ==> transcendental_over (k,l) h (ring_sub l x (h c))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_TAC THEN
    UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) x` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = ring_add l (ring_sub l x ((h:A->B) c)) (h c)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(x:B) IN ring_carrier l` THEN
      UNDISCH_TAC `(h:A->B) c IN ring_carrier l` THEN RING_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_ADD THEN ASM_SIMP_TAC[ALGEBRAIC_OVER_IMAGE]) in
  let imfq_tpos = prove
   (`!(P:complex) (cj:complex). P IN upper_halfplane /\ klein_j P = cj
       ==> ring_sub (laurent_field complex_ring)
           (complex_taylor_laurent klein_j P)
             (laurent_const complex_ring cj) IN
           ring_carrier(laurent_field complex_ring) /\
           ~(ring_sub (laurent_field complex_ring)
               (complex_taylor_laurent klein_j P)
               (laurent_const complex_ring cj) =
             ring_0(laurent_field complex_ring)) /\
           &0 < laurent_ord complex_ring
                 (ring_sub (laurent_field complex_ring)
                   (complex_taylor_laurent klein_j P)
                   (laurent_const complex_ring cj))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `laurent_const complex_ring cj IN
                  ring_carrier(laurent_field complex_ring)` ASSUME_TAC THENL
     [SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
               IN_UNIV];
      ALL_TAC] THEN
    ABBREV_TAC `D = ring_sub (laurent_field complex_ring)
                      (complex_taylor_laurent klein_j P)
                      (laurent_const complex_ring cj)` THEN
    SUBGOAL_THEN `D IN ring_carrier(laurent_field complex_ring)` ASSUME_TAC
    THENL [EXPAND_TAC "D" THEN ASM_SIMP_TAC[RING_SUB; COMPLEX_TAYLOR_LAURENT];
           ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. laurent_coeff complex_ring i D =
          (if &0 <= i then higher_complex_derivative (num_of_int i) klein_j P /
                           Cx(&(FACT(num_of_int i)))
           else Cx(&0)) - (if i = &0 then cj else Cx(&0))`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "D" THEN REWRITE_TAC[ring_sub] THEN
      ASM_SIMP_TAC[LAURENT_COEFF_ADD; LAURENT_COEFF_NEG; RING_NEG;
                   COMPLEX_TAYLOR_LAURENT; FIELD_COMPLEX_RING] THEN
      SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
               IN_UNIV] THEN
      REWRITE_TAC[complex_sub] THEN REPEAT COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_NEG_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(D = ring_0(laurent_field complex_ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPEC `P:complex` COMPLEX_TAYLOR_LAURENT_JINV_TRANSCENDENTAL) THEN
      ASM_REWRITE_TAC[transcendental_over] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `complex_taylor_laurent klein_j P =
                    laurent_const complex_ring cj` SUBST1_TAC THENL
       [MP_TAC(ISPECL [`laurent_field complex_ring`;
                       `complex_taylor_laurent klein_j P`;
                       `laurent_const complex_ring cj`]
          RING_SUB_EQ_0) THEN
        ASM_REWRITE_TAC[COMPLEX_TAYLOR_LAURENT];
        ALL_TAC] THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE_GEN THEN
      SIMP_TAC[LAURENT_CONST; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
               IN_UNIV; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; TRIVIAL_RING_10];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `D:((1->num)->complex)#((1->num)->complex)
                                       ->bool`] LAURENT_ORD) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    ASM_CASES_TAC `laurent_ord complex_ring D = &0:int` THEN
    ASM_REWRITE_TAC[INT_LE_REFL; NUM_OF_INT_OF_NUM; higher_complex_derivative;
                    FACT; COMPLEX_DIV_1; COMPLEX_SUB_REFL] THEN
    ASM_CASES_TAC `&0:int <= laurent_ord complex_ring D` THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_REFL] THEN ASM_INT_ARITH_TAC) in
  let imfq_sfg = prove
   (`!(k:A ring) (l:B ring) (h:A->B) x c.
       field_extension (k,l) h /\ x IN ring_carrier l /\ c IN ring_carrier k
       ==> subfield_generated l
             (ring_sub l x (h c) INSERT IMAGE h (ring_carrier k)) =
           subfield_generated l (x INSERT IMAGE h (ring_carrier k))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l /\
                  field l` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l x ((h:A->B) c) IN ring_carrier l` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN `!s. ring_sub (subfield_generated l s) = ring_sub (l:B ring) /\
                      ring_add (subfield_generated l s) = ring_add l`
    ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ring_sub; SUBFIELD_GENERATED]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated l (x INSERT IMAGE (h:A->B)
                        (ring_carrier k))`; `x:B`; `(h:A->B) c`] RING_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[];
      SUBGOAL_THEN `x = ring_add l (ring_sub l x ((h:A->B) c)) (h c)`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
       [UNDISCH_TAC `(x:B) IN ring_carrier l` THEN
        UNDISCH_TAC `(h:A->B) c IN ring_carrier l` THEN RING_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated l (ring_sub l x ((h:A->B) c) INSERT
                        IMAGE h (ring_carrier k))`;
                     `ring_sub l x ((h:A->B) c)`; `(h:A->B) c`] RING_ADD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[]]) in
  let imfp_hom_nz = prove
   (`!(k:A ring) (l:B ring) f x.
       field k /\ field l /\ ring_homomorphism (k,l) f /\
       x IN ring_carrier k /\ ~(x = ring_0 k) ==> ~(f x = ring_0 l)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
        THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->B)(ring_mul k x (ring_inv k x)) = ring_1 l` MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL]) in
  prove
   (`!(n:num) (P:complex) (cj:complex). ~(n = 0) /\ P IN upper_halfplane /\
    klein_j P = cj
   ==> ?sg. (!M. M IN hnf_prim n
                 ==> ring_homomorphism(x0_function_field_full complex_ring n,
                                       laurent_field complex_ring) (sg M) /\
                     (!c. c IN ring_carrier complex_ring
                          ==> sg M (laurent_const complex_ring c) =
                              laurent_const complex_ring c) /\
                     sg M (modular_jq complex_ring) =
                     complex_taylor_laurent klein_j P /\
                     sg M (laurent_qexpand complex_ring n
                            (modular_jq complex_ring)) =
                     complex_taylor_laurent
                         (\z. klein_j(fractional_linear M z))
                         P) /\
            (!w. curve_place (complex_ring,x0_function_field_full complex_ring
                n)
                   (laurent_const complex_ring) w /\
                 &0 < curve_ord (x0_function_field_full complex_ring n) w
                        (ring_sub (x0_function_field_full complex_ring n)
                           (modular_jq complex_ring)
                           (laurent_const complex_ring cj))
                 ==> ?M. M IN hnf_prim n /\
                         w = {y | y IN ring_carrier(x0_function_field_full
                                         complex_ring n) /\
                                  (y = ring_0(x0_function_field_full
                                              complex_ring n) \/
                                   &0 <= laurent_ord complex_ring (sg M y))})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`P:complex`; `cj:complex`] imfq_tpos) THEN ASM_REWRITE_TAC[]
        THEN STRIP_TAC
        THEN
    MP_TAC(SPECL [`n:num`; `P:complex`] X0_FULL_POINT_EMBEDDINGS) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
            complex)#((1->num)->complex)->bool)` (X_CHOOSE_THEN
                `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
                    (((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 (LABEL_TAC "FH") (CONJUNCTS_THEN2 (LABEL_TAC "FC")
       (CONJUNCTS_THEN2 (LABEL_TAC "FJ")
        (CONJUNCTS_THEN2 (LABEL_TAC "S1") (LABEL_TAC "S2"))))))) THEN
    EXISTS_TAC
        `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
            complex)#((1->num)->complex)->bool)` THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_JQ_TRANSCENDENTAL) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_MODULAR_JQ) THEN
    MP_TAC(ISPECL [`complex_ring`; `n:num`] X0_FULL_SUBFIELD) THEN
    MP_TAC(SPEC `n:num` X0_FULL_FINITE_OVER_JQ) THEN
    MP_TAC(SPEC `n:num` X0_FULL_SEPARABLE_OVER_JQ) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    SUBGOAL_THEN `ring_0(x0_function_field_full complex_ring n) =
                  ring_0(laurent_field complex_ring)` ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full; SUBFIELD_GENERATED]; ALL_TAC] THEN
    ABBREV_TAC `l = x0_function_field_full complex_ring n` THEN
    ABBREV_TAC `K = subfield_generated l (modular_jq complex_ring INSERT
                     IMAGE (laurent_const complex_ring) (ring_carrier
                         complex_ring))` THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `field(l:(((1->num)->complex)#((1->num)->complex)->bool) ring)`
        ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 K = ring_0
        (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)` ASSUME_TAC
            THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `(modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)) SUBSET
       ring_carrier(l:(((1->num)->complex)#((1->num)->complex)->bool) ring)`
           ASSUME_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL [ASM_REWRITE_TAC[];
         ALL_TAC]
         THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o check
          (fun
          th ->
        concl th = `field_extension
            (complex_ring,l:(((1->num)->complex)#((1->num)->complex)->bool)
                ring)
                      (laurent_const complex_ring)`)) THEN
      SIMP_TAC[ring_monomorphism; ring_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `modular_jq complex_ring IN ring_carrier K /\
      (!c. c IN ring_carrier complex_ring
           ==> laurent_const complex_ring c IN ring_carrier K)` STRIP_ASSUME_TAC
               THENL
     [EXPAND_TAC "K" THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[IN_INSERT;
          IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (complex_ring,K) (laurent_const complex_ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED
         THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `laurent_const complex_ring cj IN ring_carrier
        (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)` ASSUME_TAC
            THENL
     [UNDISCH_TAC `(modular_jq complex_ring INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)) SUBSET
       ring_carrier(l:(((1->num)->complex)#((1->num)->complex)->bool) ring)`
           THEN
      REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; COMPLEX_RING_CLAUSES;
                  IN_UNIV] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `xj = ring_sub (l:(((1->num)->complex)#((1->num)->complex)->bool)
        ring) (modular_jq complex_ring)
                       (laurent_const complex_ring cj)` THEN
    SUBGOAL_THEN `ring_sub K (modular_jq complex_ring)
                    (laurent_const complex_ring cj) = (xj:(((1->num)->complex)#
                        ((1->num)->complex)->bool))`
    ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN EXPAND_TAC "xj" THEN
      REWRITE_TAC[ring_sub; SUBFIELD_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(xj:(((1->num)->complex)#((1->num)->complex)->bool)) IN
        ring_carrier K /\ (xj:(((1->num)->complex)#((1->num)->complex)->bool))
        IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUB THEN
        ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `ring_sub (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)
            (modular_jq complex_ring)
          (laurent_const complex_ring cj) = (xj:(((1->num)->complex)#((1->num)->
              complex)->bool))`)) THEN
        MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `transcendental_over (complex_ring,l)
                    (laurent_const complex_ring) (xj:(((1->num)->complex)#((1->
                        num)->complex)->bool))` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `ring_sub (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)
            (modular_jq complex_ring)
          (laurent_const complex_ring cj) = (xj:(((1->num)->complex)#((1->num)->
              complex)->bool))`)) THEN
      MATCH_MP_TAC imfq_xtr THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `subfield_generated l ((xj:(((1->num)->complex)#((1->num)->
        complex)->bool)) INSERT
       IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)) = K`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
        `ring_sub (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)
            (modular_jq complex_ring)
          (laurent_const complex_ring cj) = (xj:(((1->num)->complex)#((1->num)->
              complex)->bool))`)) THEN
      EXPAND_TAC "K" THEN MATCH_MP_TAC imfq_sfg THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
        num)->complex)#((1->num)->complex)->bool)) (xj:(((1->num)->complex)#
        ((1->num)->complex)->bool)) = ring_sub (laurent_field complex_ring)
        (complex_taylor_laurent klein_j P)
                (laurent_const complex_ring cj)` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_sub K (modular_jq complex_ring)
                    (laurent_const complex_ring cj) = (xj:(((1->num)->complex)#
                        ((1->num)->complex)->bool))`)) THEN
      USE_THEN "FH" (MP_TAC o SPECL [`modular_jq complex_ring`;
                     `laurent_const complex_ring cj`] o
        MATCH_MP RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `!M. M IN hnf_prim n ==> (sg:mat2->(((1->num)->complex)#((1->
        num)->complex)->bool)->(((1->num)->complex)#((1->num)->complex)->bool))
        M (xj:(((1->num)->complex)#((1->num)->complex)->bool)) = ring_sub
        (laurent_field complex_ring) (complex_taylor_laurent klein_j P)
                (laurent_const complex_ring cj)`
    ASSUME_TAC THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "S1" (MP_TAC o SPEC `M:mat2`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((xj:(((1->num)->complex)#((1->num)->complex)->bool)) =
        ring_0
        (l:(((1->num)->complex)#((1->num)->complex)->bool) ring))` ASSUME_TAC
    THENL [ASM_SMT_TAC[transcendental_over; ALGEBRAIC_OVER_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l ((xj:(((1->num)->complex)#((1->num)->complex)->bool))) IN
         ring_carrier
         (l:(((1->num)->complex)#((1->num)->complex)->bool) ring) /\
      ring_inv l ((xj:(((1->num)->complex)#((1->num)->complex)->bool))) IN
          ring_carrier K /\
      ring_inv K ((xj:(((1->num)->complex)#((1->num)->complex)->bool))) =
          ring_inv l ((xj:(((1->num)->complex)#((1->num)->complex)->bool)))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_inv K ((xj:(((1->num)->complex)#((1->num)->complex)->
         bool))) =
                    ring_inv (l:(((1->num)->complex)#((1->num)->complex)->bool)
                        ring) ((xj:(((1->num)->complex)#((1->num)->complex)->
                            bool)))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
          `subfield_generated l (modular_jq complex_ring INSERT
            IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)) =
           K`)) THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field_extension];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "S1" (MP_TAC o SPEC `M:mat2`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
        STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "NW" o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
    SUBGOAL_THEN
     `!M. M IN hnf_prim n
          ==> ring_homomorphism(l,laurent_field complex_ring) (sg M) /\
              (!y. y IN ring_carrier K ==> sg M y =
                  (fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                      num)->complex)#((1->num)->complex)->bool)) y) /\
              ~(w0 = {y | y IN ring_carrier l /\
                          (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                             ((sg:mat2->(((1->num)->complex)#((1->num)->
                                 complex)->bool)->(((1->num)->complex)#((1->
                                     num)->complex)->bool)) M y))})`
    (LABEL_TAC "PM") THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "S1" (MP_TAC o SPEC `M:mat2`) THEN
      USE_THEN "NW" (MP_TAC o SPEC `M:mat2`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!M. M IN hnf_prim n
          ==> ?e. 0 < e /\
                  curve_place (complex_ring,l) (laurent_const complex_ring)
                   {y | y IN ring_carrier l /\
                        (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                           ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                               bool)->(((1->num)->complex)#((1->num)->complex)->
                                   bool)) M y))} /\
                  ~(ring_inv l ((xj:(((1->num)->complex)#((1->num)->complex)->
                      bool))) IN
                    {y | y IN ring_carrier l /\
                        (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                           (sg M y))}) /\
                  !y. y IN ring_carrier l /\ ~(y = ring_0 l)
                      ==> laurent_ord complex_ring (sg M y) =
                          &e * curve_ord l
                            {y | y IN ring_carrier l /\
                                 (y = ring_0 l \/
                                  &0 <= laurent_ord complex_ring (sg M y))} y`
    (LABEL_TAC "WM") THENL
     [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "PM" (STRIP_ASSUME_TAC o C MP (ASSUME `(M:mat2) IN hnf_prim n`) o
                     SPEC `M:mat2`) THEN
      MATCH_MP_TAC LAURENT_EMBEDDING_PLACE_INDEX THEN
          ASM_SIMP_TAC[FIELD_COMPLEX_RING; ETA_AX];
      ALL_TAC] THEN
    ABBREV_TAC `S = {w | curve_place (complex_ring,l) (laurent_const
        complex_ring) w /\
                         ~(ring_inv l ((xj:(((1->num)->complex)#((1->num)->
                             complex)->bool))) IN w)}` THEN
    SUBGOAL_THEN
        `FINITE(S:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
            bool)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC CURVE_POLES_FINITE_TRANSCENDENTAL THEN
      EXISTS_TAC `(xj:(((1->num)->complex)#((1->num)->complex)->bool))` THEN
          ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
        S` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`complex_ring`;
          `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
              `laurent_const complex_ring`;
        `w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `ring_inv l
            ((xj:(((1->num)->complex)#((1->num)->complex)->bool)))`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`complex_ring`;
          `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
              `laurent_const complex_ring`;
        `w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `(xj:(((1->
            num)->complex)#((1->num)->complex)->bool))`] CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->complex)->
        bool) ring`; `laurent_const complex_ring`;
      `S:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->bool`;
          `\w:(((1->num)->complex)#((1->num)->complex)->bool)->bool. if w = w0
          then ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool) ring)
          else ring_1 l`;
      `\w:(((1->num)->complex)#((1->num)->complex)->bool)->bool. --(&1):int`]
          CURVE_PLACES_APPROX_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0; RING_1] THEN
      UNDISCH_TAC `ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool)
          ring) = ring_0(laurent_field complex_ring)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[INT_NEG_NEG] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(((1->num)->complex)#((1->num)->complex)->bool)`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "AP"))) THEN
    USE_THEN "AP" (MP_TAC o C MP (ASSUME `(w0:(((1->num)->complex)#((1->num)->
        complex)->bool)->bool) IN S`) o
                   SPEC `w0:(((1->num)->complex)#((1->num)->complex)->bool)->
                       bool`) THEN
    REWRITE_TAC[] THEN SIMP_TAC[RING_SUB_RZERO; ASSUME `(f:(((1->num)->
        complex)#((1->num)->complex)->bool)) IN ring_carrier l`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!w. w IN S /\ ~(w = w0) ==> curve_ord l w (f:(((1->num)->
        complex)#((1->num)->complex)->bool)) = &0`
    (LABEL_TAC "O0") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "AP" (MP_TAC o C MP (ASSUME `(w:(((1->num)->complex)#((1->num)->
          complex)->bool)->bool) IN S`) o
                     SPEC `w:(((1->num)->complex)#((1->num)->complex)->bool)->
                         bool`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `l:(((1->num)->complex)#((1->num)->
          complex)->bool) ring`; `laurent_const complex_ring`;
        `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`; `f:(((1->
            num)->complex)#((1->num)->complex)->bool)`] CURVE_ORD_SUB_1_POS)
                THEN
      UNDISCH_TAC `(w:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
          S` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[INT_LT_01];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `hnf_prim n`;
      `\M.
          (sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
              num)->complex)#((1->num)->complex)->bool)) M f`]
                  LAURENT_ORD_RING_PRODUCT_0)
                  THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_COMPLEX_RING; FINITE_HNF_PRIM] THEN
      X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      USE_THEN "PM" (STRIP_ASSUME_TAC o C MP (ASSUME `(M:mat2) IN hnf_prim n`) o
          SPEC `M:mat2`) THEN
      USE_THEN "WM" (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC o
                     C MP (ASSUME `(M:mat2) IN hnf_prim n`) o SPEC `M:mat2`)
                         THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
        MATCH_MP_TAC imfp_hom_nz THEN EXISTS_TAC
            `l:(((1->num)->complex)#((1->num)->complex)->bool) ring` THEN
        ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING];
        SUBGOAL_THEN `laurent_ord complex_ring
            ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->(((1->
                num)->complex)#((1->num)->complex)->bool)) M f) =
            &e * curve_ord l {y | y IN ring_carrier l /\
               (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                     ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                         bool)->(((1->num)->complex)#((1->num)->complex)->bool))
                             M y))}
                                 (f:(((1->num)->complex)#((1->num)->complex)->
                                     bool))` SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `curve_ord l {y | y IN ring_carrier l /\
               (y = ring_0 l \/ &0 <= laurent_ord complex_ring
                     ((sg:mat2->(((1->num)->complex)#((1->num)->complex)->
                         bool)->(((1->num)->complex)#((1->num)->complex)->bool))
                             M y))}
                                 (f:(((1->num)->complex)#((1->num)->complex)->
                                     bool)) = &0`
          (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
        USE_THEN "O0" MATCH_MP_TAC THEN EXPAND_TAC "S" THEN
        ONCE_REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN
    USE_THEN "S2" (MP_TAC o C MP (ASSUME
        `(f:(((1->num)->complex)#((1->num)->complex)->bool)) IN ring_carrier l`)
            o
                   SPEC `f:(((1->num)->complex)#((1->num)->complex)->bool)`)
                       THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
    ABBREV_TAC `N = algebra_norm(K,l) I
        (f:(((1->num)->complex)#((1->num)->complex)->bool))` THEN
    SUBGOAL_THEN `(N:(((1->num)->complex)#((1->num)->complex)->bool)) IN
        ring_carrier K` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]
         THEN
    SUBGOAL_THEN `~((N:(((1->num)->complex)#((1->num)->complex)->bool)) = ring_0
        K)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
       `~((fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
           complex)#((1->num)->complex)->bool))
               (N:(((1->num)->complex)#((1->num)->complex)->bool)) = ring_0
                   (laurent_field complex_ring))` THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`;
        `K:(((1->num)->complex)#((1->num)->complex)->bool) ring`; `laurent_const
            complex_ring`;
      `fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
          complex)#((1->num)->complex)->bool)`; `(xj:(((1->num)->complex)#((1->
              num)->complex)->bool))`]
              LAURENT_EMBEDDING_PLACE_INDEX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `V = {y | y IN ring_carrier K /\
       (y = ring_0 K \/ &0 <= laurent_ord complex_ring
           ((fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
               complex)#((1->num)->complex)->bool)) y))}` THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `curve_ord K V
        (N:(((1->num)->complex)#((1->num)->complex)->bool)) = &0` ASSUME_TAC
            THENL
     [SUBGOAL_THEN `laurent_ord complex_ring
         ((fb:(((1->num)->complex)#((1->num)->complex)->bool)->(((1->num)->
             complex)#((1->num)->complex)->bool))
                 (N:(((1->num)->complex)#((1->num)->complex)->bool))) =
                    &e * curve_ord K V N` MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((N:(((1->num)->complex)#((1->num)->complex)->bool)) =
            ring_0 K)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ] THEN
      ASM_CASES_TAC `e = 0` THENL
       [UNDISCH_TAC `0 < e` THEN ASM_REWRITE_TAC[LT_REFL]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_inv l ((xj:(((1->num)->complex)#((1->num)->complex)->
        bool))) IN
        (V:(((1->num)->complex)#((1->num)->complex)->bool)->bool))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `~(ring_inv K ((xj:(((1->num)->complex)#((1->num)->complex)->
         bool))) IN
         (V:(((1->num)->complex)#((1->num)->complex)->bool)->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (complex_ring,K) (laurent_const complex_ring)
                    {y | y IN ring_carrier K /\ I y IN
                        (w0:(((1->num)->complex)#((1->num)->complex)->bool)->
                            bool)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC
         `l:(((1->num)->complex)#((1->num)->complex)->bool) ring` THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; I_O_ID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`;
        `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`; `laurent_const
            complex_ring`;
      `(xj:(((1->num)->complex)#((1->num)->complex)->bool))`;
          `V:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `{y | y IN ring_carrier (K:(((1->num)->complex)#((1->num)->complex)->bool)
          ring) /\ I y IN
              (w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool)}`]
      CURVE_PLACE_TRANSCENDENTAL_ZERO_UNIQUE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> F) ==> ~(p ==> q)`) THEN CONJ_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `curve_place (complex_ring,K) (laurent_const complex_ring)
          {y | y IN ring_carrier K /\ I y IN
              (w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool)}` THEN
        REWRITE_TAC[I_THM];
        UNDISCH_TAC `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool)
            IN S` THEN EXPAND_TAC "S" THEN
        SIMP_TAC[IN_ELIM_THM]];
      DISCH_THEN(ASSUME_TAC o SYM)] THEN
    MP_TAC(ISPECL [`complex_ring`; `K:(((1->num)->complex)#((1->num)->complex)->
        bool) ring`; `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
      `laurent_const complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)
          ->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)`; `V:(((1->
          num)->complex)#((1->num)->complex)->bool)->bool`; `f:(((1->num)->
          complex)#((1->num)->complex)->bool)`]
      CURVE_ORD_NORM) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
    ABBREV_TAC `TT = {w | curve_place (complex_ring,l) (laurent_const
        complex_ring) w /\
                         (!y. y IN ring_carrier K ==> (y IN w <=> y IN V))}`
                             THEN
    SUBGOAL_THEN `(TT:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
        bool) SUBSET S /\ w0 IN TT` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["TT"; "S"] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM]
         THEN
      CONJ_TAC THENL
       [X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
           STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv l ((xj:(((1->num)->complex)#((1->
            num)->complex)->bool)))`) THEN
        MP_TAC(ASSUME `~(ring_inv l ((xj:(((1->num)->complex)#((1->num)->
            complex)->bool))) IN
            (V:(((1->num)->complex)#((1->
            num)->complex)->bool)->bool))`) THEN
        MP_TAC(ASSUME `ring_inv l ((xj:(((1->num)->complex)#((1->num)->complex)
            ->bool))) IN ring_carrier
            (K:(((1->num)->
            complex)#((1->num)->complex)->bool) ring)`) THEN
        MESON_TAC[];
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `y:(((1->num)->complex)#((1->num)->complex)->bool)` THEN
            DISCH_TAC THEN
        FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          aconv (lhs(concl th))
            `{y | y IN ring_carrier (K:(((1->num)->complex)#((1->num)->complex)
                ->
                bool) ring) /\ y IN (w0:(((1->num)->complex)#((1->num)->
                complex)->bool)->bool)}`)) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `K:(((1->num)->complex)#((1->num)->complex)->
        bool) ring`; `l:(((1->num)->complex)#((1->num)->complex)->bool) ring`;
      `laurent_const complex_ring`; `I:(((1->num)->complex)#((1->num)->complex)
          ->
          bool)->(((1->num)->complex)#((1->num)->complex)->bool)`; `V:(((1->
          num)->complex)#((1->num)->complex)->bool)->bool`; `w0:(((1->num)->
          complex)#((1->num)->complex)->bool)->bool`]
      CURVE_INERTIA_DEGREE_POS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
      UNDISCH_TAC `(w0:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
          TT` THEN EXPAND_TAC "TT" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_TAC THEN
    W(MP_TAC o INST [`{w0:(((1->num)->complex)#((1->num)->complex)->bool)->
        bool}`,`u:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
            bool`]
        o
      PART_MATCH (lhand o rand) ISUM_SUPERSET o rand o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[INT_ENTIRE] THEN DISJ2_TAC THEN USE_THEN "O0" MATCH_MP_TAC
          THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(TT:((((1->num)->complex)#((1->num)->complex)->bool)->bool)->
          bool) SUBSET S` THEN
      UNDISCH_TAC `(x:(((1->num)->complex)#((1->num)->complex)->bool)->bool) IN
          TT` THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ISUM_SING; INT_MUL_RID; INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC(ARITH_RULE `0 < x ==> ~(0 = x)`) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `ring_0 (l:(((1->num)->complex)#((1->num)->complex)->bool) ring) =
          ring_0(laurent_field complex_ring)`)) THEN
    FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* X0_J1728_PLACES_LE                                                        *)
(* ------------------------------------------------------------------------- *)

let X0_J1728_PLACES_LE =
  let imfq_orbs = prove
   (`!(n:num) (W:mat2->A) (x:mat2) (y:mat2).
       ~(n = 0) /\
       (!g. g IN group_carrier modular_group
            ==>
            W(hnfrep n
              (ring_matrix_mul integer_ring
               (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                              (ring_matrix_mul integer_ring g sl2_s))) =
                W(hnfrep n
                  (ring_matrix_mul integer_ring
                   (ring_mat2 (&n) (&0) (&0) (&1):mat2)
                   g))) /\
       x IN group_carrier modular_group /\ y IN group_carrier modular_group /\
       {right_coset modular_group (congruence_subgroup_0 n) x,
        right_coset modular_group
            (right_coset modular_group (congruence_subgroup_0 n) x)
          sl2_s} =
       {right_coset modular_group (congruence_subgroup_0 n) y,
        right_coset modular_group
            (right_coset modular_group (congruence_subgroup_0 n) y)
          sl2_s}
       ==>
       W(hnfrep n
         (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2) x))
             =
           W(hnfrep n
             (ring_matrix_mul integer_ring (ring_mat2 (&n) (&0) (&0) (&1):mat2)
              y))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "W")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "O"))))) THEN
    SUBGOAL_THEN
     `!g h:mat2. g IN group_carrier modular_group /\
         h IN group_carrier modular_group
                 ==> right_coset modular_group
                     (right_coset modular_group (congruence_subgroup_0 n)
                     g)
                       h =
                       right_coset modular_group (congruence_subgroup_0 n)
                           (ring_matrix_mul integer_ring g h)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RIGHT_COSET_RIGHT_COSET; SL2Z_GROUP; GAMMA0_SUBSET_SL2Z];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset modular_group (congruence_subgroup_0 n) y IN
      {right_coset modular_group (congruence_subgroup_0 n) x,
       right_coset modular_group (congruence_subgroup_0 n)
           (ring_matrix_mul integer_ring x sl2_s)}`
    MP_TAC THENL
     [REMOVE_THEN "O" MP_TAC THEN
      ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[GSYM DIAG_HNFREP_COSET_EQ; MAT2_MUL_IN_SL2Z;
                 MAT2_S_IN_SL2Z] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_S_IN_SL2Z]) in
  prove
   (`!N. ~(N = 0)
         ==> FINITE
              {w | curve_place
               (complex_ring,x0_function_field_full complex_ring
                  N)
                     (laurent_const complex_ring) w /\
                   &0 < curve_ord (x0_function_field_full complex_ring N) w
                          (ring_sub (x0_function_field_full complex_ring N)
                             (modular_jq complex_ring)
                             (laurent_const complex_ring (Cx(&1728))))} /\
             2 * CARD
              {w | curve_place
               (complex_ring,x0_function_field_full complex_ring
                  N)
                     (laurent_const complex_ring) w /\
                   &0 < curve_ord (x0_function_field_full complex_ring N) w
                          (ring_sub (x0_function_field_full complex_ring N)
                             (modular_jq complex_ring)
                             (laurent_const complex_ring (Cx(&1728))))} <=
             CARD (group_cosets modular_group (congruence_subgroup_0 N)) +
                 gamma0_nu2 N`,
    GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC
     `s0 = {w | curve_place (complex_ring,x0_function_field_full complex_ring N)
                  (laurent_const complex_ring) w /\
             &0 < curve_ord (x0_function_field_full complex_ring N) w
                    (ring_sub (x0_function_field_full complex_ring N)
                       (modular_jq complex_ring)
                       (laurent_const complex_ring (Cx(&1728))))}` THEN
    MP_TAC MOEBIUS_S_I THEN MP_TAC JINV_I_1728 THEN
    DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL [`N:num`; `ii`; `Cx(&1728)`] X0_JC_PLACE_POINT) THEN
        ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `sg:mat2->(((1->num)->complex)#((1->num)->complex)->bool)->
          (((1->num)->complex)#((1->num)->complex)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R"))) THEN
    SUBGOAL_THEN
     `!g:mat2. g IN group_carrier modular_group
       ==> {y | y IN ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2)
                         (ring_matrix_mul integer_ring g sl2_s)))
                         y))} =
           {y | y IN ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2) g)) y))}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC X0_FULL_POINT_PLACE_GAMMA0_S THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s0 SUBSET
      IMAGE
          (\g:mat2. {y | y IN ring_carrier(x0_function_field_full complex_ring
          N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2) g)) y))})
                         (group_carrier modular_group)`
    ASSUME_TAC THENL
     [EXPAND_TAC "s0" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
          DISCH_TAC THEN
      REMOVE_THEN "R" (MP_TAC o SPEC `w:(((1->num)->complex)#((1->num)->complex)
          ->
          bool)->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:mat2` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`N:num`; `M:mat2`] DIAG_HNFREP_SURJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:mat2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `g:mat2` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\g:mat2. {right_coset modular_group (congruence_subgroup_0 N) g,
         right_coset modular_group
             (right_coset modular_group (congruence_subgroup_0 N) g)
           sl2_s}`;
      `\g:mat2.
          {y | y IN ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <=
                     laurent_ord complex_ring
                         (sg (hnfrep N (ring_matrix_mul integer_ring (ring_mat2
                     (&N)
                     (&0) (&0) (&1):mat2) g)) y))}`;
      `group_carrier modular_group`] CARD_IMAGE_LE_FACTOR) THEN
    SUBGOAL_THEN
     `IMAGE (\g:mat2. {right_coset modular_group (congruence_subgroup_0 N) g,
         right_coset modular_group
             (right_coset modular_group (congruence_subgroup_0 N) g)
           sl2_s}) (group_carrier modular_group) =
      {{x, right_coset modular_group x sl2_s} |
       x IN group_cosets modular_group (congruence_subgroup_0 N)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_cosets; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`a:mat2`; `b:mat2`] THEN BETA_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`N:num`; `\M:mat2. {y | y IN
          ring_carrier(x0_function_field_full complex_ring N) /\
                (y = ring_0(x0_function_field_full complex_ring N) \/
                 &0 <= laurent_ord complex_ring (sg (M) y))}`; `a:mat2`;
                     `b:mat2`]
                     imfq_orbs) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(SPEC `N:num` GAMMA0_S_ORBITS_COUNT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE (s0:((((1->num)->complex)#((1->num)->complex)->bool)->
        bool)->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET) o
      check (fun th -> is_binary "SUBSET" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE
     `!(b:num) (c:num). (a:num) <= b /\ b <= c /\ 2 * c = (d:num)
                        ==> 2 * a <= d`) THEN
    ASM_SMT_TAC[]);;
