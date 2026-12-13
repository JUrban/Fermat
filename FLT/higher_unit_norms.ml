(* ========================================================================= *)
(* Norms of higher units at unramified primes, over FLT/localunitnorm.ml     *)
(* and FLT/heckechar.ml.                                                     *)
(*                                                                           *)
(* For number fields k, l, a homomorphism h : k -> l, a nonzero prime P of   *)
(* the integers of k and a prime W over P with ramification index 1, with    *)
(* the completions K_P = kp, L_W = lw and hw : K_P -> L_W:                   *)
(*                                                                           *)
(* HIGHER_UNITS_AT_NORM_UNRAMIFIED: the norm from L_W to K_P maps the higher *)
(* units U^(m) of L_W (higher_units_at) onto those of K_P.                   *)
(*                                                                           *)
(* HIGHER_UNITS_AT_DECOMPOSITION_PRODUCT_UNRAMIFIED: the product over the    *)
(* decomposition group D_W of the conjugates of each b in U^(m) of L_W is hw *)
(* a for some a in U^(m) of K_P, and each a in U^(m) of K_P arises so.       *)
(*                                                                           *)
(* HIGHER_UNITS_AT_DECOMPOSITION_PRODUCT_PRIME_JUMP: if D_W has prime order  *)
(* and one ramification jump t (the inertia groups of W^(t+1) and W^(t+2)    *)
(* are D_W and {I}) and t < n, then for each a in U^(n) of K_P, hw a is the  *)
(* product over D_W of the conjugates of some b in                           *)
(* U^(t + |D_W| (n - t)) of L_W.                                             *)
(*                                                                           *)
(* DECOMPOSITION_PRODUCT_FIXED_FIELD_TOWER: for k -> l                       *)
(* Galois with abelian group, subgroups H1 SUBSET H2 of D_W with fixed       *)
(* fields l1, l2, the primes w1, w2 under W and completions lw1, lw2: if the *)
(* image of c in lw1 is the product over D(l1/l2) of the conjugates of b,    *)
(* then the product over D(l1/k) of the conjugates of b is the image of      *)
(* the product over D(l2/k) of the conjugates of c.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 10 theorems of this file are kept.   *)

needs "FLT/localunitnorm.ml";;
needs "FLT/heckechar.ml";;
needs "ANT/decomposition_field.ml";;

(* ------------------------------------------------------------------------- *)
(* A lemma on higher units used by both theorems.                            *)
(* ------------------------------------------------------------------------- *)

let hu_val =
  let pu_val = prove
   (`!(R:C ring) (K:D ring) (g:C->D) (M:C->bool) (n:num) (y:D).
          DVR R /\ maximal_ideal R M /\ field_of_fractions (R,K) g
          ==> (y IN IMAGE g (principal_units R M n) <=>
               ring_unit K y /\ dedekind_valuation (R,K) g M y = &0 /\
               (y = ring_1 K \/
                &n <= dedekind_valuation (R,K) g M (ring_sub K y (ring_1 K))))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    MP_TAC(ISPECL [`R:C ring`; `K:D ring`; `g:C->D`; `M:C->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    MP_TAC(ISPECL [`R:C ring`; `K:D ring`; `g:C->D`; `M:C->bool`; `n:num`]
      DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "pw" o REWRITE_RULE[IN_IMAGE; IN_ELIM_THM] o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    DISCH_THEN(LABEL_TAC "un" o REWRITE_RULE[IN_IMAGE; IN_ELIM_THM] o
      GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[principal_units; IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `u:C`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(g:C->D) u IN ring_carrier K /\ ~(g u = ring_0 K) /\
        dedekind_valuation (R,K) g M (g u) = &0`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "un" (MP_TAC o SPEC `(g:C->D) u`) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `u:C` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      SUBGOAL_THEN
       `ring_sub K ((g:C->D) u) (ring_1 K) = g(ring_sub R u (ring_1 R))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_1]; ALL_TAC] THEN
      USE_THEN "pw" (MP_TAC o SPEC `ring_sub K ((g:C->D) u) (ring_1 K)`) THEN
      MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `ring_sub R (u:C) (ring_1 R)` THEN ASM_REWRITE_TAC[];
        SIMP_TAC[RING_SUB_EQ_0; RING_1;
                 ASSUME `(g:C->D) u IN ring_carrier K`] THEN
        CONV_TAC TAUT];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(y:D) IN ring_carrier K /\ ~(y = ring_0 K)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    USE_THEN "un" (MP_TAC o snd o EQ_IMP_RULE o SPEC `y:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:C`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    USE_THEN "pw" (MP_TAC o SPEC `ring_sub K ((g:C->D) u) (ring_1 K)`) THEN
    MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
      DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `u:C` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub R (u:C) (ring_1 R) = c`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_UNIT_IN_CARRIER] THEN
    ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET]) in
  prove
   (`!(r:A ring) (P:A->bool) (n:num) (y:(num->A->bool)#(num->A->bool)->bool).
          dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
          ==> (y IN higher_units_at r P n <=>
               ring_unit (fraction_ring(adic_completion_ring r P)) y /\
               dedekind_valuation
                (adic_completion_ring r P,fraction_ring(adic_completion_ring r
                  P))
                (ring_fractionate (adic_completion_ring r P)
                  {a | ring_regular (adic_completion_ring r P) a})
                (ideal_generated (adic_completion_ring r P)
                  (IMAGE (adic_completion_ring_map r P) P)) y = &0 /\
               (y = ring_1(fraction_ring(adic_completion_ring r P)) \/
                &n <= dedekind_valuation
                       (adic_completion_ring r P,
                        fraction_ring(adic_completion_ring r P))
                       (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ideal_generated (adic_completion_ring r P)
                         (IMAGE (adic_completion_ring_map r P) P))
                       (ring_sub (fraction_ring(adic_completion_ring r P)) y
                         (ring_1(fraction_ring(adic_completion_ring r P))))))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[higher_units_at] THEN
    MATCH_MP_TAC pu_val THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Norms of higher units in an unramified extension.                         *)
(* ------------------------------------------------------------------------- *)


let HIGHER_UNITS_AT_NORM_UNRAMIFIED =
  (* The inclusion half. *)
  let norm_incl = prove
   (`!k:A ring l:B ring h P W kp lw hw m.
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       kp = fraction_ring (adic_completion_ring (ring_of_integers k) P) /\
       lw = fraction_ring (adic_completion_ring (ring_of_integers l) W) /\
       hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h P W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> IMAGE (algebra_norm (kp,lw) hw)
             (higher_units_at (ring_of_integers l) W (m:num)) SUBSET
           higher_units_at (ring_of_integers k) P m`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers (k:A ring)) /\
      ~(P = {ring_0(ring_of_integers k)}) /\
      dedekind_domain(ring_of_integers (l:B ring)) /\
      ~(W = {ring_0(ring_of_integers l)})` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
        `W:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN
    ASM_SIMP_TAC[hu_val] THEN INTRO_TAC "yu yv ym" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
      `W:B->bool`] NUMBER_FIELD_COMPLETION_UNIT_VALUATION_NORM) THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:(num->B->bool)#(num->B->bool)->bool`
      o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
      `W:B->bool`; `m:num`;
      `y:(num->B->bool)#(num->B->bool)->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_NORM_CONGRUENCE) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; RING_UNIT_IN_CARRIER]) in
  (* Norms in a complete local ring by successive approximation. *)
  let poly2 = prove
   (`!(r:A ring) (p:(1->num)->A) (c:A).
          ring_polynomial r p /\ c IN ring_carrier r
          ==> ring_sub r (poly_eval r p c)
               (ring_add r (coeff 0 p) (ring_mul r (coeff 1 p) c)) IN
              ideal_generated r {ring_pow r c 2}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`; `c:A`;
                   `poly_deg r (p:(1->num)->A) + 1`] POLY_EVAL_COEFF) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(d:num) <= d + 1`] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0; RING_MUL; RING_POW;
                 COEFF_IN_CARRIER_ALT; ADD_CLAUSES;
                 ARITH_RULE `1 <= (d:num) + 1`; ARITH_RULE `1 + 1 = 2`] THEN
    ASM_SIMP_TAC[RING_POW_0; RING_POW_1; RING_MUL_RID;
                 COEFF_IN_CARRIER_ALT] THEN
    ASM_SIMP_TAC[RING_SUM; RING_MUL; COEFF_IN_CARRIER_ALT; RING_RULE
     `ring_sub r (ring_add r a (ring_add r b z)) (ring_add r a b) = z:A`] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_NUMSEG] THEN
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; COEFF_IN_CARRIER_ALT] THEN
    EXISTS_TAC
     `ring_mul r (coeff d (p:(1->num)->A)) (ring_pow r (c:A) (d - 2))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; COEFF_IN_CARRIER_ALT] THEN
    SUBGOAL_THEN
     `ring_pow r (c:A) d = ring_mul r (ring_pow r c 2) (ring_pow r c (d - 2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD;
                   ARITH_RULE `2 <= (d:num) ==> 2 + (d - 2) = d`];
      ASM_SIMP_TAC[RING_POW; COEFF_IN_CARRIER_ALT; RING_RULE
       `ring_mul r a (ring_mul r x y) = ring_mul r x (ring_mul r a y):A`]]) in
  let detpoly = prove
   (`!(r:A ring) (k:K->bool) (m:K->K->A) (c:A).
          FINITE k /\ (!i j. i IN k /\ j IN k ==> m i j IN ring_carrier r) /\
          c IN ring_carrier r
          ==> ring_sub r
               (ring_det r k
                 (\i j. ring_add r (if i = j then ring_1 r else ring_0 r)
                                   (ring_mul r c (m i j))))
               (ring_add r (ring_1 r) (ring_mul r c (ring_sum r k (\i. m i i))))
              IN ideal_generated r {ring_pow r c 2}`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `a = \(i:K) (j:K). poly_add r
            (poly_const r (if i = j then ring_1 r else ring_0 r))
            (poly_mul r (poly_const r ((m:K->K->A) i j)) (poly_var r one))` THEN
    SUBGOAL_THEN
     `!(i:K) (j:K). i IN k /\ j IN k
            ==> ring_polynomial r ((a:K->K->(1->num)->A) i j) /\
                coeff 0 (a i j) = (if i = j then ring_1 r else ring_0 r) /\
                coeff 1 (a i j) = (m:K->K->A) i j /\
                poly_eval r (a i j) c =
                ring_add r (if i = j then ring_1 r else ring_0 r)
                           (ring_mul r c (m i j))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "a" THEN
      SUBGOAL_THEN `(m:K->K->A) i j IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(i:K) = j` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_MUL; RING_0; RING_1;
        RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR; COEFF_POLY_ADD;
        COEFF_POLY_CONST; COEFF_POLY_LMUL; RING_POWERSERIES_VAR;
        COEFF_POLY_VAR; ARITH_EQ; RING_MUL_RZERO; RING_MUL_RID;
        RING_ADD_RZERO; RING_ADD_LZERO; POLY_EVAL_ADD; POLY_EVAL_MUL;
        POLY_EVAL_CONST; POLY_EVAL_VAR] THEN
      TRY(AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p:(1->num)->A. p IN ring_carrier (poly_ring r (:1)) <=>
                      ring_polynomial r p`
    ASSUME_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_det r k (\i j. ring_add r (if i = j then ring_1 r else ring_0 r)
                            (ring_mul r c ((m:K->K->A) i j))) =
      poly_eval r (ring_det (poly_ring r (:1)) k (a:K->K->(1->num)->A)) c`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`poly_ring r (:1):((1->num)->A)ring`; `r:A ring`;
        `\p:(1->num)->A. poly_eval r p c`; `k:K->bool`;
        `a:K->K->(1->num)->A`] RING_DET_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN MATCH_MP_TAC RING_DET_EQ THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `coeff 0 (ring_det (poly_ring r (:1)) k (a:K->K->(1->num)->A)) =
      ring_1 r`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`poly_ring r (:1):((1->num)->A)ring`; `r:A ring`;
        `(coeff 0):((1->num)->A)->A`; `k:K->bool`;
        `a:K->K->(1->num)->A`] RING_DET_HOMOMORPHISM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[POLY_RING_HOMOMORPHISM_COEFF_0]; ALL_TAC]
        THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_det (r:A ring) (k:K->bool)
                   (\i j:K. if i = j then ring_1 r else ring_0 r)`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_DET_I]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `coeff 1 (ring_det (poly_ring r (:1)) k (a:K->K->(1->num)->A)) =
      ring_sum r k (\i. (m:K->K->A) i i)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `a:K->K->(1->num)->A`]
        COEFF_1_RING_DET) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r c (ring_sum r k (\i. (m:K->K->A) i i)) =
      ring_mul r (ring_sum r k (\i. m i i)) c`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
      `ring_det (poly_ring r (:1)) k (a:K->K->(1->num)->A)`; `c:A`]
      poly2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `!p:(1->num)->A. p IN ring_carrier (poly_ring r (:1)) <=>
                   ring_polynomial r p` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th; RING_DET])) in
  let mm1 = prove
   (`!(r:A ring) (s:B ring) (h:A->B) (n:num) (w:num->B) (c:A) (x:B)
      (i:num) (j:num).
          ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
          c IN ring_carrier r /\ x IN ring_carrier s /\ j < n
          ==> mul_matrix (r,s) h n w
                (ring_add s (ring_1 s) (ring_mul s (h c) x)) i j =
              ring_add r (if i = j then ring_1 r else ring_0 r)
                         (ring_mul r c (mul_matrix (r,s) h n w x i j))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier s` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
       THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MUL_MATRIX_ADD; MUL_MATRIX_LMUL; RING_1; RING_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[MUL_MATRIX_SCALAR; RING_1]) in
  let cong2 = prove
   (`!(r:A ring) (s:B ring) (h:A->B) (n:num) (w:num->B) (c:A) (x:B).
          ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
          c IN ring_carrier r /\ x IN ring_carrier s
          ==> ring_sub r
               (algebra_norm (r,s) h
                 (ring_add s (ring_1 s) (ring_mul s (h c) x)))
               (ring_add r (ring_1 r)
                 (ring_mul r c (algebra_trace (r,s) h x)))
              IN ideal_generated r {ring_pow r c 2}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier s` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `n:num`; `w:num->B`;
      `ring_add s (ring_1 s) (ring_mul s ((h:A->B) c) x)`]
      ALGEBRA_NORM_FREE_BASIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `n:num`; `w:num->B`;
      `x:B`] ALGEBRA_TRACE_FREE_BASIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_det r {i:num | i < n}
        (mul_matrix (r,s) (h:A->B) n w
          (ring_add s (ring_1 s) (ring_mul s (h c) x))) =
      ring_det r {i:num | i < n}
        (\(i:num) (j:num). ring_add r (if i = j then ring_1 r else ring_0 r)
           (ring_mul r c (mul_matrix (r,s) h n w x i j)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[mm1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n}`;
      `mul_matrix (r,s) (h:A->B) n w x`; `c:A`] detpoly) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[MUL_MATRIX_IN_CARRIER];
      DISCH_THEN ACCEPT_TAC]) in
  let red = prove
   (`!(r:A ring) (s:B ring) (h:A->B) (n:num) (w:num->B) (b:A).
          ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
          b IN ring_carrier r
          ==> ?g. ring_homomorphism
                   (quotient_ring r (ideal_generated r {b}),
                    quotient_ring s (ideal_generated s {h b})) g /\
                  (!a. a IN ring_carrier r
                       ==> g(ring_coset r (ideal_generated r {b}) a) =
                           ring_coset s (ideal_generated s {h b}) (h a)) /\
                  free_basis
                   (quotient_ring r (ideal_generated r {b}),
                    quotient_ring s (ideal_generated s {h b})) g n
                   (ring_coset s (ideal_generated s {h b}) o w) /\
                  (!x. x IN ring_carrier s
                       ==> algebra_trace
                            (quotient_ring r (ideal_generated r {b}),
                             quotient_ring s (ideal_generated s {h b})) g
                            (ring_coset s (ideal_generated s {h b}) x) =
                           ring_coset r (ideal_generated r {b})
                            (algebra_trace (r,s) h x) /\
                           algebra_norm
                            (quotient_ring r (ideal_generated r {b}),
                             quotient_ring s (ideal_generated s {h b})) g
                            (ring_coset s (ideal_generated s {h b}) x) =
                           ring_coset r (ideal_generated r {b})
                            (algebra_norm (r,s) h x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `n:num`; `w:num->B`;
      `b:A`] FREE_BASIS_QUOTIENT_RING_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `g:(A->bool)->(B->bool)` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `g:(A->bool)->(B->bool)`;
      `ring_coset r (ideal_generated r {b:A})`;
      `ring_coset s (ideal_generated s {(h:A->B) b})`;
      `r:A ring`; `s:B ring`; `quotient_ring r (ideal_generated r {b:A})`;
      `quotient_ring s (ideal_generated s {(h:A->B) b})`;
      `n:num`; `w:num->B`; `x:B`] ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED];
      DISCH_THEN ACCEPT_TAC]) in
  let step0 = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (n:num) (b:num->B) (p:A) (t:A).
          ring_homomorphism(R,S) h /\ free_basis (R,S) h n b /\
          p IN ring_carrier R /\
          field (quotient_ring R (ideal_generated R {p})) /\
          field (quotient_ring S (ideal_generated S {h p})) /\
          FINITE (ring_carrier (quotient_ring S (ideal_generated S {h p}))) /\
          t IN ring_carrier R /\ ~(t IN ideal_generated R {p})
          ==> ?u. u IN ring_carrier S /\ ~(u IN ideal_generated S {h p}) /\
                  ring_sub R (algebra_norm (R,S) h u) t IN
                  ideal_generated R {p}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
      `p:A`] red) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`g:(A->bool)->(B->bool)`;
      `quotient_ring R (ideal_generated R {p:A})`;
      `quotient_ring S (ideal_generated S {(h:A->B) p})`]
      ALGEBRA_NORM_SURJECTIVE_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_coset R (ideal_generated R {p:A}) t IN
      IMAGE (algebra_norm (quotient_ring R (ideal_generated R {p}),
                           quotient_ring S (ideal_generated S {(h:A->B) p})) g)
            (ring_carrier (quotient_ring S (ideal_generated S {h p})) DELETE
             ring_0 (quotient_ring S (ideal_generated S {h p})))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[IN_DELETE] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0;
        RING_IDEAL_IDEAL_GENERATED; RING_COSET_EQ_IDEAL; IN_ELIM_THM] THEN
      EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `(y:B->bool) IN
      ring_carrier (quotient_ring S (ideal_generated S {(h:A->B) p}))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED;
      IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    UNDISCH_TAC
     `~(ring_coset S (ideal_generated S {(h:A->B) p}) u =
        ring_0 (quotient_ring S (ideal_generated S {h p})))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
      RING_COSET_EQ_IDEAL] THEN
    DISCH_TAC THEN EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub R (algebra_norm (R,S) (h:A->B) u) t IN
      ideal_generated R {p} <=>
      ring_coset R (ideal_generated R {p:A}) (algebra_norm (R,S) h u) =
      ring_coset R (ideal_generated R {p}) t`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_COSET_EQ THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; ALGEBRA_TRACE_NORM_IN_CARRIER];
      ASM_SIMP_TAC[]]) in
  let stepk = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (n:num) (b:num->B) (p:A) (k:num) (a:A).
          ring_homomorphism(R,S) h /\ free_basis (R,S) h n b /\
          p IN ring_carrier R /\
          field (quotient_ring R (ideal_generated R {p})) /\
          field (quotient_ring S (ideal_generated S {h p})) /\
          FINITE (ring_carrier (quotient_ring S (ideal_generated S {h p}))) /\
          1 <= k /\ a IN ring_carrier R
          ==> ?w. w IN ring_carrier S /\
                  ring_sub R
                   (algebra_norm (R,S) h
                     (ring_add S (ring_1 S) (ring_mul S (h(ring_pow R p k)) w)))
                   (ring_add R (ring_1 R) (ring_mul R (ring_pow R p k) a))
                  IN ideal_generated R {ring_pow R p (k + 1)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?j:num. (k:num) = j + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [EXISTS_TAC `(k:num) - 1` THEN UNDISCH_TAC `1 <= (k:num)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier R ==> (h:A->B) x IN ring_carrier S`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
      `p:A`] red) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`g:(A->bool)->(B->bool)`;
      `quotient_ring R (ideal_generated R {p:A})`;
      `quotient_ring S (ideal_generated S {(h:A->B) p})`]
      ALGEBRA_TRACE_SURJECTIVE_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_coset R (ideal_generated R {p:A}) a IN
      IMAGE (algebra_trace (quotient_ring R (ideal_generated R {p}),
                            quotient_ring S (ideal_generated S {(h:A->B) p})) g)
            (ring_carrier (quotient_ring S (ideal_generated S {h p})))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED;
        IN_ELIM_THM] THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `(y:B->bool) IN
      ring_carrier (quotient_ring S (ideal_generated S {(h:A->B) p}))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED;
      IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub R (algebra_trace (R,S) (h:A->B) w) a IN
      ideal_generated R {p}`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_sub R (algebra_trace (R,S) (h:A->B) w) a IN
        ideal_generated R {p} <=>
        ring_coset R (ideal_generated R {p:A}) (algebra_trace (R,S) h w) =
        ring_coset R (ideal_generated R {p}) a`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_COSET_EQ THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED;
          ALGEBRA_TRACE_NORM_IN_CARRIER];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
      `ring_pow R (p:A) ((j:num) + 1)`; `w:B`] cong2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `algebra_trace (R,S) (h:A->B) w IN ring_carrier R /\
      algebra_norm (R,S) h (ring_add S (ring_1 S)
        (ring_mul S (h(ring_pow R (p:A) ((j:num) + 1))) w)) IN ring_carrier R /\
      ring_pow R p (j + 1) IN ring_carrier R /\
      ring_pow R p j IN ring_carrier R`
    MP_TAC THENL
     [ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_ADD; RING_1;
        RING_MUL; RING_POW];
      ALL_TAC] THEN
    ABBREV_TAC `N = algebra_norm (R,S) (h:A->B) (ring_add S (ring_1 S)
        (ring_mul S (h(ring_pow R (p:A) ((j:num) + 1))) (w:B)))` THEN
    ABBREV_TAC `tr = algebra_trace (R,S) (h:A->B) (w:B)` THEN
    ABBREV_TAC `c = ring_pow R (p:A) ((j:num) + 1)` THEN
    ABBREV_TAC `q = ring_pow R (p:A) (j:num)` THEN
    DISCH_THEN(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_sub R N (ring_add R (ring_1 R) (ring_mul R c a)) =
      ring_add R (ring_sub R N (ring_add R (ring_1 R) (ring_mul R c tr)))
       (ring_mul R c (ring_sub R tr (a:A)))`
    SUBST1_TAC THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow R (p:A) (((j:num) + 1) + 1) =
                  ring_mul R (ring_mul R q p) p /\ c = ring_mul R q p`
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST_ALL_TAC) THENL
     [EXPAND_TAC "c" THEN EXPAND_TAC "q" THEN
      SIMP_TAC[RING_POW_ADD; RING_POW_1; ASSUME `(p:A) IN ring_carrier R`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW; RING_MUL; ring_divides;
      RING_SUB; RING_ADD; RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `z2:A` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_1;
      RING_POW];
      ALL_TAC] THEN
    EXISTS_TAC `ring_add R (ring_mul R (q:A) z1) z2` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
    ASM_REWRITE_TAC[]) in
  let lvlr = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (n:num) (b:num->B) (p:A) (k:num) (t:A).
          ring_homomorphism(R,S) h /\ free_basis (R,S) h n b /\
          p IN ring_carrier R /\
          field (quotient_ring R (ideal_generated R {p})) /\
          field (quotient_ring S (ideal_generated S {h p})) /\
          FINITE (ring_carrier (quotient_ring S (ideal_generated S {h p}))) /\
          1 <= k /\ t IN ring_carrier R /\
          ring_sub R t (ring_1 R) IN ideal_generated R {ring_pow R p k}
          ==> ?w. w IN ring_carrier S /\
                  ring_sub S w (ring_1 S) IN
                  ideal_generated S {h(ring_pow R p k)} /\
                  ring_sub R (algebra_norm (R,S) h w) t
                  IN ideal_generated R {ring_pow R p (k + 1)}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier R ==> (h:A->B) x IN ring_carrier S`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `?a:A. a IN ring_carrier R /\
      ring_sub R t (ring_1 R) = ring_mul R (ring_pow R (p:A) k) a`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_sub R (t:A) (ring_1 R) IN
        ideal_generated R {ring_pow R (p:A) k}` THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW; RING_SUB; RING_1;
        ring_divides];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
      `p:A`; `k:num`; `a:A`] stepk) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(h:A->B)(ring_pow R (p:A) k) IN ring_carrier S` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_add S (ring_1 S) (ring_mul S ((h:A->B)(ring_pow R (p:A) k)) w0)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_POW];
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW; RING_SUB; RING_1;
        RING_ADD; RING_MUL; ring_divides] THEN
      EXISTS_TAC `w0:B` THEN ASM_REWRITE_TAC[] THEN
      W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
      ASM_SIMP_TAC[RING_POW];
      SUBGOAL_THEN
       `ring_sub R (algebra_norm (R,S) (h:A->B) (ring_add S (ring_1 S)
          (ring_mul S (h(ring_pow R (p:A) k)) (w0:B)))) t =
        ring_sub R (algebra_norm (R,S) h (ring_add S (ring_1 S)
          (ring_mul S (h(ring_pow R p k)) w0)))
         (ring_add R (ring_1 R) (ring_sub R t (ring_1 R)))`
      SUBST1_TAC THENL
       [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
        ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_ADD; RING_1;
          RING_MUL; RING_POW];
        ASM_REWRITE_TAC[]]]) in
  let vstep = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (n:num) (b:num->B) (p:A) (k:num) (t:A)
      (u:B) (c:A).
       (!x. x IN ring_carrier R /\ ring_sub R x (ring_1 R) IN ideal_generated R
         {p}
            ==> ring_unit R x)
       ==> ring_homomorphism(R,S) h /\ free_basis (R,S) h n b /\
           p IN ring_carrier R /\
           field (quotient_ring R (ideal_generated R {p})) /\
           field (quotient_ring S (ideal_generated S {h p})) /\
           FINITE (ring_carrier (quotient_ring S (ideal_generated S {h p}))) /\
           1 <= k /\ t IN ring_carrier R /\ u IN ring_carrier S /\
           c IN ring_carrier R /\
           ring_sub R c (ring_1 R) IN ideal_generated R {ring_pow R p k} /\
           ring_mul R (algebra_norm (R,S) h u) c = t
           ==> ?u' c'. u' IN ring_carrier S /\ c' IN ring_carrier R /\
                       ring_sub S u' u IN ideal_generated S {h(ring_pow R p k)}
                         /\
                       ring_sub R c' (ring_1 R) IN
                       ideal_generated R {ring_pow R p (k + 1)} /\
                       ring_mul R (algebra_norm (R,S) h u') c' = t`,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "unit") THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!j x. 1 <= j /\ x IN ideal_generated R {ring_pow R (p:A) j}
                  ==> x IN ideal_generated R {p}` (LABEL_TAC "mono") THENL
    [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
     REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC)
       THEN
     UNDISCH_TAC `(x:A) IN ideal_generated R {ring_pow R p (1 + d)}` THEN
     ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
     REWRITE_TAC[ring_divides] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))) THEN
     ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul R (ring_pow R (p:A) d) y` THEN
     ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD; RING_POW_1; RING_MUL_ASSOC];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`; `p:A`;
                   `k:num`; `c:A`] lvlr) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `nw = algebra_norm (R,S) (h:A->B) w` THEN
    SUBGOAL_THEN `(nw:A) IN ring_carrier R` ASSUME_TAC THENL
    [EXPAND_TAC "nw" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]
      THEN
    SUBGOAL_THEN `ring_unit R (nw:A)` ASSUME_TAC THENL
    [USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `ring_sub R nw (ring_1 R) =
                   ring_add R (ring_sub R nw c) (ring_sub R c (ring_1 (R:A
                     ring)))`
     SUBST1_TAC THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]
       THEN
     CONJ_TAC THEN USE_THEN "mono" MATCH_MP_TAC THENL
     [EXISTS_TAC `k + 1`; EXISTS_TAC `k:num`] THEN
     ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
    EXISTS_TAC `ring_mul (S:B ring) u w` THEN
    EXISTS_TAC `ring_mul (R:A ring) c (ring_inv R nw)` THEN
    REPEAT CONJ_TAC THENL
    [ASM_SIMP_TAC[RING_MUL];
     ASM_SIMP_TAC[RING_MUL; RING_INV];
     SUBGOAL_THEN `ring_sub S (ring_mul S u w) u =
                   ring_mul S u (ring_sub S w (ring_1 (S:B ring)))` SUBST1_TAC
                     THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
       ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
     SUBGOAL_THEN `ring_sub R (ring_mul R c (ring_inv R nw)) (ring_1 R) =
                   ring_mul R (ring_neg R (ring_inv R nw)) (ring_sub R nw
                     (c:A))`
     SUBST1_TAC THENL
     [MP_TAC(ISPECL [`R:A ring`; `nw:A`] RING_MUL_RINV) THEN ASM_REWRITE_TAC[]
       THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])
        THEN
      W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
     MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
     ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_NEG; RING_INV];
     ASM_SIMP_TAC[ALGEBRA_NORM_MUL] THEN
     UNDISCH_TAC `ring_mul R (algebra_norm (R,S) (h:A->B) u) c = t` THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     TRANS_TAC EQ_TRANS
      `ring_mul R (ring_mul R (algebra_norm (R,S) (h:A->B) u) c)
                  (ring_mul R nw (ring_inv R nw))` THEN
     CONJ_TAC THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
      ASM_SIMP_TAC[RING_INV; ALGEBRA_TRACE_NORM_IN_CARRIER];
      ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_MUL;
                   ALGEBRA_TRACE_NORM_IN_CARRIER]]]) in
  let vseq = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (n:num) (b:num->B) (p:A) (m:num) (t:A).
       (!x. x IN ring_carrier R /\ ring_sub R x (ring_1 R) IN ideal_generated R
         {p}
            ==> ring_unit R x)
       ==> ring_homomorphism(R,S) h /\ free_basis (R,S) h n b /\
           p IN ring_carrier R /\
           field (quotient_ring R (ideal_generated R {p})) /\
           field (quotient_ring S (ideal_generated S {h p})) /\
           FINITE (ring_carrier (quotient_ring S (ideal_generated S {h p}))) /\
           1 <= m /\ t IN ring_carrier R /\
           ring_sub R t (ring_1 R) IN ideal_generated R {ring_pow R p m}
           ==> ?U. (!j. U j IN ring_carrier S /\
                        ring_sub S (U j) (ring_1 S) IN
                        ideal_generated S {h(ring_pow R p m)} /\
                        ring_sub R (algebra_norm (R,S) h (U j)) t IN
                        ideal_generated R {ring_pow R p (m + j)}) /\
                   (!j. ring_sub S (U(SUC j)) (U j) IN
                        ideal_generated S {h(ring_pow R p (m + j))})`,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "unit") THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier S` ASSUME_TAC THENL
    [UNDISCH_TAC `ring_homomorphism(R,S) (h:A->B)` THEN
     REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
       ASM_MESON_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `!j u c. u IN ring_carrier S /\ c IN ring_carrier R /\
        ring_sub R c (ring_1 R) IN ideal_generated R {ring_pow R p (m + j)} /\
        ring_mul R (algebra_norm (R,S) (h:A->B) u) c = t
        ==> ?u' c'. u' IN ring_carrier S /\ c' IN ring_carrier R /\
            ring_sub S u' u IN ideal_generated S {h(ring_pow R p (m + j))} /\
            ring_sub R c' (ring_1 R) IN ideal_generated R {ring_pow R p ((m + j)
              + 1)} /\
            ring_mul R (algebra_norm (R,S) h u') c' = t` MP_TAC THENL
    [REPEAT STRIP_TAC THEN
     MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
       `p:A`;
                    `m + j:num`; `t:A`; `u:B`; `c:A`] vstep) THEN
     ANTS_TAC THENL [USE_THEN "unit" ACCEPT_TAC; ALL_TAC] THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]];
     DISCH_THEN(X_CHOOSE_THEN `gu:num->B->A->B`
      (X_CHOOSE_THEN `gc:num->B->A->A` (LABEL_TAC "step")) o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    MP_TAC(prove_recursive_functions_exist num_RECURSION
     `(X:num->B#A) 0 = (ring_1 S,t) /\
      (!j. X(SUC j) = ((gu:num->B->A->B) j (FST(X j)) (SND(X j)),
                       (gc:num->B->A->A) j (FST(X j)) (SND(X j))))`) THEN
    DISCH_THEN(X_CHOOSE_THEN `X:num->B#A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `algebra_norm (R,S) (h:A->B) (ring_1 S) = ring_1 R` ASSUME_TAC
    THENL [MATCH_MP_TAC ALGEBRA_NORM_1 THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. FST((X:num->B#A) j) IN ring_carrier S /\ SND(X j) IN
      ring_carrier R /\
        ring_sub R (SND(X j)) (ring_1 R) IN ideal_generated R {ring_pow R p (m +
          j)} /\
        ring_mul R (algebra_norm (R,S) (h:A->B) (FST(X j))) (SND(X j)) = t`
    (LABEL_TAC "inv") THENL
    [INDUCT_TAC THENL
     [ASM_SIMP_TAC[ADD_CLAUSES; RING_1; FST; SND; RING_MUL_LID]; ALL_TAC] THEN
     ASM_REWRITE_TAC[FST; SND; ARITH_RULE `m + SUC j = (m + j) + 1`] THEN
     USE_THEN "step" (MP_TAC o SPECL [`j:num`; `FST((X:num->B#A) j)`;
                                      `SND((X:num->B#A) j)`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
     ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_sub S (FST((X:num->B#A)(SUC j))) (FST(X j)) IN
                      ideal_generated S {(h:A->B)(ring_pow R p (m + j))}`
    (LABEL_TAC "cau") THENL
    [GEN_TAC THEN ASM_REWRITE_TAC[FST] THEN
     USE_THEN "step" (MP_TAC o SPECL [`j:num`; `FST((X:num->B#A) j)`;
                                      `SND((X:num->B#A) j)`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]];
     ALL_TAC] THEN
    EXISTS_TAC `\j. FST((X:num->B#A) j)` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "cau" ACCEPT_TAC] THEN
    X_GEN_TAC `j:num` THEN USE_THEN "inv" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
    [SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
     [ASM_SIMP_TAC[FST; RING_SUB_REFL; RING_1; IN_RING_IDEAL_0;
                   RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
     SUBGOAL_THEN `ring_sub S (FST((X:num->B#A)(SUC j))) (ring_1 S) =
       ring_add S (ring_sub S (FST(X(SUC j))) (FST(X j)))
                  (ring_sub S (FST(X j)) (ring_1 S))` SUBST1_TAC THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
     MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
       ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
     REMOVE_THEN "cau" (MP_TAC o SPEC `j:num`) THEN
     FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
       IN_IDEAL_GENERATED_SING_EQ; RING_POW; ring_divides]) THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:B`
       STRIP_ASSUME_TAC)) THEN
     ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul S (ring_pow S ((h:A->B) p) j)
       x` THEN
     ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD; RING_MUL_ASSOC];
     USE_THEN "inv" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
     FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])
       THEN
     ABBREV_TAC `a = algebra_norm (R,S) (h:A->B) (FST((X:num->B#A) j))` THEN
     SUBGOAL_THEN `(a:A) IN ring_carrier R` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]
       THEN
     SUBGOAL_THEN `ring_sub R a (ring_mul R a (SND((X:num->B#A) j))) =
       ring_mul R (ring_neg R a) (ring_sub R (SND(X j)) (ring_1 R))` SUBST1_TAC
         THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_NEG]]]) in
  let vlim = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (n:num) (b:num->B) (p:A) (m:num) (t:A).
       (!x. x IN ring_carrier R /\ ring_sub R x (ring_1 R) IN ideal_generated R
         {p}
            ==> ring_unit R x) /\
       (!x. x IN ring_carrier R /\ (!j. x IN ideal_generated R {ring_pow R p j})
            ==> x = ring_0 R) /\
       (!v. (!j. v j IN ring_carrier S) /\
            (!j. ring_sub S (v(SUC j)) (v j) IN ideal_generated S {h(ring_pow R
              p j)})
            ==> ?a. a IN ring_carrier S /\
                    !j. ring_sub S a (v j) IN ideal_generated S {h(ring_pow R p
                      j)})
       ==> ring_homomorphism(R,S) h /\ free_basis (R,S) h n b /\
           p IN ring_carrier R /\
           field (quotient_ring R (ideal_generated R {p})) /\
           field (quotient_ring S (ideal_generated S {h p})) /\
           FINITE (ring_carrier (quotient_ring S (ideal_generated S {h p}))) /\
           1 <= m /\ t IN ring_carrier R /\
           ring_sub R t (ring_1 R) IN ideal_generated R {ring_pow R p m}
           ==> ?u. u IN ring_carrier S /\
                   ring_sub S u (ring_1 S) IN ideal_generated S {h(ring_pow R p
                     m)} /\
                   algebra_norm (R,S) h u = t`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unit")
      (CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "cpl"))) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!x:A. x IN ring_carrier R ==> (h:A->B) x IN ring_carrier S`
      ASSUME_TAC THENL
    [UNDISCH_TAC `ring_homomorphism(R,S) (h:A->B)` THEN
     SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `!i d z. z IN ideal_generated R {ring_pow R (p:A) (d + i)}
                  ==> z IN ideal_generated R {ring_pow R p i}` (LABEL_TAC
                    "monR") THENL
    [ONCE_REWRITE_TAC[ADD_SYM] THEN REPEAT GEN_TAC THEN
     ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW; ring_divides] THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:A`
       STRIP_ASSUME_TAC)) THEN
     ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul R (ring_pow R (p:A) d) x` THEN
     ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD; RING_MUL_ASSOC]; ALL_TAC]
       THEN
    SUBGOAL_THEN `!i d z. z IN ideal_generated S {(h:A->B)(ring_pow R p (d +
      i))}
                  ==> z IN ideal_generated S {h(ring_pow R p i)}` (LABEL_TAC
                    "monS") THENL
    [ONCE_REWRITE_TAC[ADD_SYM] THEN REPEAT GEN_TAC THEN
     FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
       IN_IDEAL_GENERATED_SING_EQ; RING_POW; ring_divides]) THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:B`
       STRIP_ASSUME_TAC)) THEN
     ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul S (ring_pow S ((h:A->B) p) d)
       x` THEN
     ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD; RING_MUL_ASSOC]; ALL_TAC]
       THEN
    SUBGOAL_THEN `!j x y. x IN ring_carrier S /\ y IN ring_carrier S /\
         ring_sub S x y IN ideal_generated S {(h:A->B)(ring_pow R p j)}
         ==> ring_sub R (algebra_norm (R,S) h x) (algebra_norm (R,S) h y) IN
             ideal_generated R {ring_pow R p j}` (LABEL_TAC "nc") THENL
    [REPEAT STRIP_TAC THEN
     MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
                    `ring_pow R (p:A) j`] red) THEN
     ASM_SIMP_TAC[RING_POW] THEN
     DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` (LABEL_TAC "nt" o last o
       CONJUNCTS)) THEN
     SUBGOAL_THEN `ring_coset S (ideal_generated S {(h:A->B)(ring_pow R p j)}) x
       =
                   ring_coset S (ideal_generated S {h(ring_pow R p j)}) y`
                     ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
     REMOVE_THEN "nt" (fun th -> MP_TAC(SPEC `x:B` th) THEN MP_TAC(SPEC `y:B`
       th)) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
     DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
     ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
       ALGEBRA_TRACE_NORM_IN_CARRIER];
     ALL_TAC] THEN
    REMOVE_THEN "unit" (fun th -> MP_TAC(MATCH_MP (SPECL [`R:A ring`; `S:B
      ring`; `h:A->B`;
      `n:num`; `b:num->B`; `p:A`; `m:num`; `t:A`] vseq) th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:num->B` (CONJUNCTS_THEN2 (LABEL_TAC "u")
      (LABEL_TAC "cau"))) THEN
    REMOVE_THEN "cpl" (MP_TAC o SPEC `U:num->B`) THEN ANTS_TAC THENL
    [USE_THEN "u" (fun th -> REWRITE_TAC[th]) THEN X_GEN_TAC `j:num` THEN
     USE_THEN "monS" MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
     USE_THEN "cau" (fun th -> REWRITE_TAC[th]);
     DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
       "lim")))] THEN
    EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [SUBGOAL_THEN `ring_sub S (a:B) (ring_1 S) =
       ring_add S (ring_sub S a ((U:num->B) m)) (ring_sub S (U m) (ring_1 S))`
         SUBST1_TAC THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
       ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `algebra_norm (R,S) (h:A->B) a`; `t:A`]
      RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN DISCH_THEN(SUBST1_TAC o
      SYM) THEN
    USE_THEN "sep" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN X_GEN_TAC `j:num`
      THEN
    SUBGOAL_THEN `ring_sub R (algebra_norm (R,S) (h:A->B) a) t =
      ring_add R (ring_sub R (algebra_norm (R,S) h a) (algebra_norm (R,S) h
        ((U:num->B) j)))
                 (ring_sub R (algebra_norm (R,S) h (U j)) t)` SUBST1_TAC THENL
    [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
     ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]
      THEN
    CONJ_TAC THENL
    [USE_THEN "nc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     USE_THEN "monR" MATCH_MP_TAC THEN EXISTS_TAC `m:num` THEN
       ASM_REWRITE_TAC[]]) in
  let v0 = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (n:num) (b:num->B) (p:A) (t:A).
       (!x. x IN ring_carrier R /\ ring_sub R x (ring_1 R) IN ideal_generated R
         {p}
            ==> ring_unit R x) /\
       (!x. x IN ring_carrier R /\ (!j. x IN ideal_generated R {ring_pow R p j})
            ==> x = ring_0 R) /\
       (!v. (!j. v j IN ring_carrier S) /\
            (!j. ring_sub S (v(SUC j)) (v j) IN ideal_generated S {h(ring_pow R
              p j)})
            ==> ?a. a IN ring_carrier S /\
                    !j. ring_sub S a (v j) IN ideal_generated S {h(ring_pow R p
                      j)})
       ==> ring_homomorphism(R,S) h /\ free_basis (R,S) h n b /\
           p IN ring_carrier R /\
           field (quotient_ring R (ideal_generated R {p})) /\
           field (quotient_ring S (ideal_generated S {h p})) /\
           FINITE (ring_carrier (quotient_ring S (ideal_generated S {h p}))) /\
           local_ring R /\ maximal_ideal R (ideal_generated R {p}) /\
           local_ring S /\ maximal_ideal S (ideal_generated S {h p}) /\
           ring_unit R t
           ==> ?u. ring_unit S u /\ algebra_norm (R,S) h u = t`,
    REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "vh") THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier S` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(R,S) (h:A->B)` THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `~((t:A) IN ideal_generated R {p})` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:A ring`; `ideal_generated R {p:A}`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
      `p:A`; `t:A`] step0) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit S (u0:B)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((u0:B) IN ideal_generated S {(h:A->B) p})` THEN
      MP_TAC(ISPECL [`S:B ring`; `ideal_generated S {(h:A->B) p}`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit R (algebra_norm (R,S) (h:A->B) u0)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `R:A ring`; `S:B ring`; `u0:B`]
        ALGEBRA_NORM_UNIT) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub R (ring_mul R t (ring_inv R
        (algebra_norm (R,S) (h:A->B) u0))) (ring_1 R) IN ideal_generated R {p}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_sub R (ring_mul R t (ring_inv R
         (algebra_norm (R,S) (h:A->B) u0))) (ring_1 R) =
       ring_mul R (ring_neg R (ring_sub R (algebra_norm (R,S) h u0) t))
         (ring_inv R (algebra_norm (R,S) h u0))` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(MATCH_MP RING_MUL_RINV
          (ASSUME `ring_unit R (algebra_norm (R,S) (h:A->B) u0)`))] THEN
        MATCH_MP_TAC(RING_RULE
         `ring_sub (r:C ring) (ring_mul r t i) (ring_mul r n i) =
          ring_mul r (ring_neg r (ring_sub r n t)) i`) THEN
        ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; RING_INV; IN_RING_IDEAL_NEG]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A ring`; `S:B ring`; `h:A->B`; `n:num`; `b:num->B`;
      `p:A`; `1`; `ring_mul R t (ring_inv R (algebra_norm (R,S) (h:A->B) u0))`]
      vlim) THEN
    REMOVE_THEN "vh" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[LE_REFL; RING_POW_1; RING_MUL; RING_INV; RING_UNIT_IN_CARRIER]
      THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit S (w:B)` ASSUME_TAC THENL
     [SUBGOAL_THEN `w:B = ring_add S (ring_1 S) (ring_sub S w (ring_1 S))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `(x:C) = ring_add (r:C ring) (ring_1 r) (ring_sub r x (ring_1 r))`)
           THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
      UNDISCH_TAC `ring_sub S (w:B) (ring_1 S) IN ideal_generated S {(h:A->B)
        p}` THEN
      MP_TAC(ISPECL [`S:B ring`; `ideal_generated S {(h:A->B) p}`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul S (u0:B) w` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; ALGEBRA_NORM_MUL; RING_UNIT_IN_CARRIER] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     `ring_mul R t (ring_mul R (algebra_norm (R,S) (h:A->B) u0)
        (ring_inv R (algebra_norm (R,S) h u0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul (r:C ring) n (ring_mul r t i) = ring_mul r t (ring_mul r n i)`)
         THEN
      ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
      ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_UNIT_IN_CARRIER]]) in
  (* The completions at P and W. *)
  let setup = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> (?b:num->num->B->bool.
              free_basis
               (adic_completion_ring (ring_of_integers k) P,
                adic_completion_ring (ring_of_integers l) W)
               (adic_completion_ring_hom (ring_of_integers l) W h)
               (residue_degree (ring_of_integers k,ring_of_integers l) h W)
               b) /\
           (!x:num->B->bool.
              x IN ring_carrier (adic_completion_ring (ring_of_integers l) W)
              ==> algebra_norm
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                    fraction_ring(adic_completion_ring (ring_of_integers l) W))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h P W)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) W)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) W) a}
                     x) =
                  ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) P) a}
                   (algebra_norm
                     (adic_completion_ring (ring_of_integers k) P,
                      adic_completion_ring (ring_of_integers l) W)
                     (adic_completion_ring_hom (ring_of_integers l) W h) x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_monomorphism (ring_of_integers (k:A ring),ring_of_integers (l:B
       ring))
        (h:A->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
        `ring_of_integers (l:B ring)`; `h:A->B`; `W:B->bool`; `P:A->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                     ARITH_RULE `1 <= (n:num) ==> ~(n = 0)`];
        ASM_REWRITE_TAC[MULT_CLAUSES] THEN
        DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool`
          (fun th -> EXISTS_TAC `b:num->num->B->bool` THEN
                     ACCEPT_TAC(CONJUNCT1 th)))];
      X_GEN_TAC `x:num->B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
        `ring_of_integers (l:B ring)`; `h:A->B`; `W:B->bool`; `P:A->bool`;
        `x:num->B->bool`] DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                     ARITH_RULE `1 <= (n:num) ==> ~(n = 0)`];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]]) in
  let resfin = prove
   (`!(l:B ring) (W:B->bool).
       number_field l /\ prime_ideal (ring_of_integers l) W /\
       ~(W = {ring_0 l})
       ==> field
            (quotient_ring (adic_completion_ring (ring_of_integers l) W)
             (ideal_generated (adic_completion_ring (ring_of_integers l) W)
               (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W))) /\
           FINITE (ring_carrier
            (quotient_ring (adic_completion_ring (ring_of_integers l) W)
             (ideal_generated (adic_completion_ring (ring_of_integers l) W)
               (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `dedekind_domain (ring_of_integers (l:B ring)) /\
                  ~(W = {ring_0 (ring_of_integers l)})` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `W:B->bool`]
      DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_RING_FIELDNESS th;
                                     MATCH_MP ISOMORPHIC_RING_FINITENESS th])
                                       THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `maximal_ideal (ring_of_integers (l:B ring)) W`
      ASSUME_TAC THENL
       [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]];
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let unif = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> ?q:num->A->bool.
             q IN ring_carrier (adic_completion_ring (ring_of_integers k) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers k) P) {q} =
             ideal_generated (adic_completion_ring (ring_of_integers k) P)
              (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              {adic_completion_ring_hom (ring_of_integers l) W h q} =
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W)`,
    (REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC)) THEN
    (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `P:A->bool`; `W:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)))))) THEN
    (MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `P:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN
      `(a:A) IN ring_carrier (ring_of_integers k)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (MATCH_MP RING_IDEAL_IMP_SUBSET
       (MATCH_MP PRIME_IMP_RING_IDEAL
         (ASSUME `prime_ideal (ring_of_integers (k:A ring)) P`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `~((a:A) = ring_0 (ring_of_integers k))`
      ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((a:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `2:num`]
        RING_IDEAL_IDEAL_POW) THEN
      SIMP_TAC[ring_ideal];
      ALL_TAC]) THEN
    (SUBGOAL_THEN `(h:A->B) a IN W` ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (h:A->B) P SUBSET W` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
      `(h:A->B) a IN ring_carrier (ring_of_integers l)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (MATCH_MP RING_IDEAL_IMP_SUBSET
       (MATCH_MP PRIME_IMP_RING_IDEAL
         (ASSUME `prime_ideal (ring_of_integers (l:B ring)) W`)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
      `~((h:A->B) a = ring_0 (ring_of_integers l))` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism (ring_of_integers (k:A ring),
                     ring_of_integers (l:B ring)) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_HOMOMORPHISM_0) THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((a:A) = ring_0 (ring_of_integers k))` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
      `~((h:A->B) a IN ideal_pow (ring_of_integers l) W 2)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `W:B->bool`;
        `(h:A->B) a`; `2:num`] DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
        `ring_of_integers (l:B ring)`; `h:A->B`; `W:B->bool`; `a:A`]
        IDEAL_VALUATION_HOMOMORPHIC_IMAGE_SING) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `a:A`;
        `2:num`] DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `ring_of_integers (l:B ring)`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)) THEN
    (EXISTS_TAC
      `adic_completion_ring_map (ring_of_integers (k:A ring)) P (a:A)` THEN
    ASM_SIMP_TAC[]) THEN
    (ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_UNIFORMIZER]) THEN
    (MATCH_MP_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
      (CONJUNCT1(REWRITE_RULE[ring_homomorphism]
       (MATCH_MP RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP
        (MATCH_MP PRIME_IMP_RING_IDEAL
          (ASSUME `prime_ideal (ring_of_integers (k:A ring)) P`)))))) THEN
    ASM_REWRITE_TAC[])) in
  let loc = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> ?(q:num->A->bool) (b:num->num->B->bool).
             q IN ring_carrier (adic_completion_ring (ring_of_integers k) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers k) P) {q} =
             ideal_generated (adic_completion_ring (ring_of_integers k) P)
              (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              {adic_completion_ring_hom (ring_of_integers l) W h q} =
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W) /\
             ring_homomorphism
              (adic_completion_ring (ring_of_integers k) P,
               adic_completion_ring (ring_of_integers l) W)
              (adic_completion_ring_hom (ring_of_integers l) W h) /\
             free_basis
              (adic_completion_ring (ring_of_integers k) P,
               adic_completion_ring (ring_of_integers l) W)
              (adic_completion_ring_hom (ring_of_integers l) W h)
              (residue_degree (ring_of_integers k,ring_of_integers l) h W) b /\
             field (quotient_ring (adic_completion_ring (ring_of_integers k) P)
               (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 {q})) /\
             field (quotient_ring (adic_completion_ring (ring_of_integers l) W)
               (ideal_generated (adic_completion_ring (ring_of_integers l) W)
                 {adic_completion_ring_hom (ring_of_integers l) W h q})) /\
             FINITE (ring_carrier
              (quotient_ring (adic_completion_ring (ring_of_integers l) W)
               (ideal_generated (adic_completion_ring (ring_of_integers l) W)
                 {adic_completion_ring_hom (ring_of_integers l) W h q})))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      MP_TAC(MATCH_MP setup th) THEN MP_TAC(MATCH_MP unif th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num->A->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:num->num->B->bool`)
      (K ALL_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
      `W:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))
       THEN
    SUBGOAL_THEN `~(W = {ring_0 (l:B ring)})` ASSUME_TAC THENL
     [UNDISCH_TAC `~(W = {ring_0 (ring_of_integers (l:B ring))})` THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`q:num->A->bool`; `b:num->num->B->bool`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[resfin] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `ring_of_integers (l:B ring)`; `h:A->B`; `P:A->bool`; `W:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      SIMP_TAC[]]) in
  let vdis = prove
   (`!(R:A ring) (S:B ring) (h:A->B) (p:A).
       ring_homomorphism(R,S) h /\ p IN ring_carrier R /\
       local_ring R /\ maximal_ideal R (ideal_generated R {p}) /\
       adically_complete R (ideal_generated R {p}) /\
       adically_complete S (ideal_generated S {h p})
       ==> (!x. x IN ring_carrier R /\ ring_sub R x (ring_1 R) IN
         ideal_generated R {p}
                ==> ring_unit R x) /\
           (!x. x IN ring_carrier R /\ (!j. x IN ideal_generated R {ring_pow R p
             j})
                ==> x = ring_0 R) /\
           (!v. (!j. v j IN ring_carrier S) /\
                (!j. ring_sub S (v(SUC j)) (v j) IN ideal_generated S
                  {h(ring_pow R p j)})
                ==> ?a. a IN ring_carrier S /\
                        !j. ring_sub S a (v j) IN ideal_generated S {h(ring_pow
                          R p j)})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier S` ASSUME_TAC THENL
    [UNDISCH_TAC `ring_homomorphism(R,S) (h:A->B)` THEN
     ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
    [REPEAT STRIP_TAC THEN
     SUBGOAL_THEN `x:A = ring_add R (ring_1 R) (ring_sub R x (ring_1 R))`
       SUBST1_TAC THENL
     [W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
     UNDISCH_TAC `ring_sub R x (ring_1 R) IN ideal_generated R {p:A}` THEN
     MP_TAC(ISPECL [`R:A ring`; `ideal_generated R {p:A}`]
       LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM];
     MP_TAC(ISPECL [`R:A ring`; `ideal_generated R {p:A}`] ADICALLY_COMPLETE)
       THEN
     ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL] THEN
       MESON_TAC[];
     MP_TAC(ISPECL [`S:B ring`; `ideal_generated S {(h:A->B) p}`]
       ADICALLY_COMPLETE) THEN
     FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
       RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL]) THEN MESON_TAC[]]) in
  (* The surjective half at the completion. *)
  let csurj = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> ?q:num->A->bool.
             q IN ring_carrier (adic_completion_ring (ring_of_integers k) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers k) P) {q} =
             ideal_generated (adic_completion_ring (ring_of_integers k) P)
              (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P) /\
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              {adic_completion_ring_hom (ring_of_integers l) W h q} =
             ideal_generated (adic_completion_ring (ring_of_integers l) W)
              (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W) /\
             !m t.
               1 <= m /\
               t IN ring_carrier (adic_completion_ring (ring_of_integers k) P)
                 /\
               ring_sub (adic_completion_ring (ring_of_integers k) P) t
                (ring_1 (adic_completion_ring (ring_of_integers k) P)) IN
               ideal_generated (adic_completion_ring (ring_of_integers k) P)
                {ring_pow (adic_completion_ring (ring_of_integers k) P) q m}
               ==> ?u. u IN
                       ring_carrier (adic_completion_ring (ring_of_integers l)
                         W) /\
                       ring_sub (adic_completion_ring (ring_of_integers l) W) u
                        (ring_1 (adic_completion_ring (ring_of_integers l) W))
                          IN
                       ideal_generated (adic_completion_ring (ring_of_integers
                         l) W)
                        {adic_completion_ring_hom (ring_of_integers l) W h
                          (ring_pow (adic_completion_ring (ring_of_integers k)
                            P)
                            q m)} /\
                       algebra_norm
                        (adic_completion_ring (ring_of_integers k) P,
                         adic_completion_ring (ring_of_integers l) W)
                        (adic_completion_ring_hom (ring_of_integers l) W h) u =
                          t`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP loc) THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:num->A->bool`; `b:num->num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eqr")
       (CONJUNCTS_THEN2 (LABEL_TAC "eqs") STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `q:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `noetherian_ring (ring_of_integers (k:A ring)) /\
      noetherian_ring (ring_of_integers (l:B ring)) /\
      maximal_ideal (ring_of_integers k) (P:A->bool) /\
      ring_ideal (ring_of_integers l) (W:B->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NOETHERIAN_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL] THEN
      MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `local_ring (adic_completion_ring (ring_of_integers (k:A ring)) P) /\
      maximal_ideal (adic_completion_ring (ring_of_integers k) P)
       (ideal_generated (adic_completion_ring (ring_of_integers k) P) {q}) /\
      adically_complete (adic_completion_ring (ring_of_integers k) P)
       (ideal_generated (adic_completion_ring (ring_of_integers k) P) {q}) /\
      adically_complete (adic_completion_ring (ring_of_integers (l:B ring)) W)
       (ideal_generated (adic_completion_ring (ring_of_integers l) W)
         {adic_completion_ring_hom (ring_of_integers l) W (h:A->B) q})`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "eqr" SUBST1_TAC THEN REMOVE_THEN "eqs" SUBST1_TAC THEN
      ASM_SIMP_TAC[LOCAL_ADIC_COMPLETION_RING;
                   ADICALLY_COMPLETE_ADIC_COMPLETION_RING];
      REMOVE_THEN "eqr" (K ALL_TAC) THEN REMOVE_THEN "eqs" (K ALL_TAC)] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool)`;
      `adic_completion_ring (ring_of_integers (l:B ring)) (W:B->bool)`;
      `adic_completion_ring_hom (ring_of_integers (l:B ring)) (W:B->bool)
        (h:A->B)`;
      `q:num->A->bool`] vdis) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool)`;
      `adic_completion_ring (ring_of_integers (l:B ring)) (W:B->bool)`;
      `adic_completion_ring_hom (ring_of_integers (l:B ring)) (W:B->bool)
        (h:A->B)`;
      `residue_degree (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
        (h:A->B) (W:B->bool)`;
      `b:num->num->B->bool`; `q:num->A->bool`; `m:num`; `t:num->A->bool`]
     vlim) THEN
    ASM_REWRITE_TAC[]) in
  let pusurj = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> !m t. 1 <= m /\
                 t IN principal_units (adic_completion_ring (ring_of_integers k)
                   P)
                  (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                    (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
                      m
                 ==> ?u. u IN principal_units
                          (adic_completion_ring (ring_of_integers l) W)
                          (ideal_generated (adic_completion_ring
                            (ring_of_integers l) W)
                            (IMAGE (adic_completion_ring_map (ring_of_integers
                              l) W)
                              W)) m /\
                         algebra_norm
                          (adic_completion_ring (ring_of_integers k) P,
                           adic_completion_ring (ring_of_integers l) W)
                          (adic_completion_ring_hom (ring_of_integers l) W h) u
                            = t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `local_ring (adic_completion_ring (ring_of_integers (l:B ring)) W) /\
      maximal_ideal (adic_completion_ring (ring_of_integers l) W)
       (ideal_generated (adic_completion_ring (ring_of_integers l) W)
         (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `W:B->bool`]
        LOCAL_ADIC_COMPLETION_RING) THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      ASM_SIMP_TAC[NOETHERIAN_RING_OF_INTEGERS] THEN
      MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
        `W:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (adic_completion_ring (ring_of_integers (k:A ring)) P,
                         adic_completion_ring (ring_of_integers (l:B ring)) W)
       (adic_completion_ring_hom (ring_of_integers l) W (h:A->B))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
        `W:B->bool`] loc) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
      `W:B->bool`] csurj) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num->A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
        (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "cs"))))) THEN
    SUBGOAL_THEN `adic_completion_ring_hom (ring_of_integers l) W (h:A->B) q IN
      ring_carrier (adic_completion_ring (ring_of_integers (l:B ring)) W)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism
       (adic_completion_ring (ring_of_integers (k:A ring)) P,
        adic_completion_ring (ring_of_integers (l:B ring)) W)
       (adic_completion_ring_hom (ring_of_integers l) W (h:A->B))` THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL] THEN STRIP_TAC THEN
    REMOVE_THEN "cs" (MP_TAC o SPECL [`m:num`; `t:num->A->bool`]) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism
       (adic_completion_ring (ring_of_integers (k:A ring)) P,
        adic_completion_ring (ring_of_integers (l:B ring)) W)
       (adic_completion_ring_hom (ring_of_integers l) W (h:A->B))`)] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:num->B->bool` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub (adic_completion_ring (ring_of_integers l) W) u
       (ring_1 (adic_completion_ring (ring_of_integers l) W)) IN
      ideal_generated (adic_completion_ring (ring_of_integers (l:B ring)) W)
       {adic_completion_ring_hom (ring_of_integers l) W (h:A->B) q}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `!d z. z IN ideal_generated
         (adic_completion_ring (ring_of_integers (l:B ring)) W)
         {ring_pow (adic_completion_ring (ring_of_integers l) W)
           (adic_completion_ring_hom (ring_of_integers l) W (h:A->B) q) (d + 1)}
        ==> z IN ideal_generated (adic_completion_ring (ring_of_integers l) W)
         {ring_pow (adic_completion_ring (ring_of_integers l) W)
           (adic_completion_ring_hom (ring_of_integers l) W h q) 1}`
      (LABEL_TAC "mon") THENL
       [ONCE_REWRITE_TAC[ADD_SYM] THEN REPEAT GEN_TAC THEN
        ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW; ring_divides] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `x:num->B->bool` STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN EXISTS_TAC
         `ring_mul (adic_completion_ring (ring_of_integers (l:B ring)) W)
           (ring_pow (adic_completion_ring (ring_of_integers l) W)
             (adic_completion_ring_hom (ring_of_integers l) W (h:A->B) q) d) x`
               THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW; RING_POW_ADD; RING_MUL_ASSOC]; ALL_TAC]
          THEN
      REMOVE_THEN "mon" (MP_TAC o SPECL [`m - 1`;
        `ring_sub (adic_completion_ring (ring_of_integers (l:B ring)) W) u
          (ring_1 (adic_completion_ring (ring_of_integers l) W))`]) THEN
      ASM_SIMP_TAC[SUB_ADD; RING_POW_1]; ALL_TAC] THEN
    SUBGOAL_THEN `u = ring_add (adic_completion_ring (ring_of_integers l) W)
      (ring_1 (adic_completion_ring (ring_of_integers l) W))
      (ring_sub (adic_completion_ring (ring_of_integers (l:B ring)) W) u
        (ring_1 (adic_completion_ring (ring_of_integers l) W)))` SUBST1_TAC
          THENL
     [MATCH_MP_TAC(RING_RULE
       `(x:C) = ring_add (r:C ring) (ring_1 r) (ring_sub r x (ring_1 r))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    UNDISCH_TAC `ring_sub (adic_completion_ring (ring_of_integers l) W) u
       (ring_1 (adic_completion_ring (ring_of_integers l) W)) IN
      ideal_generated (adic_completion_ring (ring_of_integers (l:B ring)) W)
       {adic_completion_ring_hom (ring_of_integers l) W (h:A->B) q}` THEN
    MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (l:B ring)) W`;
      `ideal_generated (adic_completion_ring (ring_of_integers (l:B ring)) W)
       {adic_completion_ring_hom (ring_of_integers l) W (h:A->B) q}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[IN_ELIM_THM]) in
  let pusurj0 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool).
       number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
       ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
       ==> !t. t IN principal_units (adic_completion_ring (ring_of_integers k)
         P)
                  (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                    (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
                      0
               ==> ?u. u IN principal_units
                        (adic_completion_ring (ring_of_integers l) W)
                        (ideal_generated (adic_completion_ring (ring_of_integers
                          l) W)
                          (IMAGE (adic_completion_ring_map (ring_of_integers l)
                            W)
                            W)) 0 /\
                       algebra_norm
                        (adic_completion_ring (ring_of_integers k) P,
                         adic_completion_ring (ring_of_integers l) W)
                        (adic_completion_ring_hom (ring_of_integers l) W h) u =
                          t`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `maximal_ideal (ring_of_integers (k:A ring)) P /\
                  maximal_ideal (ring_of_integers (l:B ring)) W`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
        `W:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      LOCAL_ADIC_COMPLETION_RING) THEN
    MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `W:B->bool`]
      LOCAL_ADIC_COMPLETION_RING) THEN
    ASM_SIMP_TAC[NOETHERIAN_RING_OF_INTEGERS] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
      `W:B->bool`] loc) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:num->A->bool`; `b:num->num->B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
       (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool)`;
      `adic_completion_ring (ring_of_integers (l:B ring)) (W:B->bool)`;
      `adic_completion_ring_hom (ring_of_integers (l:B ring)) (W:B->bool)
        (h:A->B)`;
      `q:num->A->bool`] vdis) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `t:num->A->bool` THEN
    REWRITE_TAC[PRINCIPAL_UNITS_0; UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) (P:A->bool)`;
      `adic_completion_ring (ring_of_integers (l:B ring)) (W:B->bool)`;
      `adic_completion_ring_hom (ring_of_integers (l:B ring)) (W:B->bool)
        (h:A->B)`;
      `residue_degree (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
        (h:A->B) (W:B->bool)`;
      `b:num->num->B->bool`; `q:num->A->bool`; `t:num->A->bool`] v0) THEN
    ASM_REWRITE_TAC[]) in
  prove
  (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
   (kp:((num->A->bool)#(num->A->bool)->bool)ring)
   (lw:((num->B->bool)#(num->B->bool)->bool)ring)
   (hw:((num->A->bool)#(num->A->bool)->bool)->
       ((num->B->bool)#(num->B->bool)->bool))
   (m:num).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
        lw = fraction_ring(adic_completion_ring (ring_of_integers l) W) /\
        hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h P W /\
        ramification_index (ring_of_integers k,ring_of_integers l) h W = 1
        ==> IMAGE (algebra_norm (kp,lw) hw)
                  (higher_units_at (ring_of_integers l) W m) =
            higher_units_at (ring_of_integers k) P m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC norm_incl THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; higher_units_at; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `t:num->A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?u. u IN principal_units (adic_completion_ring (ring_of_integers l) W)
          (ideal_generated (adic_completion_ring (ring_of_integers l) W)
            (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W)) m /\
        algebra_norm
         (adic_completion_ring (ring_of_integers (k:A ring)) P,
          adic_completion_ring (ring_of_integers (l:B ring)) W)
         (adic_completion_ring_hom (ring_of_integers l) W (h:A->B)) u = t`
  (X_CHOOSE_THEN `u:num->B->bool`
    (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th) ASSUME_TAC)) THENL
   [ASM_CASES_TAC `m = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
        `W:B->bool`] pusurj0) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
        `W:B->bool`] pusurj) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1 o
    REWRITE_RULE[principal_units; IN_ELIM_THM]) THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC
   `ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring)) W)
     {a | ring_regular (adic_completion_ring (ring_of_integers l) W) a} u` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
      `W:B->bool`] setup) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:num->B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    EXISTS_TAC `u:num->B->bool` THEN ASM_REWRITE_TAC[]]);;
