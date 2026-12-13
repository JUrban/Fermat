(* ========================================================================== *)
(* The Z_(p)-subalgebras of Q[mu_q] for primes p, q: mu_ring rational_field  *)
(* q, with mu_const, mu_counit and the Adams operations psi_a (x |-> x^a)    *)
(* given by poly_quotient_lift, as in FLT/hopfranktwo.ml.                    *)
(*                                                                            *)
(* Proof: a non-integral element of B (finite type, not module-finite); a    *)
(* psi-invariant one (the orbit polynomial); its form                        *)
(* al + be S; the idempotent e = 1 - (1/q) S times an element of Q outside    *)
(* Z_(p) lies in B, so (1/m) p^(-j) e lies in B for all m prime to p and      *)
(* all j; then counit-0 elements are in B, and so is every v with counit      *)
(* in Z_(p).                                                                  *)
(* ========================================================================== *)
(* Pruned for this repository: 1 of the 10 theorems of this file is kept.    *)

let muadamssubalg_saved_interface = !the_interface;;

needs "ANT/valuation_ring.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Algebra/hopf.ml";;
needs "Algebra/integral.ml";;
needs "Library/rational_field.ml";;
needs "FLT/qbar.ml";;
needs "FLT/finflat.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* If a finite subset k of a subring t is stable under a set G of ring       *)
(* endomorphisms and every G-fixed element of t is integral, then every      *)
(* element of k is integral (the polynomial prod (X - y), y in k).           *)
(* ------------------------------------------------------------------------- *)
let INTEGRAL_ELEMENT_FROM_INVARIANT_ORBIT = prove
 (`!(r:A ring) (s:B ring) (h:A->B) (t:B->bool) (G:(B->B)->bool) k x.
        ring_homomorphism(r,s) h /\ t subring_of s /\
        FINITE k /\ x IN k /\ k SUBSET t /\
        (!g. g IN G ==> ring_homomorphism(s,s) g /\ IMAGE g k = k) /\
        (!y. y IN t /\ (!g. g IN G ==> g y = y)
             ==> integral_element (r,s) h y)
        ==> integral_element (r,s) h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(r1:B ring) (r2:B ring) (f:B->B) n.
        ring_homomorphism(r1,r2) f /\ k SUBSET ring_carrier r1
        ==> f(coeff n (ring_product (poly_ring r1 (:1)) k
                   (\y. poly_sub r1 (poly_var r1 one) (poly_const r1 y)))) =
            coeff n (ring_product (poly_ring r2 (:1)) k
                   (\y. poly_sub r2 (poly_var r2 one)
                                    (poly_const r2 (f y))))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!p:(1->num)->B. (f:B->B)(coeff n p) = coeff n (f o p)`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[coeff; o_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r1:B ring`; `r2:B ring`; `f:B->B`; `(:1)`]
      RING_HOMOMORPHISM_POLY_RINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`\y. poly_sub r1 (poly_var r1 one) (poly_const r1 (y:B))`;
      `k:B->bool`] o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
      REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC RING_POLYNOMIAL_SUB) THEN
      REWRITE_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; poly_sub; poly_var; poly_const] THEN
    X_GEN_TAC `m:1->num` THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier r1` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
       (MATCH_MP RING_HOMOMORPHISM_SUB
         (ASSUME `ring_homomorphism(r1:B ring,r2:B ring) f`)) o
       lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ABBREV_TAC `P = ring_product (poly_ring (s:B ring) (:1)) k
                   (\y. poly_sub s (poly_var s one) (poly_const s y))` THEN
  SUBGOAL_THEN `(k:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:(1->num)->B) IN ring_carrier(poly_ring s (:1))`
  ASSUME_TAC THENL [EXPAND_TAC "P" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. coeff n (P:(1->num)->B) IN t` ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`subring_generated (s:B ring) t`; `s:B ring`; `\x:B. x`; `n:num`]) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_carrier(subring_generated (s:B ring) t) = t`
     (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    MP_TAC(ISPECL [`poly_ring (subring_generated (s:B ring) t) (:1)`;
       `k:B->bool`;
       `\y. poly_sub (subring_generated (s:B ring) t)
              (poly_var (subring_generated s t) one)
              (poly_const (subring_generated s t) (y:B))`] RING_PRODUCT) THEN
    REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g n. g IN G ==> (g:B->B)(coeff n (P:(1->num)->B)) = coeff n P`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`s:B ring`; `s:B ring`; `g:B->B`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "P" THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `!x y. x IN k /\ y IN k /\ (g:B->B) x = g y ==> x = y`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[CARD_IMAGE_EQ_INJ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (s:B ring) (:1)`; `g:B->B`;
      `\y. poly_sub s (poly_var s one) (poly_const (s:B ring) y)`;
      `k:B->bool`] RING_PRODUCT_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | integral_element (r,s) (h:A->B) y} subring_of s`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_IDEMPOT THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (s:B ring) {y | integral_element (r,s) (h:A->B) y}`;
    `s:B ring`; `I:B->B`; `x:B`] INTEGRAL_ELEMENT_ALT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`poly_deg (s:B ring) (P:(1->num)->B)`; `\i. coeff i (P:(1->num)->B)`] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM; I_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBRING_GENERATED] THEN
    SUBGOAL_THEN `monic (s:B ring) P` MP_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC MONIC_POLY_PRODUCT THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      (SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
        [ASM SET_TAC[]; ALL_TAC]) THEN
      ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_SUB;
                   RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST];
      REWRITE_TAC[monic]];
    MP_TAC(ISPECL [`s:B ring`; `x:B`; `P:(1->num)->B`] POLY_EVAL_EXPAND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXPAND_TAC "P" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV] THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_CONST];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* For primes p and q, a Z_(p)-subalgebra B of Q[mu_q] of finite type, not   *)
(* finite as a Z_(p)-module, stable under the psi_a with a coprime to q,     *)
(* with counit(B) in Z_(p) and a positive integer multiple of each v in B,   *)
(* consists of the v with counit(v) in Z_(p).                                *)
(* ------------------------------------------------------------------------- *)

the_interface := muadamssubalg_saved_interface;;
