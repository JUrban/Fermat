(* ========================================================================= *)
(* Two-chart models of a curve over a domain R: the generic fibre and the    *)
(* stalk dimension (valuation prime minimality, the regularity of the        *)
(* generic fibre of the chart algebra, and Krull dimension 2 of the stalks   *)
(* at points where a germ has two minimal primes).                           *)
(* INTEGRAL_SCHEME_AFFINE_SECTIONS_INTEGRALLY_CLOSED: on an integral scheme  *)
(* the sections over a nonempty affine open are integrally closed when its   *)
(* stalks are.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 49 theorems of this file are kept.   *)

needs "FLT/twochart.ml";;
needs "Algebra/dvr.ml";;
needs "FLT/curveplace.ml";;

let TWO_CHART_CHART_ALG_VALUATION_PRIME_MINIMAL =
  let pe_ideal = prove
   (`!r r' (h:A->B) (s:V->bool) (x:V->B) P a.
       ring_homomorphism(r,r') h /\ a IN ring_carrier r /\
       P IN ring_carrier(poly_ring r s) /\ (!m. P m IN ideal_generated r {a})
       ==> poly_extend (r,r') h x P IN ideal_generated r' {h a}`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `r':B ring`; `s:V->bool`; `x:V->B`;
                   `P:(V->num)->A`] POLY_EXTEND_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier r'` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN REWRITE_TAC[RING_PRODUCT] THEN
    MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_MESON_TAC[IN_IDEAL_GENERATED_SING_EQ]) in
  prove
 (`!r f (h:A->B) p j w.
        p IN ring_carrier r /\ maximal_ideal r (ideal_generated r {p}) /\
        field f /\ ring_homomorphism(r,f) h /\
        j IN ring_carrier f /\ ~(j = ring_0 f) /\
        valuation_subring f w /\
        (!a. a IN ring_carrier r ==> h a IN w) /\
        (!a. a IN ideal_generated r {p}
             ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN w)) /\
        (!P i. P IN ring_carrier(poly_ring r (:1)) /\
               ~(P (\v:1. i) IN ideal_generated r {p})
               ==> poly_extend (r,f) h (\v:1. j) P IN w /\
                   ring_inv f (poly_extend (r,f) h (\v:1. j) P) IN w)
        ==> ?q. prime_ideal (two_chart_chart_alg (r,f) h {j}) q /\
                (!b. b IN ring_carrier(two_chart_chart_alg (r,f) h {j})
                     ==> (b IN q <=>
                          b IN w /\ (b = ring_0 f \/ ~(ring_inv f b IN w)))) /\
                h p IN q /\
                minimal_prime_over (two_chart_chart_alg (r,f) h {j}) {h p} q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) subring_of f` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 r IN ideal_generated r {p:A})` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
    REWRITE_TAC[prime_ideal; proper_ideal] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_IDEAL_EQ_CARRIER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B) IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(poly_var (r:A ring) (one:1) (\v:1. 1) IN ideal_generated r
     {p})`
    ASSUME_TAC THENL
     [REWRITE_TAC[poly_var] THEN
      SUBGOAL_THEN `(\v:1. 1) = monomial_var one` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; monomial_var] THEN X_GEN_TAC `x:1` THEN
        SUBGOAL_THEN `x:1 = one` (fun th -> REWRITE_TAC[th]) THEN
        MATCH_ACCEPT_TAC one;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`poly_var (r:A ring) (one:1)`; `1`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(two_chart_chart_alg (r,f) (h:A->B) {j}) SUBSET w`
   ASSUME_TAC THENL
   [MATCH_MP_TAC TWO_CHART_CHART_ALG_SUBSET_VALUATION_SUBRING THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = {x:B | x IN w /\ (x = ring_0 f \/ ~(ring_inv f x IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated f w) (m:B->bool)` ASSUME_TAC
    THENL
   [EXPAND_TAC "m" THEN ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC]
     THEN
  ABBREV_TAC `A = two_chart_chart_alg (r,f) (h:A->B) {j}` THEN
  SUBGOAL_THEN `prime_ideal A {x:B | x IN ring_carrier A /\ x IN m}` ASSUME_TAC
    THENL
   [MP_TAC(ISPECL [`A:B ring`; `subring_generated f (w:B->bool)`; `\x:B. x`;
                   `m:B->bool`] PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; RING_HOMOMORPHISM_INTO_SUBRING_EQ]
      THEN
    ASM_REWRITE_TAC[IMAGE_ID] THEN EXPAND_TAC "A" THEN
    REWRITE_TAC[two_chart_chart_alg; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  EXISTS_TAC `{x:B | x IN ring_carrier A /\ x IN m}` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
  [X_GEN_TAC `b:B` THEN DISCH_TAC THEN EXPAND_TAC "m" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:B) IN w` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(b:B) IN ring_carrier A` THEN EXPAND_TAC "A" THEN ASM SET_TAC[];
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `{j:B}`]
      TWO_CHART_CHART_ALG_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match [] `!a:A. a
       IN ring_carrier r ==> (h:A->B) a IN w`) (concl th))) THEN
         ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF]]];
  REWRITE_TAC[minimal_prime_over; SING_SUBSET] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `{j:B}`]
        TWO_CHART_CHART_ALG_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
      EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (term_match []
          `!a:A. a IN ring_carrier r ==> (h:A->B) a IN w`) (concl th))) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF]]];
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC] THEN
  ABBREV_TAC `S = subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION
    {j})` THEN
  SUBGOAL_THEN `integral_extension (S,A) (I:B->B)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[two_chart_chart_alg] THEN ASM_REWRITE_TAC[]
     THEN
    SUBGOAL_THEN `ring_homomorphism(S,f) (I:B->B)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[REWRITE_RULE[GSYM I_DEF]
       RING_HOMOMORPHISM_INCLUSION];
      ALL_TAC] THEN
    SUBGOAL_THEN `{x:B | integral_element (S,f) I x} subring_of f` ASSUME_TAC
      THENL
     [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    SUBGOAL_THEN `IMAGE (I:B->B) (ring_carrier S) SUBSET {x:B |
      integral_element (S,f) I x}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[INTEGRAL_ELEMENT_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[integral_extension] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ;
      CARRIER_SUBRING_GENERATED_SUBRING;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED] THEN
    SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `A:B ring`; `I:B->B`; `Q:B->bool`;
                 `{x:B | x IN ring_carrier A /\ x IN m}`]
    INTEGRAL_EXTENSION_INCOMPARABILITY) THEN
  ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:B` THEN EQ_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    UNDISCH_TAC `(a:B) IN Q` THEN
    UNDISCH_TAC `(Q:B->bool) SUBSET {x:B | x IN ring_carrier A /\ x IN m}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
  SUBGOAL_THEN `?P. P IN ring_carrier(poly_ring r (:1)) /\
                    a = poly_extend (r,f) (h:A->B) (\v:1. j) P`
   STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `j:B`]
     IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(a:B) IN ring_carrier S` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[SET_RULE `(s:B->bool) UNION {a} = a INSERT
      s`] THEN
    SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_CASES_TAC `?i. ~((P:(1->num)->A) (\v:1. i) IN ideal_generated r {p})`
    THENL
  [FIRST_X_ASSUM(X_CHOOSE_TAC `i:num`) THEN
  SUBGOAL_THEN `poly_extend (r,f) (h:A->B) (\v:1. j) P = ring_0 f` SUBST1_TAC
    THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`P:(1->num)->A`; `i:num`]) THEN
     ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `poly_extend (r,f) (h:A->B) (\v:1. j) P IN m` THEN EXPAND_TAC
      "m" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 f = ring_0 (A:B ring)` SUBST1_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[two_chart_chart_alg; SUBRING_GENERATED];
     ALL_TAC] THEN
  ASM_SIMP_TAC[RING_IDEAL_0; PRIME_IMP_RING_IDEAL] THEN
  MATCH_MP_TAC IN_RING_IDEAL_0 THEN MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    ASM_REWRITE_TAC[];
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; TAUT `~ ~p <=> p`])
    THEN
  SUBGOAL_THEN `!mm. (P:(1->num)->A) mm IN ideal_generated r {p}` ASSUME_TAC
    THENL
   [X_GEN_TAC `mm:1->num` THEN
    SUBGOAL_THEN `mm = (\v:1. (mm:1->num) one)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:1` THEN
      SUBGOAL_THEN `x:1 = one` (fun th -> REWRITE_TAC[th]) THEN
        MATCH_ACCEPT_TAC one;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,A) (h:A->B)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN ASM_SIMP_TAC[TWO_CHART_CHART_ALG_HOMOMORPHISM];
     ALL_TAC] THEN
  SUBGOAL_THEN `(j:B) IN ring_carrier A` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; I_THM] THEN DISCH_THEN MATCH_MP_TAC
      THEN
    EXPAND_TAC "S" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_UNION; IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (r,A) (h:A->B) (\v:1. j) P =
                poly_extend (r,f) h (\v:1. j) P` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(r,A) (h:A->B)` THEN
    UNDISCH_TAC `(j:B) IN ring_carrier A` THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[two_chart_chart_alg] THEN REPEAT DISCH_TAC
      THEN
    MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[IN_UNIV]; ALL_TAC] THENL
  [EXISTS_TAC `(:1)` THEN REWRITE_TAC[IN_UNIV] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `subring_generated f {x:B | integral_element (S,f) I x} =
                two_chart_chart_alg (r,f) (h:A->B) {j}` SUBST1_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[two_chart_chart_alg];
    REWRITE_TAC[two_chart_chart_alg] THEN FIRST_ASSUM ACCEPT_TAC];
  MP_TAC(ISPECL [`r:A ring`; `A:B ring`; `h:A->B`; `(:1)`; `(\v:1. (j:B))`;
                 `P:(1->num)->A`; `p:A`] pe_ideal) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(SET_RULE `!s t x:B. s SUBSET t /\ x IN s ==> x IN t`) THEN
  EXISTS_TAC `ideal_generated A {(h:A->B) p}` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SING_SUBSET]]]]);;

(* For a finite extension g of fields f -> f' with free basis 1, e, ...,    *)
(* e^(n-1), e integral over r and discriminant h d for a unit d of r, the   *)
(* chart algebra of IMAGE g s in f' is free on the powers of e over the     *)
(* chart algebra of s in f (traces of integral elements are integral, and   *)
(* the discriminant times a coordinate is a trace sum).                     *)
let TWO_CHART_CHART_ALG_POWER_BASIS_UNIT_DISCRIMINANT =
  let lv_hinc = REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION in
  let lv_mem = prove
   (`!r f (h:A->B) s.
       ring_carrier(two_chart_chart_alg (r,f) h s) =
       {x | integral_element
             (subring_generated f (IMAGE h (ring_carrier r) UNION s),f) I x}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN REWRITE_TAC[lv_hinc]) in
  prove
   (`!r f f' (h:A->B) (g:B->C) n e d s.
      ring_homomorphism(r,f) h /\ finite_extension(f,f') g /\
      free_basis (f,f') g n (\i. ring_pow f' e i) /\
      integral_element (r,f') (g o h) e /\
      ring_unit r d /\
      h d = basis_discriminant (f,f') g n (\i. ring_pow f' e i) /\
      s SUBSET ring_carrier f
      ==> (!x. x IN ring_carrier
                     (two_chart_chart_alg (r,f') (g o h) (IMAGE g s)) <=>
               ?b. (!i. i < n
                    ==> b i IN ring_carrier(two_chart_chart_alg (r,f) h s)) /\
                   x = ring_sum f' {i | i < n}
                         (\i. ring_mul f' (g(b i)) (ring_pow f' e i))) /\
          (!b b'. (!i. i < n
                   ==> b i IN ring_carrier(two_chart_chart_alg (r,f) h s)) /\
                  (!i. i < n
                   ==> b' i IN ring_carrier(two_chart_chart_alg (r,f) h s)) /\
                  ring_sum f' {i | i < n}
                    (\i. ring_mul f' (g(b i)) (ring_pow f' e i)) =
                  ring_sum f' {i | i < n}
                    (\i. ring_mul f' (g(b' i)) (ring_pow f' e i))
                  ==> !i. i < n ==> b i = b' i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[lv_mem; IN_ELIM_THM] THEN
  SUBGOAL_THEN `field f /\ field f' /\ ring_homomorphism(f,f') (g:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ABBREV_TAC
   `R0 = subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION s)` THEN
  ABBREV_TAC
   `R1 = subring_generated f'
          (IMAGE ((g:B->C) o (h:A->B)) (ring_carrier r) UNION IMAGE g s)` THEN
  SUBGOAL_THEN `ring_homomorphism(R0,f) (I:B->B) /\
                ring_homomorphism(R1,f') (I:C->C)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["R0"; "R1"] THEN REWRITE_TAC[lv_hinc]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R0,f') (g:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R0:B ring`; `f:B ring`; `f':C ring`; `I:B->B`; `g:B->C`]
      RING_HOMOMORPHISM_COMPOSE) THEN ASM_REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier R1 = IMAGE (g:B->C) (ring_carrier R0)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["R0"; "R1"] THEN
    REWRITE_TAC[IMAGE_o; GSYM IMAGE_UNION] THEN
    MATCH_MP_TAC SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN ASM_SMT_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R0,R1) (g:B->C)` ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. integral_element (R1,f') I y
                    ==> integral_element (R0,f') (g:B->C) y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R0:B ring`; `R1:C ring`; `f':C ring`; `g:B->C`; `I:C->C`;
                   `y:C`] INTEGRAL_ELEMENT_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. integral_element (R1,f') I y
                    ==> integral_element (R0,f) I
                          (algebra_trace (f,f') (g:B->C) y)`
  (LABEL_TAC "trc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R0:B ring`; `f:B ring`; `f':C ring`; `I:B->B`; `g:B->C`;
                   `y:C`] ALGEBRA_TRACE_NORM_INTEGRAL) THEN
    ASM_SIMP_TAC[I_O_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_element (R1,f') I (e:C)` ASSUME_TAC THENL
   [EXPAND_TAC "R1" THEN MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
    EXISTS_TAC `r:A ring` THEN EXISTS_TAC `(g:B->C) o (h:A->B)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN EXPAND_TAC "R0" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THEN
    ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. integral_element (R1,f') I (ring_pow f' (e:C) i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{z | integral_element (R0,f) I z} subring_of (f:B ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN ring_carrier f /\
                    integral_element (R0,f) I (ring_mul f ((h:A->B) d) z)
                    ==> integral_element (R0,f) I z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier r /\ ring_inv r d IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_INV];
                            ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul f ((h:A->B)(ring_inv r d)) (h d) = ring_1 f`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
       [`ring_inv r d:A`; `d:A`]) THEN
      ASM_SIMP_TAC[RING_MUL_LINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:B) = ring_mul f ((h:A->B)(ring_inv r d))
                              (ring_mul f (h d) z)` SUBST1_TAC THENL
     [SUBGOAL_THEN `(h:A->B) d IN ring_carrier f /\
                    h(ring_inv r d) IN ring_carrier f` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B)(ring_inv r d) IN ring_carrier R0` MP_TAC THENL
     [EXPAND_TAC "R0" THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION] THEN
      ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`R0:B ring`; `f:B ring`; `I:B->B`;
                   `(h:A->B)(ring_inv r d)`] INTEGRAL_ELEMENT_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      EXISTS_TAC
       `basis_coordinates (f,f') (g:B->C) n (\i. ring_pow f' e i) x` THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier f'` ASSUME_TAC THENL
       [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ALL_TAC;
        CONV_TAC SYM_CONV THEN
        MP_TAC(BETA_RULE(ISPECL [`g:B->C`; `f:B ring`; `f':C ring`; `n:num`;
          `\i. ring_pow f' (e:C) i`; `x:C`] BASIS_COORDINATES_EXPAND)) THEN
        ASM_REWRITE_TAC[]] THEN
      MP_TAC(BETA_RULE(ISPECL [`g:B->C`; `f:B ring`; `f':C ring`; `n:num`;
        `\i. ring_pow f' (e:C) i`; `{z | integral_element (R0,f) I (z:B)}`;
        `x:C`] BASIS_DISCRIMINANT_TIMES_COORD)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
       [CONJ_TAC THEN REPEAT STRIP_TAC THEN USE_THEN "trc" MATCH_MP_TAC THEN
        MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) =
        `basis_discriminant (f,f') (g:B->C) n (\i. ring_pow f' e i)`)) THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER];
      DISCH_THEN(X_CHOOSE_THEN `b:num->B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_SUM THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "R1" THEN
      MATCH_MP_TAC(ISPECL [`R0:B ring`; `f':C ring`; `g:B->C`]
        INTEGRAL_ELEMENT_OVER_SUBRING) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET_REFL]; ALL_TAC] THEN
      MP_TAC(ISPECL [`R0:B ring`; `f:B ring`; `f':C ring`; `I:B->B`; `g:B->C`;
                     `(b:num->B) i`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[I_O_ID]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`g:B->C`; `f:B ring`; `f':C ring`; `n:num`;
      `\i. ring_pow f' (e:C) i`; `b:num->B`; `b':num->B`]
      FREE_BASIS_UNIQUE)) THEN
    ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]]);;

(* The chart algebra of a set s, the integral closure in the field f of the *)
(* subring generated by the image of r and s, is integrally closed. (See    *)
(* also TWO_CHART_CHART_ALG_EQ_INTEGRALLY_CLOSED in twochart.ml.)           *)
let TWO_CHART_CHART_ALG_INTEGRALLY_CLOSED = prove
 (`!r f (h:A->B) s.
      field f ==> integrally_closed (two_chart_chart_alg (r,f) h s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[two_chart_chart_alg] THEN
  MATCH_MP_TAC INTEGRALLY_CLOSED_INTEGRAL_CLOSURE THEN
  ASM_REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]);;

(* A valuation subring w of f dominating the DVR r and containing the
   Gauss-unit values contains the chart algebra; its centre q there has height
   1 and w is the localization at q; another such w' has a centre element
   outside the centre of w. Local lemmas: mi_noeth mi_fid mi_fracsub mj_sub
   mj_inv mj_divmul mj_ker mj_locw mj_dvr mj_fofvs mj_vsub mj_bh mj_wsub
   (copies of local lemmas of TWO_CHART_CHART_ALG_MINIMAL_PRIME_VALUATION) and
   the domination, height and uniqueness steps. *)
let TWO_CHART_CHART_ALG_VALUATION_SUBRING_HEIGHT_ONE_CENTRE =
  let mi_noeth = prove
   (`!r f (h:A->B) j.
          PID r /\ field f /\ ring_monomorphism(r,f) h /\
          transcendental_over (r,f) h j /\
          finite_extension
           (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
          separable_extension
           (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I
          ==> noetherian_ring(two_chart_chart_alg (r,f) h {j})`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `two_chart_chart_alg (r,f) (h:A->B) {j}`;
                         `h:A->B`] NOETHERIAN_FINITE_TYPE_ALGEBRA) THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`]
      TWO_CHART_CHART_ALGS_FINITE_TYPE) THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; PID_IMP_UFD]) in
  let mi_fid = prove
   (`!f a s b u:B.
      field f /\ a IN ring_carrier f /\ s IN ring_carrier f /\
      b IN ring_carrier f /\ u IN ring_carrier f /\
      ~(s = ring_0 f) /\ ~(u = ring_0 f)
      ==> ring_add f (ring_div f a s) (ring_div f b u) =
          ring_div f (ring_add f (ring_mul f a u) (ring_mul f b s))
                     (ring_mul f s u) /\
          ring_mul f (ring_div f a s) (ring_div f b u) =
          ring_div f (ring_mul f a b) (ring_mul f s u) /\
          ring_neg f (ring_div f a s) = ring_div f (ring_neg f a) s /\
          ring_0 f = ring_div f (ring_0 f) (ring_1 f) /\
          ring_1 f = ring_div f (ring_1 f) (ring_1 f)`,
    REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN FIELD_TAC) in
  let mi_fracsub = prove
   (`!f c (t:B->bool).
       field f /\ c subring_of f /\ t SUBSET c /\ ring_1 f IN t /\
       (!x y. x IN t /\ y IN t ==> ring_mul f x y IN t) /\ ~(ring_0 f IN t)
       ==> {ring_div f a s | a,s | a IN c /\ s IN t} subring_of f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    REWRITE_TAC[subring_of; SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    SUBGOAL_THEN `!x:B. x IN c ==> x IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN t ==> x IN c /\ ~(x = ring_0 f)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_DIV];
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_1 f:B`] THEN
      ASM_MESON_TAC[mi_fid; RING_0; RING_1];
      MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_1 f:B`] THEN
      ASM_MESON_TAC[mi_fid; RING_0; RING_1];
      MAP_EVERY X_GEN_TAC [`a:B`; `s:B`] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`ring_neg f a:B`; `s:B`] THEN
      ASM_MESON_TAC[mi_fid; RING_1];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add f (ring_mul f a u) (ring_mul f b s):B`; `ring_mul f s u:B`]
         THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[mi_fid];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`ring_mul f a b:B`; `ring_mul f s u:B`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[mi_fid]]) in
  let mj_sub = prove
   (`!f c x:B. c subring_of f /\ x IN c ==> x IN ring_carrier f`,
    REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[]) in
  let mj_inv = prove
   (`!f x:B. field f /\ x IN ring_carrier f /\ ~(x = ring_0 f)
             ==> ring_mul f x (ring_div f (ring_1 f) x) = ring_1 f`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let mj_divmul = prove
   (`!f a s:B. field f /\ a IN ring_carrier f /\ s IN ring_carrier f /\
               ~(s = ring_0 f)
               ==> ring_mul f (ring_div f a s) s = a`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let mj_ker = prove
   (`!f u x:B. field f /\ u IN ring_carrier f /\ x IN ring_carrier f /\
               ~(u = ring_0 f) /\ ring_mul f u x = ring_0 f ==> x = ring_0 f`,
    MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_MUL_EQ_0]) in
  let mj_locw = prove
   (`!f c (q:B->bool).
       field f /\ c subring_of f /\ prime_ideal (subring_generated f c) q
       ==> ring_localization (subring_generated f c) (c DIFF q) isomorphic_ring
           subring_generated f {ring_div f a s | a,s | a IN c /\ s IN c DIFF
             q}`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `w = {ring_div f a s | a,s | a IN c /\ s IN (c DIFF q:B->bool)}`
      THEN
    SUBGOAL_THEN `ring_0 f IN (q:B->bool) /\
                  ring_multsys (subring_generated f c) (c DIFF q)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0 o
                  MATCH_MP PRIME_IMP_RING_IDEAL) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2
        SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of f` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC mi_fracsub THEN
      UNDISCH_TAC `ring_multsys (subring_generated f c) (c DIFF (q:B->bool))`
        THEN
      UNDISCH_TAC `ring_0 f IN (q:B->bool)` THEN
      ASM_SIMP_TAC[ring_multsys; CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:B->bool) SUBSET w` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `ring_1 f:B`] THEN
      UNDISCH_TAC `ring_multsys (subring_generated f c) (c DIFF (q:B->bool))`
        THEN
      ASM_SIMP_TAC[ring_multsys; CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      STRIP_TAC THEN ASM_MESON_TAC[RING_DIV_1; mj_sub];
      ALL_TAC] THEN
    REWRITE_TAC[isomorphic_ring] THEN
    MP_TAC(ISPECL [`subring_generated f (c:B->bool)`; `c DIFF (q:B->bool)`;
                   `subring_generated f (w:B->bool)`; `I:B->B`]
           RING_LOCALIZATION_UNIVERSAL_ISOMORPHISM) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; I_THM; IMAGE_I] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_multsys (subring_generated f c) (c DIFF (q:B->bool))`
        THEN
      ASM_SIMP_TAC[ring_multsys; ring_unit; CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier f /\ ~(x = ring_0 f) /\ ring_1 f IN c`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[mj_sub; IN_DIFF]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[SUBSET; IN_DIFF]; ALL_TAC] THEN
      EXISTS_TAC `ring_div f (ring_1 f) x:B` THEN ASM_SIMP_TAC[mj_inv] THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `x:B`] THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))
        THEN
      MAP_EVERY EXISTS_TAC [`a:B`; `s:B`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC mj_divmul THEN ASM_SMT_TAC[mj_sub; IN_DIFF];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_multsys (subring_generated f c) (c DIFF (q:B->bool))`
        THEN
      ASM_SIMP_TAC[ring_multsys; CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      STRIP_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `ring_1 f:B` THEN
        ASM_SMT_TAC[RING_MUL_RZERO; RING_1];
        DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
        MATCH_MP_TAC mj_ker THEN EXISTS_TAC `u:B` THEN
        ASM_SMT_TAC[mj_sub; IN_DIFF]]]) in
  let mj_dvr = prove
   (`!f c (q:B->bool) x.
       field f /\ c subring_of f /\ noetherian_ring (subring_generated f c) /\
       integrally_closed (subring_generated f c) /\
       x IN c /\ ~(x = ring_0 f) /\
       minimal_prime_over (subring_generated f c) {x} q
       ==> DVR (subring_generated f
                  {ring_div f a s | a,s | a IN c /\ s IN c DIFF q})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `prime_ideal (subring_generated f c) (q:B->bool)`
    ASSUME_TAC THENL [ASM_MESON_TAC[minimal_prime_over]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:B ring`; `c:B->bool`; `q:B->bool`] mj_locw) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_RING_DVR th)])
      THEN
    MP_TAC(ISPECL [`subring_generated f (c:B->bool)`; `q:B->bool`]
           NOETHERIAN_LOCAL_RING_LOCALIZATION) THEN
    MP_TAC(ISPECL [`subring_generated f (c:B->bool)`; `q:B->bool`]
           PRIME_HEIGHT_LOCALIZATION) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[DVR_EQ_INTEGRALLY_CLOSED_KRULL_DIM_1] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_LOCALIZATION THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
          FIELD_IMP_INTEGRAL_DOMAIN] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0 o MATCH_MP
          PRIME_IMP_RING_IDEAL) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2
          SUBRING_GENERATED;
                     IN_DIFF];
      MATCH_MP_TAC INTEGRALLY_CLOSED_LOCALIZATION THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0 o MATCH_MP
          PRIME_IMP_RING_IDEAL) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2
          SUBRING_GENERATED;
                     IN_DIFF];
      UNDISCH_TAC `prime_height (subring_generated f c) (q:B->bool) =
                     krull_dim (ring_localization (subring_generated f c) (c
                       DIFF q))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`subring_generated f (c:B->bool)`; `x:B`; `q:B->bool`]
               KRULL_PRINCIPAL_IDEAL_DOMAIN) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2
          SUBRING_GENERATED;
                     INTEGRAL_DOMAIN_SUBRING_GENERATED;
                       FIELD_IMP_INTEGRAL_DOMAIN] THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        REWRITE_TAC[minimal_prime_over] THEN
        UNDISCH_TAC `minimal_prime_over (subring_generated f c) {x:B} q` THEN
        REWRITE_TAC[minimal_prime_over] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          THEN
        SUBGOAL_THEN `{x:B} SUBSET ideal_generated (subring_generated f c) {x}`
        ASSUME_TAC THENL
         [REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SING_SUBSET; IN_SING];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
           ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET_TRANS]]]) in
  let mj_fofvs = prove
   (`!(r:A ring) (k:B ring) h.
          field_of_fractions (r,k) h /\ valuation_ring r
          ==> valuation_subring k (IMAGE h (ring_carrier r))`,
    REWRITE_TAC[field_of_fractions; valuation_subring] THEN REPEAT STRIP_TAC
      THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`] SUBRING_RING_IMAGE) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; ring_image];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_mul"
                               with Failure _ -> false)) (concl th) &&
      is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) a IN ring_carrier k /\ h b IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) b = ring_0 k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `b:A`]
        RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(a:A = ring_0 r)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_mul k ((h:A->B) b) x = h (ring_0 r)` THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) a = ring_0 k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a:A`]
        RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z w. z IN ring_carrier r /\ w IN ring_carrier r
            ==> (h:A->B) (ring_mul r z w) = ring_mul k (h z) (h w)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ALL_TAC] THEN
    UNDISCH_TAC `valuation_ring(r:A ring)` THEN REWRITE_TAC[valuation_ring] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
      last o CONJUNCTS)) THEN
    (SUBGOAL_THEN `(h:A->B) c IN ring_carrier k` ASSUME_TAC THENL
      [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC]) THEN
    REWRITE_TAC[IN_IMAGE] THENL
     [DISJ2_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:B ring`; `(h:A->B) a`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_1] THEN
      UNDISCH_TAC `ring_mul k ((h:A->B) b) x = h a` THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(x:B) IN ring_carrier k` THEN
      UNDISCH_TAC `(h:A->B) a IN ring_carrier k` THEN
      UNDISCH_TAC `(h:A->B) c IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC RING_RULE;
      DISJ1_TAC THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:B ring`; `(h:A->B) b`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      UNDISCH_TAC `ring_mul k ((h:A->B) b) x = h a` THEN
      ASM_SIMP_TAC[]]) in
  let mj_vsub = prove
   (`!f c (w:B->bool).
       c subring_of f /\ w subring_of f /\ c SUBSET w /\
       field_of_fractions (subring_generated f c,f) I /\
       DVR (subring_generated f w)
       ==> valuation_subring f w`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated f (w:B->bool)`; `f:B ring`; `I:B->B`]
           mj_fofvs) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I;
                 DVR_IMP_VALUATION_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `field_of_fractions (subring_generated f c,f) (I:B->B)` THEN
    ASM_SIMP_TAC[field_of_fractions; ring_monomorphism; ring_homomorphism;
                 CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
                 I_THM; IMAGE_I] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(w:B->bool) subring_of f` THEN SIMP_TAC[subring_of];
      ASM_MESON_TAC[SUBSET]]) in
  let mj_bh = prove
     (`!r f (h:A->B) k.
            ring_homomorphism(r,f) h /\ k IN ring_carrier f
            ==> ring_homomorphism(r,two_chart_chart_alg (r,f) h {k}) h /\
                k IN ring_carrier(two_chart_chart_alg (r,f) h {k})`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[two_chart_chart_alg] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `c:A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {k})`;
          `f:B ring`; `I:B->B`; `(h:A->B) c`] INTEGRAL_ELEMENT_IMAGE) THEN
        REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
          MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THEN
          ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]];
        REWRITE_TAC[two_chart_chart_alg] THEN
        MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        MP_TAC(ISPECL
         [`subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {k})`;
          `f:B ring`; `I:B->B`; `k:B`] INTEGRAL_ELEMENT_IMAGE) THEN
        REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
          MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
          ASM_REWRITE_TAC[IN_UNION; IN_SING]]]) in
  let mj_wsub = prove
   (`!f c (q:B->bool).
       field f /\ c subring_of f /\ prime_ideal (subring_generated f c) q
       ==> {ring_div f a s | a,s | a IN c /\ s IN c DIFF q} subring_of f /\
           c SUBSET {ring_div f a s | a,s | a IN c /\ s IN c DIFF q}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0 o MATCH_MP
      PRIME_IMP_RING_IDEAL) THEN
    ASM_SIMP_TAC[ring_multsys; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC mi_fracsub THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `ring_1 f:B`] THEN
      ASM_MESON_TAC[RING_DIV_1; mj_sub]]) in
  let ml_fa = prove
   (`!f x a s:B.
       field f /\ x IN ring_carrier f /\ a IN ring_carrier f /\
       s IN ring_carrier f /\ ~(x = ring_0 f) /\ ~(s = ring_0 f) /\
       ring_inv f x = ring_div f a s
       ==> ~(a = ring_0 f) /\ x = ring_div f s a /\
           ring_inv f a = ring_mul f x (ring_inv f s)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = ring_0 f:B)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ring_inv f x = ring_div f
       (ring_0 f) (s:B)` THEN
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; FIELD_INV_EQ_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN FIELD_TAC) in
  let ml_dom = prove
   (`!f c (q:B->bool) v.
       field f /\ c subring_of f /\
       valuation_subring f {ring_div f a s | a,s | a IN c /\ s IN c DIFF q} /\
       valuation_subring f v /\ c SUBSET v /\
       (!b. b IN c
            ==> (b IN q <=> b IN v /\ (b = ring_0 f \/ ~(ring_inv f b IN v))))
       ==> v = {ring_div f a s | a,s | a IN c /\ s IN c DIFF q}`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC `l = {ring_div f a s | a,s | a IN c /\ s IN c DIFF (q:B->bool)}`
      THEN
    REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!s:B. s IN c /\ ~(s IN q)
                  ==> s IN ring_carrier f /\ ~(s = ring_0 f) /\ ring_inv f s IN
                    v`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `!a s:B. a IN c /\ s IN c /\ ~(s IN q) ==> ring_div f a s IN l`
    ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN l
                  ==> ?a s. a IN c /\ s IN c /\ ~(s IN q) /\ y = ring_div f a s`
    ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF] THEN MESON_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier f` ASSUME_TAC THENL
       [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
      ASM_CASES_TAC `x = ring_0 f:B` THENL
       [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      ASM_CASES_TAC `(x:B) IN l` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_inv f (x:B) IN l` MP_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `s:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:B ring`; `x:B`; `a:B`; `s:B`] ml_fa) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; STRIP_TAC] THEN
      ASM_CASES_TAC `(a:B) IN q` THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      SUBGOAL_THEN `ring_mul f (x:B) (ring_inv f s) IN v` ASSUME_TAC THENL
       [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:B) IN l`)) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `s:B`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN `(a:B) IN v /\ ring_inv f (s:B) IN v` MP_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ASM_SMT_TAC[subring_of]]]) in
  let ml_core = prove
   (`!r f (h:A->B) p j w.
       PID r /\ field f /\ ring_monomorphism(r,f) h /\
       transcendental_over (r,f) h j /\ ~(j = ring_0 f) /\
       finite_extension
        (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
       separable_extension
        (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
       p IN ring_carrier r /\ ~(p = ring_0 r) /\
       maximal_ideal r (ideal_generated r {p}) /\
       valuation_subring f w /\ (!a. a IN ring_carrier r ==> h a IN w) /\
       j IN w /\
       (!a. a IN ideal_generated r {p}
            ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN w)) /\
       (!P i. P IN ring_carrier(poly_ring r (:1)) /\
              ~(P (\v:1. i) IN ideal_generated r {p})
              ==> poly_extend (r,f) h (\v:1. j) P IN w /\
                  ring_inv f (poly_extend (r,f) h (\v:1. j) P) IN w)
       ==> ring_carrier(two_chart_chart_alg (r,f) h {j}) SUBSET w /\
           ?q. prime_ideal (two_chart_chart_alg (r,f) h {j}) q /\
               (!b. b IN ring_carrier(two_chart_chart_alg (r,f) h {j})
                    ==> (b IN q <=>
                         b IN w /\ (b = ring_0 f \/ ~(ring_inv f b IN w)))) /\
               h p IN q /\
               minimal_prime_over (two_chart_chart_alg (r,f) h {j}) {h p} q /\
               DVR (subring_generated f
                     {ring_div f a s | a,s |
                      a IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                      s IN ring_carrier(two_chart_chart_alg (r,f) h {j}) DIFF
                        q}) /\
               w = {ring_div f a s | a,s |
                    a IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                    s IN ring_carrier(two_chart_chart_alg (r,f) h {j}) DIFF q}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(r,f) (h:A->B) /\ (j:B) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; transcendental_over];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(two_chart_chart_alg (r,f) (h:A->B) {j}) SUBSET w`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TWO_CHART_CHART_ALG_SUBSET_VALUATION_SUBRING THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `p:A`; `j:B`; `w:B->bool`]
           TWO_CHART_CHART_ALG_VALUATION_PRIME_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`] mi_noeth) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `{j:B}`]
           TWO_CHART_CHART_ALG_INTEGRALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`] mj_bh) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `{j:B}`]
           TWO_CHART_CHART_ALG_FRACTION_RING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION o
        check (fun th -> can (term_match [] `finite_extension (k,l) (I:B->B)`)
                             (concl th))) THEN
      SIMP_TAC[algebraic_extension];
      DISCH_TAC] THEN
    SUBGOAL_THEN `(h:A->B) p IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                  ~(h p = ring_0 f)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    ABBREV_TAC `c = ring_carrier(two_chart_chart_alg (r,f) (h:A->B) {j})` THEN
    SUBGOAL_THEN `two_chart_chart_alg (r,f) (h:A->B) {j} = subring_generated f c
      /\
                  c subring_of f` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      REWRITE_TAC[two_chart_chart_alg; SUBRING_GENERATED_BY_SUBRING_GENERATED;
                  SUBRING_SUBRING_GENERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
    SUBGOAL_THEN `ring_carrier(subring_generated f c) = (c:B->bool)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `ring_carrier(subring_generated f c) = (c:B->bool)`]) THEN
    MP_TAC(ISPECL [`f:B ring`; `c:B->bool`; `q:B->bool`] mj_wsub) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[minimal_prime_over]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`f:B ring`; `c:B->bool`; `q:B->bool`; `(h:A->B) p`] mj_dvr)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ml_dom THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC mj_vsub THEN EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[]) in
  let ml_ht = prove
   (`!f c (q:B->bool).
       field f /\ c subring_of f /\ prime_ideal (subring_generated f c) q /\
       DVR (subring_generated f {ring_div f a s | a,s | a IN c /\ s IN c DIFF
         q})
       ==> finite_prime_height (subring_generated f c) q /\
           prime_height (subring_generated f c) q = 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated f (c:B->bool)`; `q:B->bool`]
           PRIME_HEIGHT_LOCALIZATION) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`f:B ring`; `c:B->bool`; `q:B->bool`] mj_locw) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_KRULL_DIM) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[DVR_EQ_INTEGRALLY_CLOSED_KRULL_DIM_1] o
      check (fun th -> can (term_match [] `DVR (x:B ring)`) (concl th))) THEN
    ASM_SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL]) in
  let ml_unif = prove
   (`!r:A ring.
       DVR r
       ==> ?p. p IN ring_carrier r /\ ~(p = ring_0 r) /\
               maximal_ideal r (ideal_generated r {p}) /\
               (!a. a IN ring_carrier r
                    ==> (a IN ideal_generated r {p} <=> ~ring_unit r a))`,
    GEN_TAC THEN REWRITE_TAC[DVR; PID] THEN STRIP_TAC THEN
    ABBREV_TAC `m = {x | x IN ring_carrier r /\ ~ring_unit r (x:A)}` THEN
    SUBGOAL_THEN `maximal_ideal r (m:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
    SUBGOAL_THEN `principal_ideal r (m:A->bool)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[MAXIMAL_IMP_PRIME_IDEAL; prime_ideal; proper_ideal];
      ALL_TAC] THEN
    REWRITE_TAC[principal_ideal] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `p:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~field(r:A ring)` THEN
      REWRITE_TAC[] THEN ASM_MESON_TAC[MAXIMAL_IDEAL_0; IDEAL_GENERATED_0];
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SYM(ASSUME
        `{x | x IN ring_carrier r /\ ~ring_unit r (x:A)} = m`)] THEN
      ASM_SIMP_TAC[IN_ELIM_THM]]) in
  let ml_tr = prove
   (`!r f (h:A->B) j p w.
       ring_homomorphism(r,f) h /\ j IN ring_carrier f /\
       (!a. a IN ring_carrier r ==> (a IN ideal_generated r {p} <=> ~ring_unit r
         a)) /\
       (!a. a IN ring_carrier r /\ ~ring_unit r a
            ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN w)) /\
       (!P i. P IN ring_carrier(poly_ring r (:1)) /\ ring_unit r (P (\v:1. i))
              ==> poly_extend (r,f) h (\v:1. j) P IN w /\
                  ring_inv f (poly_extend (r,f) h (\v:1. j) P) IN w)
       ==> j IN w /\
           (!a. a IN ideal_generated r {p}
                ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN w)) /\
           (!P i. P IN ring_carrier(poly_ring r (:1)) /\
                  ~(P (\v:1. i) IN ideal_generated r {p})
                  ==> poly_extend (r,f) h (\v:1. j) P IN w /\
                      ring_inv f (poly_extend (r,f) h (\v:1. j) P) IN w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`poly_var (r:A ring) (one:1)`; `1`]) THEN
      MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `(\v:1. (j:B))`; `one:1`]
             POLY_EXTEND_VAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[POLY_VAR; IN_UNIV; poly_var; monomial_var] THEN
      SUBGOAL_THEN `(\v:1. 1) = (\i:1. if i = one then 1 else 0)`
       (fun th -> REWRITE_TAC[th; RING_UNIT_1]) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [MESON_TAC[ASSUME `(a:A) IN ideal_generated r {p}`;
         RING_IDEAL_IDEAL_GENERATED;
                  RING_IDEAL_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME `!a. a IN ring_carrier r /\ ~ring_unit r a
                      ==> (h:A->B) a = ring_0 f \/ ~(ring_inv f (h a) IN w)`)
                        THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(a:A) IN ideal_generated r {p}` THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(P:(1->num)->A) (\v. i) IN ring_carrier r` ASSUME_TAC THENL
       [UNDISCH_TAC `(P:(1->num)->A) IN ring_carrier(poly_ring r (:1))` THEN
        SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t ->
        try fst(dest_const t) = "poly_extend" with _ -> false)) (concl th)))
          THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((P:(1->num)->A) (\v. i) IN ideal_generated r {p})` THEN
      ASM_SIMP_TAC[]]) in
  let ml_frac = prove
   (`!f c (q:B->bool) x.
       field f /\ c subring_of f /\ ring_0 f IN q /\ x IN ring_carrier f
       ==> (x IN {ring_div f a s | a,s | a IN c /\ s IN c DIFF q} <=>
            ?a b. a IN c /\ b IN c /\ ~(b IN q) /\ ring_mul f x b = a)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF] THEN EQ_TAC THEN
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`a:B`; `s:B`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC mj_divmul THEN ASM_MESON_TAC[mj_sub];
      MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(b:B) IN ring_carrier f /\ ~(b = ring_0 f)` MP_TAC THENL
       [ASM_MESON_TAC[mj_sub]; ALL_TAC] THEN
      UNDISCH_TAC `(x:B) IN ring_carrier f` THEN UNDISCH_TAC `field(f:B ring)`
        THEN
      FIELD_TAC]) in
  let ml_hq = prove
   (`!r f (h:A->B) c (q:B->bool) w.
       ring_homomorphism(r,subring_generated f c) h /\ c subring_of f /\
       (!b. b IN c
            ==> (b IN q <=> b IN w /\ (b = ring_0 f \/ ~(ring_inv f b IN w))))
              /\
       (!a. a IN ring_carrier r ==> h a IN w) /\
       (!a. a IN ring_carrier r /\ ~ring_unit r a
            ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN w))
       ==> !a. a IN ring_carrier r /\ ~ring_unit r a ==> h a IN q`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN c` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    CARRIER_SUBRING_GENERATED_SUBRING];
      ASM_SIMP_TAC[]]) in
  prove
   (`!r f (h:A->B) j w.
       DVR r /\ field f /\ ring_monomorphism(r,f) h /\
       transcendental_over (r,f) h j /\ ~(j = ring_0 f) /\
       finite_extension
        (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
       separable_extension
        (subfield_generated f (IMAGE h (ring_carrier r) UNION {j}),f) I /\
       valuation_subring f w /\
       (!a. a IN ring_carrier r ==> h a IN w) /\
       (!a. a IN ring_carrier r /\ ~ring_unit r a
            ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN w)) /\
       (!P i. P IN ring_carrier(poly_ring r (:1)) /\ ring_unit r (P (\v:1. i))
              ==> poly_extend (r,f) h (\v:1. j) P IN w /\
                  ring_inv f (poly_extend (r,f) h (\v:1. j) P) IN w)
       ==> (!b. b IN ring_carrier(two_chart_chart_alg (r,f) h {j}) ==> b IN w)
         /\
           (?q. prime_ideal (two_chart_chart_alg (r,f) h {j}) q /\
                finite_prime_height (two_chart_chart_alg (r,f) h {j}) q /\
                prime_height (two_chart_chart_alg (r,f) h {j}) q = 1 /\
                (!b. b IN ring_carrier(two_chart_chart_alg (r,f) h {j})
                     ==> (b IN q <=>
                          b IN w /\ (b = ring_0 f \/ ~(ring_inv f b IN w)))) /\
                (!a. a IN ring_carrier r /\ ~ring_unit r a ==> h a IN q) /\
                (!x. x IN ring_carrier f
                     ==> (x IN w <=>
                          ?a b.
                          a IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                          b IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                          ~(b IN q) /\ ring_mul f x b = a))) /\
           (!w'. valuation_subring f w' /\
                 (!a. a IN ring_carrier r ==> h a IN w') /\
                 (!a. a IN ring_carrier r /\ ~ring_unit r a
                      ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN w')) /\
                 (!P i. P IN ring_carrier(poly_ring r (:1)) /\
                        ring_unit r (P (\v:1. i))
                        ==> poly_extend (r,f) h (\v:1. j) P IN w' /\
                            ring_inv f (poly_extend (r,f) h (\v:1. j) P) IN w')
                              /\
                 ~(w = w')
                 ==> ?b. b IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                         b IN w' /\ (b = ring_0 f \/ ~(ring_inv f b IN w')) /\
                         ~(b IN w /\ (b = ring_0 f \/ ~(ring_inv f b IN w))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC o MATCH_MP ml_unif) THEN
    SUBGOAL_THEN `PID(r:A ring)` ASSUME_TAC THENL [ASM_SMT_TAC[DVR]; ALL_TAC]
      THEN
    SUBGOAL_THEN `ring_homomorphism(r,f) (h:A->B) /\ (j:B) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; transcendental_over];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:B->bool.
        valuation_subring f v /\
        (!a. a IN ring_carrier (r:A ring) ==> (h:A->B) a IN v) /\
        (!a. a IN ring_carrier r /\ ~ring_unit r a
             ==> h a = ring_0 f \/ ~(ring_inv f (h a) IN v)) /\
        (!P i. P IN ring_carrier(poly_ring r (:1)) /\ ring_unit r (P (\v:1. i))
               ==> poly_extend (r,f) h (\v:1. j) P IN v /\
                   ring_inv f (poly_extend (r,f) h (\v:1. j) P) IN v)
        ==> ring_carrier(two_chart_chart_alg (r,f) h {j}) SUBSET v /\
            ?q. prime_ideal (two_chart_chart_alg (r,f) h {j}) q /\
                (!b. b IN ring_carrier(two_chart_chart_alg (r,f) h {j})
                     ==> (b IN q <=>
                          b IN v /\ (b = ring_0 f \/ ~(ring_inv f b IN v)))) /\
                h p IN q /\
                minimal_prime_over (two_chart_chart_alg (r,f) h {j}) {h p} q /\
                DVR (subring_generated f
                      {ring_div f a s | a,s |
                       a IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                       s IN ring_carrier(two_chart_chart_alg (r,f) h {j}) DIFF
                         q}) /\
                v = {ring_div f a s | a,s |
                     a IN ring_carrier(two_chart_chart_alg (r,f) h {j}) /\
                     s IN ring_carrier(two_chart_chart_alg (r,f) h {j}) DIFF q}`
    ASSUME_TAC THENL
     [X_GEN_TAC `v:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`; `p:A`;
        `v:B->bool`]
             ml_tr) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC ml_core THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `q:B->bool` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`] mj_bh) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `c = ring_carrier(two_chart_chart_alg (r,f) (h:A->B) {j})` THEN
    SUBGOAL_THEN `two_chart_chart_alg (r,f) (h:A->B) {j} = subring_generated f c
      /\
                  c subring_of f` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      REWRITE_TAC[two_chart_chart_alg; SUBRING_GENERATED_BY_SUBRING_GENERATED;
                  SUBRING_SUBRING_GENERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
    SUBGOAL_THEN `ring_carrier(subring_generated f c) = (c:B->bool)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
      `ring_carrier(subring_generated f c) = (c:B->bool)`]) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `w:B->bool`)) THEN
    SUBGOAL_THEN `ring_0 f IN (q:B->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subring_generated f (c:B->bool)`; `q:B->bool`]
             IN_RING_IDEAL_0) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SUBRING_GENERATED];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM SUBSET];
      EXISTS_TAC `q:B->bool` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:B ring`; `c:B->bool`; `q:B->bool`] ml_ht) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ml_hq THEN
        MAP_EVERY EXISTS_TAC
         [`f:B ring`; `c:B->bool`;
          `{ring_div f a s | a,s | a IN c /\ s IN c DIFF (q:B->bool)}`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC ml_frac THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `w':B->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w':B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `q':B->bool` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `w':B->bool`)) THEN
      ASM_CASES_TAC `(q':B->bool) SUBSET q` THENL
       [SUBGOAL_THEN `q':B->bool = q` SUBST_ALL_TAC THENL
         [UNDISCH_TAC
           `minimal_prime_over (subring_generated f c) {(h:A->B) p} q` THEN
          REWRITE_TAC[minimal_prime_over] THEN STRIP_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SING_SUBSET];
          REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            is_neg(concl th) && is_eq(dest_neg(concl th))))) THEN
          REWRITE_TAC[]];
        FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SUBSET]) THEN
        REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(b:B) IN c` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`subring_generated f (c:B->bool)`; `q':B->bool`]
                 RING_IDEAL_IMP_SUBSET) THEN
          ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING]
            THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `b:B`) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC `(b:B) IN q'` THEN UNDISCH_TAC `~((b:B) IN q)` THEN
        ASM_SIMP_TAC[] THEN MESON_TAC[]]]);;
