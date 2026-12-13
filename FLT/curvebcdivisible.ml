(* ========================================================================= *)
(* Constant reduction of a constant field extension and the descent of       *)
(* n-divisibility of divisors. Setting as in FLT/curvebcgenus.ml: k          *)
(* algebraically closed, l a curve over k, k' an extension of k and l' =     *)
(* k'(l) with j(h c) = h'(i c). Over an algebraically closed k every         *)
(* extension k' has a valuation subring av containing k with a retraction sg *)
(* onto k (ALGEBRAICALLY_CLOSED_VALUATION_SUBRING_RETRACTION); av prolongs   *)
(* regularly to l' with a retraction onto l                                  *)
(* (CURVE_BASE_CHANGE_REGULAR_PROLONGATION_RETRACTION), which gives the      *)
(* constant reduction (CURVE_BASE_CHANGE_CONSTANT_REDUCTION_EXISTS). Through *)
(* it, a divisor d of l whose base change d' is n-divisible modulo a         *)
(* principal divisor of l' is n-divisible modulo a principal divisor of l    *)
(* (CURVE_BASE_CHANGE_ORD_SUB_DIVISIBLE_DESCENT), using the speciality index *)
(* under a change of base field (CURVE_SPECIALITY_INDEX_BASE_TRANSPORT) and  *)
(* the equality of places with the same integral centre                      *)
(* (CURVE_PLACE_INTEGRAL_CENTRE_EQ). One-use helpers are local.              *)
(*                                                                           *)
(* Two more theorems. First                                                  *)
(* ALGEBRAICALLY_CLOSED_VALUATION_SUBRING_RETRACTION_UNITS: for k            *)
(* algebraically closed, an extension k' of k and a finite set s of nonzero  *)
(* elements of k', the valuation subring av containing k with its retraction *)
(* sg onto k can be chosen with every element of s a unit of av. Second      *)
(* CURVE_GENUS_PIC0_CONSTANT_FIELD_TRANSPORT, right after                    *)
(* CURVE_SPECIALITY_INDEX_BASE_TRANSPORT: two constant-field maps of k and   *)
(* of an isomorphic k' into one function field l give the same genus and     *)
(* isomorphic Pic0 groups. No new constants.                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

needs "FLT/curvereduction.ml";;
needs "FLT/curvebcembed.ml";;

let CURVE_BASE_CHANGE_REGULAR_PROLONGATION_RETRACTION = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (av:C->bool) (sg:C->A).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        valuation_subring k' av /\
        (!c. c IN ring_carrier k ==> i c IN av) /\
        ring_homomorphism(subring_generated k' av,k) sg /\
        (!y. y IN av
             ==> (sg y = ring_0 k <=>
                  y = ring_0 k' \/ ~(ring_inv k' y IN av))) /\
        (!c. c IN ring_carrier k ==> sg(i c) = c)
        ==> ?(oo:D->bool) (rho:D->B).
              regular_prolongation (k',l') h' av (l,h o sg) (oo,rho) /\
              (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f)`,
  let d3_sgsum = prove
   (`!k k' (i:A->C) av (sg:C->A) s (d:X->A) (a:X->C).
          av subring_of k' /\ ring_homomorphism(subring_generated k' av,k) sg /\
          (!c. c IN ring_carrier k ==> i c IN av /\ sg(i c) = c) /\
          FINITE s /\ (!t. t IN s ==> d t IN ring_carrier k /\ a t IN av)
          ==> sg(ring_sum k' s (\t. ring_mul k' (i(d t)) (a t))) =
              ring_sum k s (\t. ring_mul k (d t) (sg(a t)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!t:X. t IN s ==> ring_mul k' ((i:A->C)(d t)) (a t) IN av`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [subring_of]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum k' s (\t:X. ring_mul k' ((i:A->C)(d t)) (a t)) =
      ring_sum (subring_generated k' av) s (\t. ring_mul k' (i(d t)) (a t))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:X. ring_mul k' ((i:A->C)(d t)) ((a:X->C) t)`; `s:X->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`))) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `t:X` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`subring_generated k' (av:C->bool)`; `k:A ring`;
                   `sg:C->A`] RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPECL [`(i:A->C)(d(t:X))`; `(a:X->C) t`]) THEN
    ASM_SIMP_TAC[]) in
  let d3_lin = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) s (ff:X->B) (a:X->C)
      (d:X->A) (f0:B).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(k,k') i /\ ring_homomorphism(l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\ FINITE s /\
          (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN ring_carrier k' /\
                          d t IN ring_carrier k) /\
          f0 IN ring_carrier l
          ==> ring_sum l' s (\t. ring_mul l' (j(ring_sub l (ff t)
                                    (ring_mul l f0 (h(d t))))) (h'(a t))) =
              ring_sub l' (ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))))
               (ring_mul l' (j f0)
                 (h'(ring_sum k' s (\t. ring_mul k' (i(d t)) (a t)))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(j:B->D) f0 IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:X. t IN s
            ==> (h:A->B)(d t) IN ring_carrier l /\
                (i:A->C)(d t) IN ring_carrier k' /\
                (j:B->D)(ff t) IN ring_carrier l' /\
                (h':C->D)(a t) IN ring_carrier l' /\
                h'(i(d t)) IN ring_carrier l' /\
                ring_mul k' (i(d t)) (a t) IN ring_carrier k' /\
                ring_mul l f0 (h(d t)) IN ring_carrier l /\
                ring_mul l' (j(ff t)) (h'(a t)) IN ring_carrier l' /\
                ring_mul l' (h'(i(d t))) (h'(a t)) IN ring_carrier l' /\
                ring_mul l' (j f0) (ring_mul l' (h'(i(d t))) (h'(a t)))
                IN ring_carrier l'`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(h:A->B)(d(t:X)) IN ring_carrier l /\
        (i:A->C)(d t) IN ring_carrier k' /\
        (j:B->D)(ff t) IN ring_carrier l' /\
        (h':C->D)(a t) IN ring_carrier l' /\ h'(i(d t)) IN ring_carrier l'`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:X. ring_mul k' ((i:A->C)(d t)) ((a:X->C) t)`; `s:X->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(k',l') (h':C->D)`))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sum l' s ((h':C->D) o (\t:X. ring_mul k' ((i:A->C)(d t)) (a t))) =
      ring_sum l' s (\t. ring_mul l' (h'(i(d t))) (h'(a t)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:X` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(k',l') (h':C->D)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' s (\t:X. ring_mul l' ((j:B->D)(ring_sub l (ff t)
         (ring_mul l f0 ((h:A->B)(d t))))) ((h':C->D)(a t))) =
      ring_sum l' s (\t. ring_sub l' (ring_mul l' (j(ff t)) (h'(a t)))
         (ring_mul l' (j f0) (ring_mul l' (h'((i:A->C)(d t))) (h'(a t)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`(ff:X->B) t`; `ring_mul l f0 ((h:A->B)(d(t:X)))`]
        (MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(l,l') (j:B->D)`))) THEN
      MP_TAC(SPECL [`f0:B`; `(h:A->B)(d(t:X))`]
        (MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(l,l') (j:B->D)`))) THEN
      ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL; RING_MUL_ASSOC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_LMUL]) in
  let d3_wd = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (av:C->bool) (sg:C->A).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\
          (?x. transcendental_over (k,l) h x /\
               finite_extension
                (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                    I) /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
                I) /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          av subring_of k' /\ ring_homomorphism(subring_generated k' av,k) sg /\
          (!c. c IN ring_carrier k ==> i c IN av /\ sg(i c) = c)
          ==> !n s (ff:X->B) (a:X->C).
                FINITE s /\ CARD s = n /\
                (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
                ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))) = ring_0 l'
                ==> ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t)))) =
                    ring_0 l`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension]) THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(k',l') (h':C->D) /\
      ring_homomorphism(k,k') (i:A->C) /\ ring_homomorphism(l,l') (j:B->D)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l) /\
      (!x. x IN ring_carrier k' ==> (h':C->D) x IN ring_carrier l') /\
      (!x. x IN ring_carrier k ==> (i:A->C) x IN ring_carrier k') /\
      (!x. x IN ring_carrier l ==> (j:B->D) x IN ring_carrier l')`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:C. y IN av ==> y IN ring_carrier k' /\ (sg:C->A) y IN ring_carrier k`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[subring_of; SUBSET];
        UNDISCH_TAC `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`
        THEN REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1)
        THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                          FORALL_IN_IMAGE]];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME t)) THEN
                        ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME t)))
     [`ring_homomorphism(k,l) (h:A->B)`; `ring_homomorphism(k',l') (h':C->D)`;
      `ring_homomorphism(l,l') (j:B->D)`] THEN
    ASSUME_TAC(REWRITE_RULE[SUBRING_GENERATED] (MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`))) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`s:X->bool`; `ff:X->B`; `a:X->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!t:X. t IN s ==> (ff:X->B) t IN ring_carrier l) /\
      (!t:X. t IN s ==> (a:X->C) t IN av) /\
      (!t:X. t IN s ==> a t IN ring_carrier k') /\
      (!t:X. t IN s ==> (sg:C->A)(a t) IN ring_carrier k) /\
      (!t:X. t IN s ==> (h:A->B)(sg(a t)) IN ring_carrier l) /\
      (!t:X. t IN s ==> (j:B->D)(ff t) IN ring_carrier l') /\
      (!t:X. t IN s ==> (h':C->D)(a t) IN ring_carrier l')`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' s (\t:X. ring_mul l' ((h':C->D)(a t)) ((j:B->D)(ff t))) =
      ring_0 l'`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l' s (\t:X. ring_mul l' ((j:B->D)(ff t)) ((h':C->D)(a t)))`
         THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  ASM_CASES_TAC
     `!c:X->A. (!t. t IN s ==> c t IN ring_carrier k) /\
               ring_sum k' s (\t. ring_mul k' ((i:A->C)(c t)) ((a:X->C) t)) =
               ring_0 k'
               ==> !t. t IN s ==> c t = ring_0 k` THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
        `h':C->D`; `i:A->C`; `j:B->D`; `a:X->C`; `s:X->bool`; `ff:X->B`]
       CURVE_BASE_CHANGE_INDEPENDENT_SYM_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `t:X` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:X`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:X->A` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `t0:X` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `(c:X->A) t0 IN ring_carrier k /\ ring_inv k (c t0) IN ring_carrier k /\
      ring_mul k (ring_inv k (c t0)) (c t0) = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?d:X->A. (!t. t IN s ==> d t IN ring_carrier k) /\ d t0 = ring_1 k /\
               ring_sum k' s (\t. ring_mul k' ((i:A->C)(d t)) ((a:X->C) t)) =
               ring_0 k'`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `\t:X. ring_mul k (ring_inv k ((c:X->A) t0)) (c t)` THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      TRANS_TAC EQ_TRANS `ring_sum k' s (\t:X. ring_mul k'
                   ((i:A->C)(ring_inv k ((c:X->A) t0)))
                   (ring_mul k' (i(c t)) ((a:X->C) t)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:X` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `(c:X->A) t IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(SPECL [`ring_inv k ((c:X->A) t0)`; `(c:X->A) t`]
          (MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism(k,k') (i:A->C)`))) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`;
        `\t:X. ring_mul k' ((i:A->C)((c:X->A) t)) ((a:X->C) t)`;
        `(i:A->C)(ring_inv k ((c:X->A) t0))`; `s:X->bool`] RING_SUM_LMUL) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `ring_sub l ((ff:X->B) t0) (ring_mul l (ff t0) ((h:A->B)((d:X->A) t0))) =
      ring_0 l`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID; RING_SUB_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:X. t IN s ==> ring_sub l ((ff:X->B) t)
              (ring_mul l (ff t0) ((h:A->B)((d:X->A) t))) IN ring_carrier l`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' s (\t:X. ring_mul l' ((j:B->D)(ring_sub l (ff t)
        (ring_mul l (ff t0) ((h:A->B)((d:X->A) t))))) ((h':C->D)(a t))) =
      ring_0 l'`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
        `h':C->D`; `i:A->C`; `j:B->D`; `s:X->bool`; `ff:X->B`; `a:X->C`;
        `d:X->A`; `(ff:X->B) t0`] d3_lin) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `ring_sum l s (\t:X. ring_mul l (ring_sub l (ff t)
        (ring_mul l (ff t0) ((h:A->B)((d:X->A) t)))) (h((sg:C->A)(a t)))) =
      ring_sum l s (\t. ring_mul l ((ff:X->B) t) (h(sg((a:X->C) t))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `av:C->bool`;
        `sg:C->A`; `s:X->bool`; `d:X->A`; `a:X->C`] d3_sgsum) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `k:A ring`; `l:B ring`; `h:A->B`;
        `h:A->B`; `I:A->A`; `I:B->B`; `s:X->bool`; `ff:X->B`;
        `\t:X. (sg:C->A)((a:X->C) t)`; `d:X->A`; `(ff:X->B) t0`]
       d3_lin) THEN
      REWRITE_TAC[I_THM; RING_HOMOMORPHISM_I] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_SUM];
      ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD((s:X->bool) DELETE t0)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARD_DELETE] THEN
      MATCH_MP_TAC(ARITH_RULE `~((n:num) = 0) ==> n - 1 < n`) THEN
      DISCH_TAC THEN UNDISCH_TAC `(t0:X) IN s` THEN
      MP_TAC(ISPEC `s:X->bool` CARD_EQ_0) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NOT_IN_EMPTY];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`(s:X->bool) DELETE t0`;
      `\t:X. ring_sub l ((ff:X->B) t)
               (ring_mul l (ff t0) ((h:A->B)((d:X->A) t)))`;
      `a:X->C`]) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_SUM_DELETE; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_SUM; RING_0; RING_MUL_RID; RING_SUB_REFL])
                   in
  let d3_split = prove
   (`!(r:A ring) (w:X#bool->A) s1 s2.
          FINITE s1 /\ FINITE s2
          ==> ring_sum r (IMAGE (\t. t,T) s1 UNION IMAGE (\t. t,F) s2) w =
              ring_add r (ring_sum r s1 (\t. w(t,T)))
                         (ring_sum r s2 (\t. w(t,F)))`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE] THEN
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY;
                  FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    SIMP_TAC[PAIR_EQ; o_DEF]) in
  let d3_reindex = prove
   (`!s:X->bool.
          FINITE s
          ==> ?k (f:num->X).
                FINITE k /\ IMAGE f k = s /\
                (!(r:A ring) g. ring_sum r s g = ring_sum r k (g o f)) /\
                (!(r':B ring) g'. ring_sum r' s g' = ring_sum r' k (g' o f))`,
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [FINITE_INDEX_NUMBERS] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`k:num->bool`; `f:num->X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`k:num->bool`; `f:num->X`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC RING_SUM_IMAGE THEN ASM_MESON_TAC[]) in
  let d3_two = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (s1:X->bool) (s2:X->bool) (f1:X->B) (a1:X->C) (f2:X->B) (a2:X->C).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(l,l') j /\ av subring_of k' /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!s (ff:X#bool->B) (a:X#bool->C).
             FINITE s /\ (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
             ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))) = ring_0 l'
             ==> ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t)))) = ring_0 l)
               /\
          FINITE s1 /\ FINITE s2 /\
          (!t. t IN s1 ==> f1 t IN ring_carrier l /\ a1 t IN av) /\
          (!t. t IN s2 ==> f2 t IN ring_carrier l /\ a2 t IN av) /\
          ring_sum l' s1 (\t. ring_mul l' (j(f1 t)) (h'(a1 t))) =
          ring_sum l' s2 (\t. ring_mul l' (j(f2 t)) (h'(a2 t)))
          ==> ring_sum l s1 (\t. ring_mul l (f1 t) (h(sg(a1 t)))) =
              ring_sum l s2 (\t. ring_mul l (f2 t) (h(sg(a2 t))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:C. y IN av ==> (h':C->D) y IN ring_carrier l' /\
                        (h:A->B)((sg:C->A) y) IN ring_carrier l`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:C) IN ring_carrier k' /\ (sg:C->A) y IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[subring_of; SUBSET];
          UNDISCH_TAC `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`
          THEN REWRITE_TAC[ring_homomorphism] THEN
          DISCH_THEN(MP_TAC o CONJUNCT1) THEN
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                       FORALL_IN_IMAGE]];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:X. t IN s2 ==> (j:B->D)((f2:X->B) t) IN ring_carrier l' /\
                        (h':C->D)((a2:X->C) t) IN ring_carrier l' /\
                        (h:A->B)((sg:C->A)(a2 t)) IN ring_carrier l /\
                        f2 t IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_NEG
      (ASSUME `ring_homomorphism(l,l') (j:B->D)`)) THEN
    SUBGOAL_THEN
     `ring_sum l' s2 (\t:X. ring_mul l' ((j:B->D)(ring_neg l ((f2:X->B) t)))
                        ((h':C->D)((a2:X->C) t))) =
      ring_neg l' (ring_sum l' s2 (\t. ring_mul l' (j(f2 t)) (h'(a2 t)))) /\
      ring_sum l s2 (\t:X. ring_mul l (ring_neg l (f2 t))
                        ((h:A->B)((sg:C->A)(a2 t)))) =
      ring_neg l (ring_sum l s2 (\t. ring_mul l (f2 t) (h(sg(a2 t)))))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_LNEG];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`IMAGE (\t:X. t,T) s1 UNION IMAGE (\t:X. t,F) s2`;
      `\p:X#bool. if SND p then (f1:X->B)(FST p) else ring_neg l (f2(FST p))`;
      `\p:X#bool. if SND p then (a1:X->C)(FST p) else a2(FST p)`]) THEN
    ASM_SIMP_TAC[d3_split; FINITE_UNION; FINITE_IMAGE; FORALL_IN_UNION;
                 FORALL_IN_IMAGE; RING_NEG; FST; SND; RING_ADD_RNEG;
                 RING_SUM] THEN
    REWRITE_TAC[GSYM ring_sub] THEN SIMP_TAC[RING_SUB_EQ_0; RING_SUM]) in
  let d3_numrep = prove
   (`!(s:X->bool) (ff:X->B) (a:X->C) (P:B->C->bool) (u:B->C->D) (r:D ring)
      (v:B->C->E) (r':E ring).
          FINITE s /\ (!t. t IN s ==> P (ff t) (a t))
          ==> ?k (f':num->B) (a':num->C).
                FINITE k /\ (!t. t IN k ==> P (f' t) (a' t)) /\
                ring_sum r s (\t. u (ff t) (a t)) =
                ring_sum r k (\t. u (f' t) (a' t)) /\
                ring_sum r' s (\t. v (ff t) (a t)) =
                ring_sum r' k (\t. v (f' t) (a' t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `s:X->bool`
      (INST_TYPE [`:D`,`:A`; `:E`,`:B`] d3_reindex)) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`k:num->bool`; `f:num->X`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`k:num->bool`; `(ff:X->B) o (f:num->X)`; `(a:X->C) o (f:num->X)`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_DEF] THEN
    X_GEN_TAC `t:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[FUN_IN_IMAGE]) in
  let d3_phiex = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(l,l') j /\ av subring_of k' /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!s (ff:num#bool->B) (a:num#bool->C).
             FINITE s /\ (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
             ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))) = ring_0 l'
             ==> ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t)))) = ring_0 l)
          ==> ?fph:D->B. !(s:num->bool) (ff:num->B) (a:num->C).
                FINITE s /\
                (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av)
                ==> fph(ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))) =
                    ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `\y:D. @z:B. ?(s1:num->bool) (f1:num->B) (a1:num->C).
       (FINITE s1 /\ (!t. t IN s1 ==> f1 t IN ring_carrier l /\ a1 t IN av)) /\
       y = ring_sum l' s1 (\t. ring_mul l' ((j:B->D)(f1 t)) ((h':C->D)(a1 t)))
         /\
       z = ring_sum l s1 (\t. ring_mul l (f1 t) ((h:A->B)((sg:C->A)(a1 t))))`
    THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `z:B` THEN BETA_TAC THEN EQ_TAC
      THENL
     [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`s2:num->bool`; `f2:num->B`; `a2:num->C`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
        `h:A->B`; `h':C->D`; `j:B->D`; `av:C->bool`; `sg:C->A`;
        `s:num->bool`; `s2:num->bool`; `ff:num->B`; `a:num->C`;
        `f2:num->B`; `a2:num->C`] d3_two) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC
       [`s:num->bool`; `ff:num->B`; `a:num->C`] THEN
      ASM_REWRITE_TAC[]]) in
  let d3_addrep = prove
   (`!(s1:num->bool) (f1:num->B) (a1:num->C) (s2:num->bool) (f2:num->B)
      (a2:num->C) (P:B->C->bool) (u:B->C->D) (r:D ring) (v:B->C->E)
      (r':E ring).
          FINITE s1 /\ (!t. t IN s1 ==> P (f1 t) (a1 t)) /\
          FINITE s2 /\ (!t. t IN s2 ==> P (f2 t) (a2 t))
          ==> ?s (ff:num->B) (a:num->C).
                FINITE s /\ (!t. t IN s ==> P (ff t) (a t)) /\
                ring_add r (ring_sum r s1 (\t. u (f1 t) (a1 t)))
                           (ring_sum r s2 (\t. u (f2 t) (a2 t))) =
                ring_sum r s (\t. u (ff t) (a t)) /\
                ring_add r' (ring_sum r' s1 (\t. v (f1 t) (a1 t)))
                            (ring_sum r' s2 (\t. v (f2 t) (a2 t))) =
                ring_sum r' s (\t. v (ff t) (a t))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`IMAGE (\t:num. t,T) s1 UNION IMAGE (\t:num. t,F) s2`;
      `\p:num#bool. if SND p then (f1:num->B)(FST p) else f2(FST p)`;
      `\p:num#bool. if SND p then (a1:num->C)(FST p) else a2(FST p)`;
      `P:B->C->bool`; `u:B->C->D`; `r:D ring`; `v:B->C->E`; `r':E ring`]
     d3_numrep) THEN
    ASM_SIMP_TAC[d3_split; FINITE_UNION; FINITE_IMAGE; FORALL_IN_UNION;
                 FORALL_IN_IMAGE; FST; SND] THEN
    MESON_TAC[]) in
  let d3_negrep = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (s:num->bool) (ff:num->B) (a:num->C).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(l,l') j /\ av subring_of k' /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          FINITE s /\ (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av)
          ==> (!t. t IN s ==> ring_neg l (ff t) IN ring_carrier l /\
                              a t IN av) /\
              ring_sum l' s (\t. ring_mul l' (j(ring_neg l (ff t))) (h'(a t))) =
              ring_neg l' (ring_sum l' s (\t. ring_mul l' (j(ff t))
                                                       (h'(a t)))) /\
              ring_sum l s (\t. ring_mul l (ring_neg l (ff t)) (h(sg(a t)))) =
              ring_neg l (ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:C. y IN av ==> (h':C->D) y IN ring_carrier l' /\
                        (h:A->B)((sg:C->A) y) IN ring_carrier l`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:C) IN ring_carrier k' /\ (sg:C->A) y IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[subring_of; SUBSET];
          UNDISCH_TAC `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`
          THEN REWRITE_TAC[ring_homomorphism] THEN
          DISCH_THEN(MP_TAC o CONJUNCT1) THEN
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                       FORALL_IN_IMAGE]];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:num. t IN s ==> (j:B->D)((ff:num->B) t) IN ring_carrier l' /\
                        (h':C->D)((a:num->C) t) IN ring_carrier l' /\
                        (h:A->B)((sg:C->A)(a t)) IN ring_carrier l /\
                        ff t IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_NEG
      (ASSUME `ring_homomorphism(l,l') (j:B->D)`)) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    CONJ_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_LNEG]) in
  let d3_prodsum = prove
   (`!(r:A ring) (s1:num->bool) (s2:num->bool) (g1:num->A) (g2:num->A).
          FINITE s1 /\ FINITE s2 /\
          (!t. t IN s1 ==> g1 t IN ring_carrier r) /\
          (!t. t IN s2 ==> g2 t IN ring_carrier r)
          ==> ring_mul r (ring_sum r s1 g1) (ring_sum r s2 g2) =
              ring_sum r {i,j | i IN s1 /\ j IN s2}
                       (\p. ring_mul r (g1(FST p)) (g2(SND p)))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s1:num->bool) (\i. ring_sum r (s2:num->bool)
          (\j. ring_mul r ((g1:num->A) i) ((g2:num->A) j)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
      ASM_SIMP_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s1:num->bool`; `\i:num. (s2:num->bool)`;
                   `\i j:num. ring_mul r ((g1:num->A) i) ((g2:num->A) j)`]
           RING_SUM_SUM_PRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]) in
  let d3_mulid = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (s1:num->bool) (f1:num->B) (a1:num->C) (s2:num->bool) (f2:num->B)
      (a2:num->C).
      ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
      ring_homomorphism(l,l') j /\ av subring_of k' /\
      ring_homomorphism(subring_generated k' av,k) sg /\
      FINITE s1 /\ (!t. t IN s1 ==> f1 t IN ring_carrier l /\ a1 t IN av) /\
      FINITE s2 /\ (!t. t IN s2 ==> f2 t IN ring_carrier l /\ a2 t IN av)
      ==> ring_mul l' (ring_sum l' s1 (\t. ring_mul l' (j(f1 t)) (h'(a1 t))))
                      (ring_sum l' s2 (\t. ring_mul l' (j(f2 t)) (h'(a2 t)))) =
          ring_sum l' {p,q | p IN s1 /\ q IN s2}
           (\t. ring_mul l' (j(ring_mul l (f1(FST t)) (f2(SND t))))
                            (h'(ring_mul k' (a1(FST t)) (a2(SND t))))) /\
          ring_mul l (ring_sum l s1 (\t. ring_mul l (f1 t) (h(sg(a1 t)))))
                     (ring_sum l s2 (\t. ring_mul l (f2 t) (h(sg(a2 t))))) =
          ring_sum l {p,q | p IN s1 /\ q IN s2}
           (\t. ring_mul l (ring_mul l (f1(FST t)) (f2(SND t)))
                           (h(sg(ring_mul k' (a1(FST t)) (a2(SND t))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y:C. y IN av ==> y IN ring_carrier k' /\
                                    (sg:C->A) y IN ring_carrier k`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[subring_of; SUBSET];
        UNDISCH_TAC `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`
        THEN REWRITE_TAC[ring_homomorphism] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                     FORALL_IN_IMAGE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:C. x IN av /\ y IN av
              ==> ring_mul k' x y IN av /\
                  (sg:C->A)(ring_mul k' x y) = ring_mul k (sg x) (sg y)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul k' x y IN (av:C->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[subring_of]; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`x:C`; `y:C`] (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`))) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:num. (t IN s1 ==> (j:B->D)((f1:num->B) t) IN ring_carrier l' /\
                 (h':C->D)((a1:num->C) t) IN ring_carrier l' /\
                 (h:A->B)((sg:C->A)(a1 t)) IN ring_carrier l /\
                 f1 t IN ring_carrier l /\ a1 t IN ring_carrier k' /\
                 sg(a1 t) IN ring_carrier k /\ a1 t IN av) /\
              (t IN s2 ==> j((f2:num->B) t) IN ring_carrier l' /\
                 h'((a2:num->C) t) IN ring_carrier l' /\
                 h(sg(a2 t)) IN ring_carrier l /\
                 f2 t IN ring_carrier l /\ a2 t IN ring_carrier k' /\
                 sg(a2 t) IN ring_carrier k /\ a2 t IN av)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THEN
    (W(MP_TAC o PART_MATCH (lhand o rand) d3_prodsum o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(l,l') (j:B->D)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k',l') (h':C->D)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:Z ring) (ring_mul r x y) (ring_mul r z w) =
      ring_mul r (ring_mul r x z) (ring_mul r y w)`) THEN
    ASM_SIMP_TAC[])) in
  let d3_mulrep = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (s1:num->bool) (f1:num->B) (a1:num->C) (s2:num->bool) (f2:num->B)
      (a2:num->C).
      ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
      ring_homomorphism(l,l') j /\ av subring_of k' /\
      ring_homomorphism(subring_generated k' av,k) sg /\
      FINITE s1 /\ (!t. t IN s1 ==> f1 t IN ring_carrier l /\ a1 t IN av) /\
      FINITE s2 /\ (!t. t IN s2 ==> f2 t IN ring_carrier l /\ a2 t IN av)
      ==> ?s (ff:num->B) (a:num->C).
            FINITE s /\ (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
            ring_mul l'
             (ring_sum l' s1 (\t. ring_mul l' (j(f1 t)) (h'(a1 t))))
             (ring_sum l' s2 (\t. ring_mul l' (j(f2 t)) (h'(a2 t)))) =
            ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))) /\
            ring_mul l (ring_sum l s1 (\t. ring_mul l (f1 t) (h(sg(a1 t)))))
                       (ring_sum l s2 (\t. ring_mul l (f2 t) (h(sg(a2 t))))) =
            ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `j:B->D`; `av:C->bool`; `sg:C->A`;
      `s1:num->bool`; `f1:num->B`; `a1:num->C`; `s2:num->bool`;
      `f2:num->B`; `a2:num->C`] d3_mulid) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`{p,q | p IN (s1:num->bool) /\ q IN (s2:num->bool)}`;
      `\t:num#num. ring_mul l ((f1:num->B)(FST t)) ((f2:num->B)(SND t))`;
      `\t:num#num. ring_mul k' ((a1:num->C)(FST t)) ((a2:num->C)(SND t))`;
      `\(x:B) (y:C). x IN ring_carrier l /\ y IN (av:C->bool)`;
      `\(x:B) (y:C). ring_mul l' ((j:B->D) x) ((h':C->D) y)`; `l':D ring`;
      `\(x:B) (y:C). ring_mul l x ((h:A->B)((sg:C->A) y))`; `l:B ring`]
     d3_numrep) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_PRODUCT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
        CONJ_TAC THENL [ASM_SMT_TAC[RING_MUL]; ASM_SMT_TAC[subring_of]]];
      MESON_TAC[]]) in
  let d3_phiops = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (fph:D->B) (R:D->bool).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(l,l') j /\ av subring_of k' /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!(s:num->bool) (ff:num->B) (a:num->C).
                FINITE s /\
                (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av)
                ==> fph(ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))) =
                    ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t))))) /\
          (!y. y IN R <=>
               ?(s:num->bool) (ff:num->B) (a:num->C).
                 FINITE s /\
                 (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
                 y = ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))))
          ==> (!x. x IN R ==> ring_neg l' x IN R /\
                              fph(ring_neg l' x) = ring_neg l (fph x)) /\
              (!x y. x IN R /\ y IN R
                     ==> ring_add l' x y IN R /\
                         fph(ring_add l' x y) = ring_add l (fph x) (fph y) /\
                         ring_mul l' x y IN R /\
                         fph(ring_mul l' x y) = ring_mul l (fph x) (fph y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:D` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `ff:num->B`
        (X_CHOOSE_THEN `a:num->C` STRIP_ASSUME_TAC))) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
        `h:A->B`; `h':C->D`; `j:B->D`; `av:C->bool`; `sg:C->A`;
        `s:num->bool`; `ff:num->B`; `a:num->C`] d3_negrep) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o ONCE_REWRITE_RULE[EQ_SYM_EQ]) THEN
      CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`s:num->bool`; `\t:num. ring_neg l ((ff:num->B) t)`; `a:num->C`] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:D`; `y:D`] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `s1:num->bool` (X_CHOOSE_THEN `f1:num->B`
         (X_CHOOSE_THEN `a1:num->C` STRIP_ASSUME_TAC)))
       (X_CHOOSE_THEN `s2:num->bool` (X_CHOOSE_THEN `f2:num->B`
         (X_CHOOSE_THEN `a2:num->C` STRIP_ASSUME_TAC)))) THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
      MP_TAC(ISPECL
       [`s1:num->bool`; `f1:num->B`; `a1:num->C`; `s2:num->bool`;
        `f2:num->B`; `a2:num->C`;
        `\(u:B) (w:C). u IN ring_carrier l /\ w IN (av:C->bool)`;
        `\(u:B) (w:C). ring_mul l' ((j:B->D) u) ((h':C->D) w)`; `l':D ring`;
        `\(u:B) (w:C). ring_mul l u ((h:A->B)((sg:C->A) w))`; `l:B ring`]
       d3_addrep) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s3:num->bool` (X_CHOOSE_THEN `f3:num->B`
        (X_CHOOSE_THEN `a3:num->C` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
        `h:A->B`; `h':C->D`; `j:B->D`; `av:C->bool`; `sg:C->A`;
        `s1:num->bool`; `f1:num->B`; `a1:num->C`; `s2:num->bool`;
        `f2:num->B`; `a2:num->C`] d3_mulrep) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s4:num->bool` (X_CHOOSE_THEN `f4:num->B`
        (X_CHOOSE_THEN `a4:num->C` STRIP_ASSUME_TAC))) THEN
      REPEAT CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`s3:num->bool`; `f3:num->B`; `a3:num->C`] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        MAP_EVERY EXISTS_TAC [`s4:num->bool`; `f4:num->B`; `a4:num->C`] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]]) in
  let d3_phisingle = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (fph:D->B) (R:D->bool).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(l,l') j /\ av subring_of k' /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!(s:num->bool) (ff:num->B) (a:num->C).
                FINITE s /\
                (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av)
                ==> fph(ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))) =
                    ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t))))) /\
          (!y. y IN R <=>
               ?(s:num->bool) (ff:num->B) (a:num->C).
                 FINITE s /\
                 (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
                 y = ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))))
          ==> (!f. f IN ring_carrier l ==> j f IN R /\ fph(j f) = f) /\
              (!c. c IN av ==> h' c IN R /\ fph(h' c) = h(sg c)) /\
              ring_0 l' IN R /\ fph(ring_0 l') = ring_0 l /\
              ring_1 l' IN R /\ fph(ring_1 l') = ring_1 l /\
              (!x. x IN R ==> x IN ring_carrier l' /\ fph x IN ring_carrier l)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y:C. y IN av ==> y IN ring_carrier k' /\ (sg:C->A) y IN ring_carrier k /\
                        (h':C->D) y IN ring_carrier l' /\
                        (h:A->B)(sg y) IN ring_carrier l`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:C) IN ring_carrier k' /\ (sg:C->A) y IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(CONJUNCT1(REWRITE_RULE[subring_of]
            (ASSUME `(av:C->bool) subring_of k'`))) THEN
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          UNDISCH_TAC `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`
          THEN REWRITE_TAC[ring_homomorphism] THEN
          DISCH_THEN(MP_TAC o CONJUNCT1) THEN
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                       FORALL_IN_IMAGE]];
        ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
         [EXISTS_TAC `k':C ring`; EXISTS_TAC `k:A ring`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!f:B. f IN ring_carrier l ==> (j:B->D) f IN ring_carrier l'`
    ASSUME_TAC THENL
     [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 k' IN (av:C->bool)` ASSUME_TAC THENL
     [MP_TAC(ASSUME `(av:C->bool) subring_of k'`) THEN MESON_TAC[subring_of];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> ASSUME_TAC(REWRITE_RULE[SUBRING_GENERATED]
       (MATCH_MP RING_HOMOMORPHISM_1 (ASSUME t))))
     [`ring_homomorphism(k,l) (h:A->B)`; `ring_homomorphism(k',l') (h':C->D)`;
      `ring_homomorphism(l,l') (j:B->D)`;
      `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`] THEN
    SUBGOAL_THEN
     `!(f:B) (c:C). f IN ring_carrier l /\ c IN av
          ==> ring_mul l' ((j:B->D) f) ((h':C->D) c) IN R /\
              (fph:D->B)(ring_mul l' (j f) (h' c)) =
              ring_mul l f ((h:A->B)((sg:C->A) c))`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`f:B`; `c:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul l' ((j:B->D) f) ((h':C->D) c) =
        ring_sum l' {0} (\t:num. ring_mul l' (j f) (h' c)) /\
        ring_mul l f ((h:A->B)((sg:C->A) c)) =
        ring_sum l {0} (\t:num. ring_mul l f (h(sg c)))`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_SIMP_TAC[RING_SUM_SING; RING_MUL]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXISTS_TAC [`{0}`; `\t:num. (f:B)`; `\t:num. (c:C)`] THEN
        ASM_REWRITE_TAC[FINITE_SING; IN_SING];
        FIRST_ASSUM(MP_TAC o SPECL [`{0}`; `\t:num. (f:B)`; `\t:num. (c:C)`])
        THEN REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[FINITE_SING; IN_SING]; DISCH_THEN ACCEPT_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 l' IN R /\ (fph:D->B)(ring_1 l') = ring_1 l`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`ring_1 l:B`; `ring_1 k':C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l' ((j:B->D)(ring_1 l)) ((h':C->D)(ring_1 k')) = ring_1 l' /\
        ring_mul l (ring_1 l) ((h:A->B)((sg:C->A)(ring_1 k'))) = ring_1 l`
      (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B. f IN ring_carrier l ==> (j:B->D) f IN R /\ (fph:D->B)(j f) = f`
    ASSUME_TAC THENL
     [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`f:B`; `ring_1 k':C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l' ((j:B->D) f) ((h':C->D)(ring_1 k')) = j f /\
        ring_mul l f ((h:A->B)((sg:C->A)(ring_1 k'))) = f`
      (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:C. c IN av ==> (h':C->D) c IN R /\
                        (fph:D->B)(h' c) = (h:A->B)((sg:C->A) c)`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`ring_1 l:B`; `c:C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l' ((j:B->D)(ring_1 l)) ((h':C->D) c) = h' c /\
        ring_mul l (ring_1 l) ((h:A->B)((sg:C->A) c)) = h(sg c)`
      (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 l' IN R /\ (fph:D->B)(ring_0 l') = ring_0 l`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXISTS_TAC
         [`{}:num->bool`; `\t:num. (ring_0 l:B)`; `\t:num. (ring_0 k':C)`] THEN
        REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RING_SUM_CLAUSES];
        FIRST_ASSUM(MP_TAC o SPECL
         [`{}:num->bool`; `\t:num. (ring_0 l:B)`; `\t:num. (ring_0 k':C)`]) THEN
        REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RING_SUM_CLAUSES]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:D. x IN R ==> x IN ring_carrier l' /\ (fph:D->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:D` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `ff:num->B`
        (X_CHOOSE_THEN `a:num->C` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_SUM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let d3_phiring = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (fph:D->B) (R:D->bool).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(l,l') j /\ av subring_of k' /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!(s:num->bool) (ff:num->B) (a:num->C).
                FINITE s /\
                (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av)
                ==> fph(ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))) =
                    ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t))))) /\
          (!y. y IN R <=>
               ?(s:num->bool) (ff:num->B) (a:num->C).
                 FINITE s /\
                 (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
                 y = ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))))
          ==> R subring_of l' /\
              ring_homomorphism(subring_generated l' R,l) fph /\
              (!f. f IN ring_carrier l ==> j f IN R /\ fph(j f) = f) /\
              (!c. c IN av ==> h' c IN R /\ fph(h' c) = h(sg c))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP d3_phisingle th) THEN
                         MP_TAC(MATCH_MP d3_phiops th)) THEN
    STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(R:D->bool) subring_of l'` ASSUME_TAC THENL
     [REWRITE_TAC[subring_of; SUBSET] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE]) in
  let d3_lin2 = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) s (ff:X->B) (a:X->C)
      (d:X->A) (a0:C).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(k,k') i /\ ring_homomorphism(l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\ FINITE s /\
          (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN ring_carrier k' /\
                          d t IN ring_carrier k) /\
          a0 IN ring_carrier k'
          ==> ring_sum l' s (\t. ring_mul l' (j(ff t))
                   (h'(ring_sub k' (a t) (ring_mul k' (i(d t)) a0)))) =
              ring_sub l' (ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t))))
               (ring_mul l' (j(ring_sum l s (\t. ring_mul l (ff t) (h(d t)))))
                 (h' a0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h':C->D) a0 IN ring_carrier l'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:X. t IN s
            ==> (h:A->B)(d t) IN ring_carrier l /\
                (i:A->C)(d t) IN ring_carrier k' /\
                (j:B->D)(ff t) IN ring_carrier l' /\
                (h':C->D)(a t) IN ring_carrier l' /\
                h'(i(d t)) IN ring_carrier l' /\
                ring_mul k' (i(d t)) a0 IN ring_carrier k' /\
                ring_mul l (ff t) (h(d t)) IN ring_carrier l /\
                ring_mul l' (j(ff t)) (h'(a t)) IN ring_carrier l' /\
                ring_mul l' (j(ff t)) (h'(i(d t))) IN ring_carrier l' /\
                ring_mul l' (ring_mul l' (j(ff t)) (h'(i(d t)))) (h' a0)
                IN ring_carrier l'`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(h:A->B)(d(t:X)) IN ring_carrier l /\
        (i:A->C)(d t) IN ring_carrier k' /\
        (j:B->D)(ff t) IN ring_carrier l' /\
        (h':C->D)(a t) IN ring_carrier l' /\ h'(i(d t)) IN ring_carrier l'`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\t:X. ring_mul l ((ff:X->B) t) ((h:A->B)(d t))`; `s:X->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(l,l') (j:B->D)`))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sum l' s ((j:B->D) o (\t:X. ring_mul l (ff t) ((h:A->B)(d t)))) =
      ring_sum l' s (\t. ring_mul l' (j(ff t)) ((h':C->D)((i:A->C)(d t))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:X` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      MP_TAC(SPECL [`(ff:X->B) t`; `(h:A->B)(d(t:X))`]
        (MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(l,l') (j:B->D)`))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l' s (\t:X. ring_mul l' ((j:B->D)(ff t))
         ((h':C->D)(ring_sub k' (a t) (ring_mul k' ((i:A->C)(d t)) a0)))) =
      ring_sum l' s (\t. ring_sub l' (ring_mul l' (j(ff t)) (h'(a t)))
         (ring_mul l' (ring_mul l' (j(ff t)) (h'(i(d t)))) (h' a0)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:X` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`(a:X->C) t`; `ring_mul k' ((i:A->C)(d(t:X))) a0`]
        (MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(k',l') (h':C->D)`))) THEN
      MP_TAC(SPECL [`(i:A->C)(d(t:X))`; `a0:C`]
        (MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(k',l') (h':C->D)`))) THEN
      ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_SUB_LDISTRIB; RING_MUL; RING_MUL_ASSOC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_RMUL]) in
  let d3_avin = prove
   (`!k l k' l' (h:A->B) (h':C->D) (av:C->bool) (sg:C->A) (fph:D->B)
      (R:D->bool) (Om:E ring) (e:B->E) (oo:D->bool) (g:D->E).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_monomorphism(k',l') h' /\
          field k' /\ field l' /\ valuation_subring k' av /\
          (!y. y IN av
               ==> (sg y = ring_0 k <=>
                    y = ring_0 k' \/ ~(ring_inv k' y IN av))) /\
          (!c. c IN av ==> h' c IN R /\ fph(h' c) = h(sg c)) /\
          ring_homomorphism(l,Om) e /\
          R SUBSET oo /\ (!x. x IN R ==> g x = e(fph x)) /\
          (!x. x IN oo
               ==> (g x = ring_0 Om <=>
                    x = ring_0 l' \/ ~(ring_inv l' x IN oo)))
          ==> !x. x IN ring_carrier k' ==> (h' x IN oo <=> x IN av)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    EQ_TAC THENL [ALL_TAC; ASM_SMT_TAC[SUBSET]] THEN
    DISCH_TAC THEN REFUTE_THEN ASSUME_TAC THEN
    UNDISCH_TAC `valuation_subring k' (av:C->bool)` THEN
    REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x:C = ring_0 k')` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k' (x:C) IN av` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k' (ring_inv k' x) = (x:C)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV_INV THEN REWRITE_TAC[ring_unit] THEN
      ASM_SMT_TAC[FIELD_MUL_RINV; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sg:C->A)(ring_inv k' x) = ring_0 k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h':C->D)(ring_inv k' x) IN oo /\
      (g:D->E)(h'(ring_inv k' x)) = ring_0 Om`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(e:B->E)(fph((h':C->D)(ring_inv k' x)))` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l' ((h':C->D)(ring_inv k' x)) = h' x`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_inv k' x:C`) THEN
      ASM_SMT_TAC[RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h':C->D)(ring_inv k' x) = ring_0 l' \/
      ~(ring_inv l' (h'(ring_inv k' x)) IN oo)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `ring_inv k' x:C`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SMT_TAC[RING_INV; FIELD_INV_EQ_0]) in
  let d3_rho = prove
   (`!l k' l' (h:A->B) (h':C->D) (j:B->D) (av:C->bool) (sg:C->A)
      (Om:E ring) (e:B->E) (oo:D->bool) (g:D->E).
          ring_monomorphism(l,Om) e /\ valuation_subring l' oo /\
          ring_homomorphism(subring_generated l' oo,Om) g /\
          IMAGE g oo SUBSET IMAGE e (ring_carrier l) /\
          (!x. x IN ring_carrier k' ==> (h' x IN oo <=> x IN av)) /\
          (!x. x IN oo
               ==> (g x = ring_0 Om <=>
                    x = ring_0 l' \/ ~(ring_inv l' x IN oo))) /\
          (!c. c IN av
               ==> h' c IN oo /\ h(sg c) IN ring_carrier l /\
                   g(h' c) = e(h(sg c))) /\
          (!f. f IN ring_carrier l ==> j f IN oo /\ g(j f) = e f) /\
          (!f. f IN ring_carrier l' /\ ~(f = ring_0 l')
               ==> ?c. c IN ring_carrier k' /\ ring_mul l' (h' c) f IN oo /\
                       ~(g(ring_mul l' (h' c) f) = ring_0 Om))
          ==> ?rho. regular_prolongation (k',l') h' av (l,h o sg) (oo,rho) /\
                    (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l' oo) = (oo:D->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_SMT_TAC[valuation_subring];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`g:D->E`; `e:B->E`; `subring_generated l' (oo:D->bool)`;
                   `l:B ring`; `Om:E ring`]
      RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:D->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `rho:D->B` THEN
    SUBGOAL_THEN `!x:D. x IN oo ==> (rho:D->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y z:B. y IN ring_carrier l /\ z IN ring_carrier l /\
              (e:B->E) y = e z ==> y = z`
    ASSUME_TAC THENL [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:B->E)(ring_0 l) = ring_0 Om` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:D. x IN oo ==> ((rho:D->B) x = ring_0 l <=> (g:D->E) x = ring_0 Om)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:B. f IN ring_carrier l ==> (j:B->D) f IN oo /\ (rho:D->B)(j f) = f`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[regular_prolongation; o_THM] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[]]) in
  let d3_vmin = prove
   (`!(k':C ring) (av:C->bool) (s:X->bool) (a:X->C).
          valuation_subring k' av /\ FINITE s /\ ~(s = {}) /\
          (!t. t IN s ==> a t IN ring_carrier k' /\ ~(a t = ring_0 k'))
          ==> ?t0. t0 IN s /\
                   !t. t IN s
                       ==> ring_mul k' (a t) (ring_inv k' (a t0)) IN av`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring; subring_of] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    SPEC_TAC(`s:X->bool`,`s:X->bool`) THEN
    REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; EXISTS_IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`x:X`; `u:X->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k' ((a:X->C) x) (ring_inv k' (a x)) IN (av:C->bool)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    ASM_CASES_TAC `u:X->bool = {}` THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
    REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:X->C) y IN ring_carrier k' /\ ~(a y = ring_0 k')`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k' ((a:X->C) x) (ring_inv k' (a y)) IN (av:C->bool) \/
      ring_mul k' (a y) (ring_inv k' (a x)) IN av`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_inv k' (ring_mul k' ((a:X->C) x) (ring_inv k' (a y))) =
        ring_mul k' (a y) (ring_inv k' (a x))`
      (SUBST1_TAC o SYM) THENL
       [ASM_SIMP_TAC[RING_INV_MUL; RING_INV] THEN
        ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_INV];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0]];
      DISJ2_TAC THEN EXISTS_TAC `y:X` THEN ASM_REWRITE_TAC[];
      DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `t:X` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:X->C) t IN ring_carrier k'` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k' ((a:X->C) t) (ring_inv k' (a x)) =
        ring_mul k' (ring_mul k' (a t) (ring_inv k' (a y)))
                    (ring_mul k' (a y) (ring_inv k' (a x)))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL] THEN
        AP_TERM_TAC THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
        ASM_MESON_TAC[]]]) in
  let d3_minrep = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (av:C->bool)
      (s:X->bool) (ff:X->B) (a:X->C).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(k,k') i /\ ring_homomorphism(l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          av subring_of k' /\ (!c. c IN ring_carrier k ==> i c IN av) /\
          FINITE s /\
          (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
          (!(s':X->bool) (ff':X->B) (a':X->C).
             FINITE s' /\
             (!t. t IN s' ==> ff' t IN ring_carrier l /\ a' t IN av) /\
             ring_sum l' s' (\t. ring_mul l' (j(ff' t)) (h'(a' t))) =
             ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))
             ==> CARD s <= CARD s')
          ==> (!t. t IN s ==> ~(a t = ring_0 k')) /\
              ~(?(b:X->A) t0. t0 IN s /\
                   (!t. t IN s ==> b t IN ring_carrier k) /\
                   b t0 = ring_1 k /\
                   ring_sum l s (\t. ring_mul l (ff t) (h(b t))) = ring_0 l)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:C. x IN av ==> x IN ring_carrier k'` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!(a':X->C) (t0:X). t0 IN s /\ (!t. t IN s ==> a' t IN av) /\
         a' t0 = ring_0 k' /\
         ring_sum l' s (\t. ring_mul l' ((j:B->D)((ff:X->B) t))
                                        ((h':C->D)(a' t))) =
         ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'((a:X->C) t)))
         ==> F`
    (LABEL_TAC "drop") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`s DELETE (t0:X)`; `ff:X->B`; `a':X->C`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN CONJ_TAC THENL
         [X_GEN_TAC `t:X` THEN STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_SUM_SUPERSET THEN
        REWRITE_TAC[DELETE_SUBSET; IN_DELETE;
                    TAUT `p /\ ~(p /\ ~q) <=> p /\ q`] THEN
        X_GEN_TAC `t:X` THEN STRIP_TAC THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(h':C->D)(ring_0 k') = ring_0 l'` SUBST1_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC RING_MUL_RZERO THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CARD_DELETE] THEN
      SUBGOAL_THEN `~(CARD(s:X->bool) = 0)` MP_TAC THENL
       [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        EXISTS_TAC `t0:X` THEN ASM_REWRITE_TAC[];
        ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t0:X` THEN REPEAT DISCH_TAC THEN
      REMOVE_THEN "drop" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`a:X->C`; `t0:X`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`b:X->A`; `t0:X`] THEN STRIP_TAC THEN
    REMOVE_THEN "drop" MATCH_MP_TAC THEN
    EXISTS_TAC `\t:X. ring_sub (k':C ring) ((a:X->C) t)
                  (ring_mul k' ((i:A->C)((b:X->A) t)) (a t0))` THEN
    EXISTS_TAC `t0:X` THEN BETA_TAC THEN
    SUBGOAL_THEN `!t:X. t IN s ==> (i:A->C)(b t) IN av` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:X->C) t0 IN ring_carrier k'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(i:A->C)(ring_1 k) = ring_1 k'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `t:X` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL];
      ASM_SIMP_TAC[RING_MUL_LID; RING_SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `s:X->bool`; `ff:X->B`;
      `a:X->C`; `b:X->A`; `(a:X->C) t0`] d3_lin2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(j:B->D)(ring_0 l) = ring_0 l'` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h':C->D)((a:X->C) t0) IN ring_carrier l'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO; RING_SUM]) in
  let d3_scale = prove
   (`!(k':C ring) (l:B ring) (l':D ring) (h':C->D) (j:B->D) (s:num->bool)
      (ff:num->B) (a:num->C) (c:C).
          ring_homomorphism(k',l') h' /\ ring_homomorphism(l,l') j /\
          FINITE s /\ c IN ring_carrier k' /\
          (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN ring_carrier k')
          ==> ring_mul l' (h' c)
                (ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))) =
              ring_sum l' s
                (\t. ring_mul l' (j(ff t)) (h'(ring_mul k' (a t) c)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h':C->D) c IN ring_carrier l'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:num. t IN s ==> (j:B->D)((ff:num->B) t) IN ring_carrier l' /\
                         (h':C->D)((a:num->C) t) IN ring_carrier l' /\
                         ring_mul l' (j(ff t)) (h'(a t)) IN ring_carrier l'`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(j:B->D)((ff:num->B) t) IN ring_carrier l' /\
                    (h':C->D)((a:num->C) t) IN ring_carrier l'`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
         [EXISTS_TAC `l:B ring`; EXISTS_TAC `k':C ring`] THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_MUL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l':D ring`;
      `\t:num. ring_mul l' ((j:B->D)((ff:num->B) t)) ((h':C->D)((a:num->C) t))`;
      `(h':C->D) c`; `s:num->bool`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k',l') (h':C->D)`)] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:D ring) x (ring_mul r y z) =
      ring_mul r y (ring_mul r z x)`) THEN
    ASM_SIMP_TAC[]) in
  let d3_pf = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (av:C->bool)
      (sg:C->A) (fph:D->B) (R:D->bool) (r:D).
          ring_homomorphism(k,l) h /\ ring_homomorphism(k',l') h' /\
          ring_homomorphism(k,k') i /\ ring_homomorphism(l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          valuation_subring k' av /\ (!c. c IN ring_carrier k ==> i c IN av) /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!(s:num->bool) (ff:num->B) (a:num->C).
                FINITE s /\
                (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av)
                ==> fph(ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))) =
                    ring_sum l s (\t. ring_mul l (ff t) (h(sg(a t))))) /\
          (!y. y IN R <=>
               ?(s:num->bool) (ff:num->B) (a:num->C).
                 FINITE s /\
                 (!t. t IN s ==> ff t IN ring_carrier l /\ a t IN av) /\
                 y = ring_sum l' s (\t. ring_mul l' (j(ff t)) (h'(a t)))) /\
          r IN R /\ ~(r = ring_0 l')
          ==> ?c. c IN ring_carrier k' /\ ~(c = ring_0 k') /\
                  ring_mul l' (h' c) r IN R /\
                  ~(fph(ring_mul l' (h' c) r) = ring_0 l)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SUBGOAL_THEN `!x:C. x IN av ==> x IN ring_carrier k'` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBRING_OF_IMP_SUBSET THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?n (s1:num->bool) (f1:num->B) (a1:num->C). FINITE s1 /\
        (!t. t IN s1 ==> f1 t IN ring_carrier l /\ a1 t IN av) /\
        r = ring_sum l' s1 (\t. ring_mul l' ((j:B->D)(f1 t)) ((h':C->D)(a1 t)))
        /\ CARD s1 = n`
    MP_TAC THENL
     [UNDISCH_TAC `(r:D) IN R` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `ff:num->B`
        (X_CHOOSE_THEN `a:num->C` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`CARD(s:num->bool)`; `s:num->bool`; `ff:num->B`; `a:num->C`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN BETA_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `ff:num->B`
       (X_CHOOSE_THEN `a:num->C` STRIP_ASSUME_TAC))) (LABEL_TAC "min"))) THEN
    SUBGOAL_THEN `~(s:num->bool = {})` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(r:D = ring_0 l')` THEN
      ASM_REWRITE_TAC[RING_SUM_CLAUSES]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `r:D`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `av:C->bool`;
      `s:num->bool`; `ff:num->B`; `a:num->C`] d3_minrep) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`s':num->bool`; `ff':num->B`; `a':num->C`] THEN
      STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
      USE_THEN "min" (MP_TAC o SPEC `CARD(s':num->bool)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
      MAP_EVERY EXISTS_TAC [`s':num->bool`; `ff':num->B`; `a':num->C`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nob"))] THEN
    MP_TAC(ISPECL [`k':C ring`; `av:C->bool`; `s:num->bool`; `a:num->C`]
      d3_vmin) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t0:num` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `(a:num->C) t0 IN ring_carrier k' /\ ~(a t0 = ring_0 k')`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k' ((a:num->C) t0) IN ring_carrier k'` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l:B ring`; `l':D ring`; `h':C->D`; `j:B->D`;
      `s:num->bool`; `ff:num->B`; `a:num->C`; `ring_inv k' ((a:num->C) t0)`]
      d3_scale) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    EXISTS_TAC `ring_inv k' ((a:num->C) t0)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_INV_EQ_0];
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`s:num->bool`; `ff:num->B`;
        `\t:num. ring_mul k' ((a:num->C) t) (ring_inv k' (a t0))`] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPECL [`s:num->bool`; `ff:num->B`;
      `\t:num. ring_mul k' ((a:num->C) t) (ring_inv k' (a t0))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "nob" (MP_TAC o BETA_RULE o SPECL
     [`\t:num. (sg:C->A)(ring_mul k' ((a:num->C) t) (ring_inv k' (a t0)))`;
      `t0:num`]) THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ c ==> ~(a /\ b /\ c /\ d) ==> ~d`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated k' (av:C->bool)` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
      MP_TAC(ISPECL [`subring_generated k' (av:C->bool)`; `k:A ring`;
        `sg:C->A`] RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[SUBRING_GENERATED]]) in
  let d3_fi_add = prove
   (`!(f:D ring) r1 s1 r2 s2.
       field f /\ r1 IN ring_carrier f /\ s1 IN ring_carrier f /\
       r2 IN ring_carrier f /\ s2 IN ring_carrier f /\
       ~(s1 = ring_0 f) /\ ~(s2 = ring_0 f)
       ==> ring_add f (ring_mul f r1 (ring_inv f s1))
                      (ring_mul f r2 (ring_inv f s2)) =
           ring_mul f (ring_add f (ring_mul f r1 s2) (ring_mul f r2 s1))
                      (ring_inv f (ring_mul f s1 s2))`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let d3_fi_mul = prove
   (`!(f:D ring) r1 s1 r2 s2.
       field f /\ r1 IN ring_carrier f /\ s1 IN ring_carrier f /\
       r2 IN ring_carrier f /\ s2 IN ring_carrier f /\
       ~(s1 = ring_0 f) /\ ~(s2 = ring_0 f)
       ==> ring_mul f (ring_mul f r1 (ring_inv f s1))
                      (ring_mul f r2 (ring_inv f s2)) =
           ring_mul f (ring_mul f r1 r2) (ring_inv f (ring_mul f s1 s2))`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let d3_fi_neg = prove
   (`!(f:D ring) r s.
       field f /\ r IN ring_carrier f /\ s IN ring_carrier f /\
       ~(s = ring_0 f)
       ==> ring_neg f (ring_mul f r (ring_inv f s)) =
           ring_mul f (ring_neg f r) (ring_inv f s)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let d3_fi_inv = prove
   (`!(f:D ring) r s.
       field f /\ r IN ring_carrier f /\ s IN ring_carrier f /\
       ~(r = ring_0 f) /\ ~(s = ring_0 f)
       ==> ring_inv f (ring_mul f r (ring_inv f s)) =
           ring_mul f s (ring_inv f r)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let d3_hnz = prove
   (`!k' l' (h':C->D) w.
          field k' /\ field l' /\ ring_homomorphism(k',l') h' /\
          w IN ring_carrier k' /\ ~(w = ring_0 k')
          ==> ~(h' w = ring_0 l')`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 k':C`) THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [RING_MONOMORPHISM])
      THEN REWRITE_TAC[EXTENSION; IN_SING; ring_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:C`) THEN ASM_REWRITE_TAC[]]) in
  let d3_fracsf = prove
   (`!(l':D ring) (R:D->bool).
       field l' /\ R subring_of l'
       ==> {y | y IN ring_carrier l' /\
                ?r s. r IN R /\ s IN R /\ ~(s = ring_0 l') /\
                      y = ring_mul l' r (ring_inv l' s)} subfield_of l'`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    SUBGOAL_THEN `!x:D. x IN R ==> x IN ring_carrier l'` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
    ASM_REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `x:D` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r:D` (X_CHOOSE_THEN `s:D` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      ASM_CASES_TAC `r:D = ring_0 l'` THENL
       [MAP_EVERY EXISTS_TAC [`ring_0 l':D`; `ring_1 l':D`] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_INV_0; FIELD_NONTRIVIAL;
          RING_INV_1; RING_1];
        MAP_EVERY EXISTS_TAC [`s:D`; `r:D`] THEN ASM_SIMP_TAC[d3_fi_inv]]] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_0] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 l':D`; `ring_1 l':D`] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1; RING_MUL_LZERO; RING_1];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_1] THEN
      MAP_EVERY EXISTS_TAC [`ring_1 l':D`; `ring_1 l':D`] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1; RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:D` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r:D` (X_CHOOSE_THEN `s:D` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_NEG] THEN
      MAP_EVERY EXISTS_TAC [`ring_neg l' r:D`; `s:D`] THEN
      ASM_SIMP_TAC[d3_fi_neg];
      ALL_TAC] THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:D`; `y:D`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r1:D` (X_CHOOSE_THEN `s1:D` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `r2:D` (X_CHOOSE_THEN `s2:D` STRIP_ASSUME_TAC)))) THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add l' (ring_mul l' r1 s2) (ring_mul l' r2 s1):D`;
        `ring_mul l' s1 s2:D`] THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; d3_fi_add];
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_mul l' r1 r2:D`; `ring_mul l' s1 s2:D`] THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; d3_fi_mul]]) in
  let d3_frac_tm =
   `!(k':C ring) (l:B ring) (l':D ring) (h':C->D) (j:B->D) (av:C->bool)
     (R:D->bool).
       field k' /\ field l' /\ ring_homomorphism(k',l') h' /\
       ring_homomorphism(l,l') j /\
       (!x. x IN ring_carrier k' /\ ~(x = ring_0 k')
            ==> x IN av \/ ring_inv k' x IN av) /\
       R subring_of l' /\ (!a. a IN av ==> h' a IN R) /\
       (!f. f IN ring_carrier l ==> j f IN R) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
       ==> !y. y IN ring_carrier l'
               ==> ?r s. r IN R /\ s IN R /\ ~(s = ring_0 l') /\
                         y = ring_mul l' r (ring_inv l' s)` in
  let d3_u1 = REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    MP_TAC(ISPECL [`l':D ring`; `R:D->bool`] d3_fracsf) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC
  and d3_u2 = SUBGOAL_THEN
    `ring_carrier(subfield_generated l'
       (IMAGE (h':C->D) (ring_carrier k') UNION IMAGE (j:B->D) (ring_carrier
         l)))
     SUBSET {y | y IN ring_carrier l' /\
                 ?r s. r IN R /\ s IN R /\ ~(s = ring_0 l') /\
                       y = ring_mul l' r (ring_inv l' s)}` MP_TAC
  and d3_u3 = MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]
  and d3_u5 = X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h':C->D) x IN ring_carrier l'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]
  and d3_u7 = MAP_EVERY EXISTS_TAC [`ring_0 l':D`; `ring_1 l':D`] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1; RING_MUL_LZERO; RING_1]
  and d3_u8 = SUBGOAL_THEN `~((h':C->D) x = ring_0 l')` ASSUME_TAC THENL
     [MATCH_MP_TAC d3_hnz THEN EXISTS_TAC `k':C ring` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:C) IN av \/ ring_inv k' x IN av` MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN DISJ_CASES_TAC]
  and d3_u10 = MAP_EVERY EXISTS_TAC [`(h':C->D) x`; `ring_1 l':D`] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1; RING_MUL_RID]
  and d3_u11 =
    MAP_EVERY EXISTS_TAC [`ring_1 l':D`; `(h':C->D)(ring_inv k' x)`] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k' (x:C) IN ring_carrier k' /\
                  ~(ring_inv k' x = ring_0 k')` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC d3_hnz THEN EXISTS_TAC `k':C ring` THEN
      ASM_REWRITE_TAC[]; ALL_TAC]
  and d3_u13 = MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l':D ring`; `(h':C->D) x`] FIELD_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_INV_INV; RING_MUL_LID]
  and d3_u14 = X_GEN_TAC `f:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:B->D) f IN ring_carrier l'` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MAP_EVERY EXISTS_TAC [`(j:B->D) f`; `ring_1 l':D`] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_INV_1; RING_MUL_RID]
  and d3_u15 = ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `y:D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:D`) THEN ASM_REWRITE_TAC[] in
  let d3_frac = prove(d3_frac_tm,
    d3_u1 THEN d3_u2 THENL
     [d3_u3 THEN CONJ_TAC THENL
       [d3_u5 THEN ASM_CASES_TAC `x:C = ring_0 k'` THENL
         [d3_u7; d3_u8 THENL [d3_u10; d3_u11 THEN d3_u13]];
        d3_u14];
      d3_u15]) in
  let d3_inoo = prove
   (`!(l':D ring) (Om:E ring) (oo:D->bool) (g:D->E) (t:D) (y:D) (r1:D)
      (s1:D).
       field l' /\ valuation_subring l' oo /\
       ring_homomorphism(subring_generated l' oo,Om) g /\
       (!x:D. x IN oo
              ==> (g x = ring_0 Om <=>
                   x = ring_0 l' \/ ~(ring_inv l' x IN oo))) /\
       t IN ring_carrier l' /\ ~(t = ring_0 l') /\ y IN oo /\ r1 IN oo /\
       s1 IN oo /\ ~(g r1 = ring_0 Om) /\ ring_mul l' t r1 = ring_mul l' y s1
       ==> t IN oo`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gk")
      STRIP_ASSUME_TAC)))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    SUBGOAL_THEN `!x:D. x IN oo ==> x IN ring_carrier l'` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l' oo) = (oo:D->bool)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(t:D) IN oo` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv l' t:D IN oo` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
      DISCH_THEN(MP_TAC o SPEC `t:D` o last o CONJUNCTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    REMOVE_THEN "gk" (MP_TAC o SPEC `ring_inv l' t:D`) THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(g(r1:D) = ring_0 Om:E)` THEN
    SUBGOAL_THEN `r1:D = ring_mul l' (ring_inv l' t) (ring_mul l' y s1)`
      SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul l' (ring_inv l' t) (ring_mul l' t r1):D` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; FIELD_UNIT;
          RING_MUL_LID];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL]) in
  let d3_fi_tr = prove
   (`!(f:D ring) a b u v.
       field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
       u IN ring_carrier f /\ v IN ring_carrier f /\
       ~(b = ring_0 f) /\ ~(v = ring_0 f)
       ==> ring_mul f (ring_mul f a (ring_inv f b)) (ring_mul f b u) =
           ring_mul f (ring_mul f u (ring_inv f v)) (ring_mul f a v)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let d3_fi_dv = prove
   (`!(f:D ring) a b.
       field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
       ~(b = ring_0 f)
       ==> a = ring_mul f (ring_mul f a b) (ring_inv f b)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let d3_img = prove
   (`!(k':C ring) (l:B ring) (l':D ring) (Om:E ring) (h':C->D) (e:B->E)
     (oo:D->bool) (g:D->E) (av:C->bool) (R:D->bool) (fph:D->B).
       field k' /\ field l /\ field l' /\ field Om /\
       ring_homomorphism(k',l') h' /\ ring_monomorphism(l,Om) e /\
       valuation_subring l' oo /\
       ring_homomorphism(subring_generated l' oo,Om) g /\
       (!x. x IN oo
            ==> (g x = ring_0 Om <=>
                 x = ring_0 l' \/ ~(ring_inv l' x IN oo))) /\
       (!x. x IN ring_carrier k' ==> (h' x IN oo <=> x IN av)) /\
       R SUBSET oo /\
       (!x. x IN R ==> fph x IN ring_carrier l /\ g x = e(fph x)) /\
       (!c. c IN av ==> h' c IN R) /\
       (!y. y IN ring_carrier l'
            ==> ?r s. r IN R /\ s IN R /\ ~(s = ring_0 l') /\
                      y = ring_mul l' r (ring_inv l' s)) /\
       (!r. r IN R /\ ~(r = ring_0 l')
            ==> ?c. c IN ring_carrier k' /\ ~(c = ring_0 k') /\
                    ring_mul l' (h' c) r IN R /\
                    ~(fph(ring_mul l' (h' c) r) = ring_0 l))
       ==> IMAGE g oo SUBSET IMAGE e (ring_carrier l)`,
    (REPEAT GEN_TAC THEN
    INTRO_TAC "kf lf ff omf hh em vs hg gk avin rs rph avr fr pf") THEN
    (REMOVE_THEN "gk" (fun gk -> MP_TAC(ISPECL [`l':D ring`; `Om:E ring`;
      `oo:D->bool`; `g:D->E`] d3_inoo) THEN ASM_REWRITE_TAC[gk]) THEN
    DISCH_THEN(LABEL_TAC "inoo") THEN
    USE_THEN "vs" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    SUBGOAL_THEN `!x:D. x IN oo ==> x IN ring_carrier l'` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l' oo) = (oo:D->bool)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC]) THEN
    (USE_THEN "hg" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    (USE_THEN "em" (MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "he") (LABEL_TAC "einj")) THEN
    USE_THEN "he" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    USE_THEN "hh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] d3_hnz) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "rs" (ASSUME_TAC o REWRITE_RULE[SUBSET])) THEN
    (SUBGOAL_THEN `!z:B. z IN ring_carrier (l:B ring) /\ ~(z = ring_0 l)
                        ==> ~((e:B->E) z = ring_0 (Om:E ring))`
      (LABEL_TAC "enz") THENL
     [X_GEN_TAC `z:B` THEN STRIP_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~(z:B = ring_0 (l:B ring))` THEN REWRITE_TAC[] THEN
      USE_THEN "einj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC]) THEN
    (X_GEN_TAC `y:D` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    USE_THEN "fr" (MP_TAC o SPEC `y:D`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:D` (X_CHOOSE_THEN `s:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
    SUBGOAL_THEN `(r:D) IN (oo:D->bool) /\ (s:D) IN oo` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:D) IN ring_carrier (l':D ring) /\ s IN ring_carrier l'`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (ASM_CASES_TAC `r:D = ring_0 (l':D ring)` THENL
     [EXISTS_TAC `ring_0 (l:B ring)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_0]; ALL_TAC]) THEN
    (USE_THEN "pf" (MP_TAC o SPEC `r:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:C` STRIP_ASSUME_TAC) THEN
    USE_THEN "pf" (MP_TAC o SPEC `s:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_mul (l':D ring) ((h':C->D) c1) r IN (oo:D->bool) /\
                  ring_mul l' (h' c2) s IN oo` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN
     `ring_mul (k':C ring) c2 (ring_inv k' c1) IN ring_carrier k' /\
      ~(ring_mul (k':C ring) c2 (ring_inv k' c1) = ring_0 k')`
      STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `ring_mul (l':D ring) ((h':C->D)(ring_mul (k':C ring) c2 (ring_inv k' c1)))
        (ring_mul l' (h' c1) r) =
      ring_mul l' (ring_mul l' r (ring_inv l' s)) (ring_mul l' (h' c2) s)`
      (LABEL_TAC "sa") THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_INV] THEN MATCH_MP_TAC d3_fi_tr THEN
      ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN
     `(h':C->D)(ring_mul (k':C ring) c2 (ring_inv k' c1)) IN (oo:D->bool)`
      ASSUME_TAC THENL
     [USE_THEN "inoo" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`ring_mul (l':D ring) r (ring_inv l' s)`;
        `ring_mul (l':D ring) ((h':C->D) c1) r`;
        `ring_mul (l':D ring) ((h':C->D) c2) s`] THEN
      ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (REMOVE_THEN "avin"
     (MP_TAC o SPEC `ring_mul (k':C ring) c2 (ring_inv k' c1)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(h':C->D)(ring_mul (k':C ring) c2 (ring_inv k' c1)) IN (R:D->bool)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(fph:D->B)((h':C->D)(ring_mul (k':C ring) c2 (ring_inv k' c1))) IN
        ring_carrier (l:B ring) /\
      fph(ring_mul (l':D ring) (h' c1) r) IN ring_carrier l /\
      fph(ring_mul l' (h' c2) s) IN ring_carrier l` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (EXISTS_TAC `ring_mul (l:B ring) (ring_mul l ((fph:D->B)((h':C->D)
      (ring_mul (k':C ring) c2 (ring_inv k' c1))))
      (fph(ring_mul (l':D ring) (h' c1) r)))
      (ring_inv l (fph(ring_mul l' (h' c2) s)))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL; RING_INV]]) THEN
    (SUBGOAL_THEN `(g:D->E)(ring_mul (l':D ring) r (ring_inv l' s)) =
      ring_mul (Om:E ring)
       (ring_mul Om (g((h':C->D)(ring_mul (k':C ring) c2 (ring_inv k' c1))))
        (g(ring_mul l' (h' c1) r))) (ring_inv Om (g(ring_mul l' (h' c2) s)))`
      SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul (Om:E ring) (ring_mul Om
        ((g:D->E)(ring_mul (l':D ring) r (ring_inv l' s)))
        (g(ring_mul l' ((h':C->D) c2) s)))
        (ring_inv Om (g(ring_mul l' (h' c2) s)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC d3_fi_dv THEN ASM_SIMP_TAC[];
        AP_THM_TAC THEN AP_TERM_TAC THEN
        USE_THEN "hg" (MP_TAC o last o CONJUNCTS o
          GEN_REWRITE_RULE I [ring_homomorphism]) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBRING_GENERATED] THEN
        DISCH_TAC THEN
        REMOVE_THEN "sa" (MP_TAC o AP_TERM `g:D->E`) THEN ASM_SIMP_TAC[] THEN
        DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC]) THEN
    (MP_TAC(ISPECL [`l:B ring`; `Om:E ring`; `e:B->E`] RING_HOMOMORPHISM_MUL)
      THEN
    MP_TAC(ISPECL [`l:B ring`; `Om:E ring`; `e:B->E`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV])) in
  let d3_fi_mi = prove
   (`!(f:D ring) a b u v.
       field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
       u IN ring_carrier f /\ v IN ring_carrier f /\
       ~(b = ring_0 f) /\ ~(v = ring_0 f) /\ ~(ring_mul f b v = ring_0 f)
       ==> ring_mul f (ring_mul f a (ring_inv f b))
                      (ring_mul f u (ring_inv f v)) =
           ring_mul f (ring_mul f a u) (ring_inv f (ring_mul f b v))`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let d3_reg = prove
   (`!(k':C ring) (l:B ring) (l':D ring) (Om:E ring) (h':C->D) (e:B->E)
     (oo:D->bool) (g:D->E) (R:D->bool) (fph:D->B).
       field k' /\ field l /\ field l' /\ field Om /\
       ring_homomorphism(k',l') h' /\ ring_monomorphism(l,Om) e /\
       valuation_subring l' oo /\
       ring_homomorphism(subring_generated l' oo,Om) g /\
       (!x. x IN oo
            ==> (g x = ring_0 Om <=>
                 x = ring_0 l' \/ ~(ring_inv l' x IN oo))) /\
       R SUBSET oo /\
       (!x. x IN R ==> fph x IN ring_carrier l /\ g x = e(fph x)) /\
       (!y. y IN ring_carrier l'
            ==> ?r s. r IN R /\ s IN R /\ ~(s = ring_0 l') /\
                      y = ring_mul l' r (ring_inv l' s)) /\
       (!r. r IN R /\ ~(r = ring_0 l')
            ==> ?c. c IN ring_carrier k' /\ ~(c = ring_0 k') /\
                    ring_mul l' (h' c) r IN R /\
                    ~(fph(ring_mul l' (h' c) r) = ring_0 l))
       ==> !f. f IN ring_carrier l' /\ ~(f = ring_0 l')
               ==> ?c. c IN ring_carrier k' /\
                       ring_mul l' (h' c) f IN oo /\
                       ~(g(ring_mul l' (h' c) f) = ring_0 Om)`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "kf lf ff omf hh em vs hg gk rs rph fr pf" THEN
    USE_THEN "vs" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    SUBGOAL_THEN `!x:D. x IN oo ==> x IN ring_carrier l'` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l' oo) = (oo:D->bool)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    USE_THEN "hg" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    USE_THEN "em" (MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "he") (LABEL_TAC "einj")) THEN
    USE_THEN "he" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    USE_THEN "hh" (MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] d3_hnz) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "rs" (ASSUME_TAC o REWRITE_RULE[SUBSET]) THEN
    SUBGOAL_THEN `!z:B. z IN ring_carrier (l:B ring) /\ ~(z = ring_0 l)
                        ==> ~((e:B->E) z = ring_0 (Om:E ring))`
      (LABEL_TAC "enz") THENL
     [X_GEN_TAC `z:B` THEN STRIP_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~(z:B = ring_0 (l:B ring))` THEN REWRITE_TAC[] THEN
      USE_THEN "einj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    X_GEN_TAC `f:D` THEN STRIP_TAC THEN
    USE_THEN "fr" (MP_TAC o SPEC `f:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:D` (X_CHOOSE_THEN `s:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
    SUBGOAL_THEN `(r:D) IN (oo:D->bool) /\ (s:D) IN oo` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:D) IN ring_carrier (l':D ring) /\ s IN ring_carrier l'`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(r:D = ring_0 (l':D ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_mul (l':D ring) r (ring_inv l' s) = ring_0 l')` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV]; ALL_TAC] THEN
    USE_THEN "pf" (MP_TAC o SPEC `r:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:C` STRIP_ASSUME_TAC) THEN
    USE_THEN "pf" (MP_TAC o SPEC `s:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_mul (l':D ring) ((h':C->D) c1) r IN (oo:D->bool) /\
                  ring_mul l' (h' c2) s IN oo` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (l':D ring) ((h':C->D) c1) r IN ring_carrier l' /\
                  ring_mul l' (h' c2) s IN ring_carrier l'`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(fph:D->B)(ring_mul (l':D ring) ((h':C->D) c1) r) IN
        ring_carrier (l:B ring) /\
      fph(ring_mul l' (h' c2) s) IN ring_carrier l` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((g:D->E)(ring_mul (l':D ring) ((h':C->D) c1) r) = ring_0 (Om:E ring)) /\
      ~(g(ring_mul l' (h' c2) s) = ring_0 Om)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(g:D->E)(ring_mul (l':D ring) ((h':C->D) c1) r) =
          (e:B->E)((fph:D->B)(ring_mul l' (h' c1) r)) /\
        g(ring_mul l' (h' c2) s) = e(fph(ring_mul l' (h' c2) s))`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THEN USE_THEN "enz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_mul (l':D ring) ((h':C->D) c2) s = ring_0 l') /\
      ring_inv l' (ring_mul l' (h' c2) s) IN (oo:D->bool)`
      STRIP_ASSUME_TAC THENL
     [USE_THEN "gk" (MP_TAC o SPEC `ring_mul (l':D ring) ((h':C->D) c2) s`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[DE_MORGAN_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_inv (l':D ring) (ring_mul l' ((h':C->D) c2) s) = ring_0 l') /\
      ring_inv l' (ring_inv l' (ring_mul l' (h' c2) s)) =
        ring_mul l' (h' c2) s` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[FIELD_INV_EQ_0];
        MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((g:D->E)(ring_inv (l':D ring) (ring_mul l' ((h':C->D) c2) s)) =
        ring_0 (Om:E ring))` ASSUME_TAC THENL
     [REMOVE_THEN "gk" (MP_TAC o
        SPEC `ring_inv (l':D ring) (ring_mul l' ((h':C->D) c2) s)`) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "gk" (K ALL_TAC) THEN REMOVE_THEN "rph" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_mul (l':D ring) (ring_mul l' ((h':C->D) c1) r)
        (ring_inv l' (ring_mul l' (h' c2) s)) IN (oo:D->bool)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (l':D ring) ((h':C->D)(ring_mul (k':C ring) c1 (ring_inv k' c2)))
        (ring_mul l' r (ring_inv l' s)) =
      ring_mul l' (ring_mul l' (h' c1) r) (ring_inv l' (ring_mul l' (h' c2) s))`
      (LABEL_TAC "sa") THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_INV] THEN MATCH_MP_TAC d3_fi_mi THEN
      ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul (k':C ring) c1 (ring_inv k' c2)` THEN
    USE_THEN "sa" SUBST1_TAC THEN
    USE_THEN "hg" (MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBRING_GENERATED] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:D->E)(ring_mul (l':D ring) ((h':C->D) c1) r) IN
        ring_carrier (Om:E ring) /\
      g(ring_inv l' (ring_mul l' (h' c2) s)) IN ring_carrier Om`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0]) in
  let d3_setup = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (av:C->bool) (sg:C->A).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\
          (?x. transcendental_over (k,l) h x /\
               finite_extension
                (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                    I) /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
                I) /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          valuation_subring k' av /\
          (!c. c IN ring_carrier k ==> i c IN av) /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!y. y IN av
               ==> (sg y = ring_0 k <=>
                    y = ring_0 k' \/ ~(ring_inv k' y IN av))) /\
          (!c. c IN ring_carrier k ==> sg(i c) = c)
          ==> ?(fph:D->B) (R:D->bool).
                R subring_of l' /\
                ring_homomorphism(subring_generated l' R,l) fph /\
                (!f. f IN ring_carrier l ==> j f IN R /\ fph(j f) = f) /\
                (!c. c IN av ==> h' c IN R /\ fph(h' c) = h(sg c)) /\
                (!y. y IN ring_carrier l'
                     ==> ?r s. r IN R /\ s IN R /\ ~(s = ring_0 l') /\
                               y = ring_mul l' r (ring_inv l' s)) /\
                (!r. r IN R /\ ~(r = ring_0 l')
                     ==> ?c. c IN ring_carrier k' /\ ~(c = ring_0 k') /\
                             ring_mul l' (h' c) r IN R /\
                             ~(fph(ring_mul l' (h' c) r) = ring_0 l))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe1 fe2 fe3 fe4 hc ac tr1 tr2 gen vs ia sgh sgk sgi" THEN
    MAP_EVERY (fun s ->
      USE_THEN s (STRIP_ASSUME_TAC o REWRITE_RULE[field_extension]) THEN
      USE_THEN s (ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM))
     ["fe1"; "fe2"; "fe3"; "fe4"] THEN
    USE_THEN "vs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring])
      THEN
    SUBGOAL_THEN
     `!s (ff:num#bool->B) (a:num#bool->C).
        FINITE s /\
        (!t. t IN s ==> ff t IN ring_carrier (l:B ring) /\ a t IN (av:C->bool))
          /\
        ring_sum (l':D ring) s (\t. ring_mul l' ((j:B->D)(ff t)) ((h':C->D)(a
          t)))
          = ring_0 l'
        ==> ring_sum l s (\t. ring_mul l (ff t) ((h:A->B)((sg:C->A)(a t)))) =
            ring_0 l` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
        `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `av:C->bool`; `sg:C->A`]
        (INST_TYPE [`:num#bool`,`:X`] d3_wd)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN
        MATCH_MP_TAC(SPEC `CARD(s:num#bool->bool)` th) THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `j:B->D`; `av:C->bool`; `sg:C->A`] d3_phiex) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `fph:D->B` ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?R:D->bool. !y. y IN R <=>
        ?(s:num->bool) (ff:num->B) (a:num->C).
          FINITE s /\
          (!t. t IN s
               ==> ff t IN ring_carrier (l:B ring) /\ a t IN (av:C->bool)) /\
          y = ring_sum (l':D ring) s
               (\t. ring_mul l' ((j:B->D)(ff t)) ((h':C->D)(a t)))`
      (X_CHOOSE_THEN `R:D->bool` (LABEL_TAC "rdef")) THENL
     [EXISTS_TAC `{y:D | ?(s:num->bool) (ff:num->B) (a:num->C).
          FINITE s /\
          (!t. t IN s
               ==> ff t IN ring_carrier (l:B ring) /\ a t IN (av:C->bool)) /\
          y = ring_sum (l':D ring) s
               (\t. ring_mul l' ((j:B->D)(ff t)) ((h':C->D)(a t)))}` THEN
      REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `j:B->D`; `av:C->bool`; `sg:C->A`; `fph:D->B`; `R:D->bool`]
      d3_phiring) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!r. r IN (R:D->bool) /\ ~(r = ring_0 (l':D ring))
          ==> ?c. c IN ring_carrier (k':C ring) /\ ~(c = ring_0 k') /\
                  ring_mul l' ((h':C->D) c) r IN R /\
                  ~((fph:D->B)(ring_mul l' (h' c) r) = ring_0 (l:B ring))`
      ASSUME_TAC THENL
     [X_GEN_TAC `r:D` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
        `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `av:C->bool`; `sg:C->A`;
        `fph:D->B`; `R:D->bool`; `r:D`] d3_pf) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "rdef" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier (l':D ring)
          ==> ?r s. r IN (R:D->bool) /\ s IN R /\ ~(s = ring_0 l') /\
                    y = ring_mul l' r (ring_inv l' s)` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k':C ring`; `l:B ring`; `l':D ring`; `h':C->D`;
        `j:B->D`; `av:C->bool`; `R:D->bool`] d3_frac) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `fph:D->B` THEN EXISTS_TAC `R:D->bool` THEN ASM_REWRITE_TAC[]) in
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe1 fe2 fe3 fe4 hc ac tr1 tr2 gen vs ia sgh sgk sgi" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `av:C->bool`; `sg:C->A`]
      d3_setup) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `fph:D->B` (X_CHOOSE_THEN `R:D->bool`
      (fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
         (zip ["rsub"; "rhom"; "rj"; "rh"; "fr"; "pf"] (CONJUNCTS th))))) THEN
    MAP_EVERY (fun s ->
      USE_THEN s (STRIP_ASSUME_TAC o REWRITE_RULE[field_extension]) THEN
      USE_THEN s (ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM))
     ["fe1"; "fe2"; "fe3"; "fe4"] THEN
    MP_TAC(ISPEC `l:B ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Om:(B#num)ring` (X_CHOOSE_THEN `e:B->B#num`
      (CONJUNCTS_THEN2 (LABEL_TAC "ae") (LABEL_TAC "acl")))) THEN
    USE_THEN "ae" (ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [algebraic_extension]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`l':D ring`; `Om:(B#num)ring`; `R:D->bool`;
      `(e:B->B#num) o (fph:D->B)`] VALUATION_SUBRING_EXTEND_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `oo:D->bool` (X_CHOOSE_THEN `m:D->bool`
      (X_CHOOSE_THEN `g:D->B#num` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `!x:D. x IN R ==> x IN oo` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:D. x IN R ==> (fph:D->B) x IN ring_carrier (l:B ring) /\
                       (g:D->B#num) x = (e:B->B#num)(fph x)` (LABEL_TAC "rph")
    THENL
     [USE_THEN "rhom" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      USE_THEN "rsub" (fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      X_GEN_TAC `x:D` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!c. c IN av ==> (h':C->D) c IN (oo:D->bool) /\
          (h:A->B)((sg:C->A) c) IN ring_carrier (l:B ring) /\
          (g:D->B#num)(h' c) = (e:B->B#num)(h(sg c))` ASSUME_TAC THENL
     [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
      REMOVE_THEN "rh" (MP_TAC o SPEC `c:C`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. f IN ring_carrier (l:B ring) ==> (j:B->D) f IN (oo:D->bool) /\
          (g:D->B#num)(j f) = (e:B->B#num) f` ASSUME_TAC THENL
     [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
      REMOVE_THEN "rj" (MP_TAC o SPEC `f:B`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:D. x IN oo ==> ((g:D->B#num) x = ring_0 (Om:(B#num)ring) <=>
                         x = ring_0 (l':D ring) \/ ~(ring_inv l' x IN oo))`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l':D ring`; `oo:D->bool`; `m:D->bool`]
        VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `av:C->bool`; `sg:C->A`; `fph:D->B`; `R:D->bool`;
      `Om:(B#num)ring`; `e:B->B#num`; `oo:D->bool`; `g:D->B#num`]
      d3_avin) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l:B ring`; `l':D ring`; `Om:(B#num)ring`;
      `h':C->D`; `e:B->B#num`; `oo:D->bool`; `g:D->B#num`; `av:C->bool`;
      `R:D->bool`; `fph:D->B`] d3_img) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l:B ring`; `l':D ring`; `Om:(B#num)ring`;
      `h':C->D`; `e:B->B#num`; `oo:D->bool`; `g:D->B#num`; `R:D->bool`;
      `fph:D->B`] d3_reg) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    EXISTS_TAC `oo:D->bool` THEN
    MATCH_MP_TAC(ISPECL [`l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `j:B->D`; `av:C->bool`; `sg:C->A`;
      `Om:(B#num)ring`; `e:B->B#num`; `oo:D->bool`; `g:D->B#num`]
      d3_rho) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
);;

let CURVE_BASE_CHANGE_CONSTANT_REDUCTION_EXISTS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
        ==> ?(oo:D->bool) (rho:D->B).
              valuation_subring l' oo /\
              ring_homomorphism(subring_generated l' oo,l) rho /\
              (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f) /\
              (!y. y IN oo
                   ==> (rho y = ring_0 l <=>
                        y = ring_0 l' \/ ~(ring_inv l' y IN oo))) /\
              (!u. u IN ring_carrier l' /\ ~(u = ring_0 l')
                   ==> ?c. c IN ring_carrier k' /\
                           ring_mul l' (h' c) u IN oo /\
                           ~(rho(ring_mul l' (h' c) u) = ring_0 l)) /\
              (!c. c IN ring_carrier k' /\ h' c IN oo
                   ==> ?b. b IN ring_carrier k /\ rho(h' c) = h b)`,
  let q4_sec = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (av:C->bool) (sg:C->A).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\
          (?x. transcendental_over (k,l) h x /\
               finite_extension
                (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                    I) /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
                I) /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          valuation_subring k' av /\
          (!c. c IN ring_carrier k ==> i c IN av) /\
          ring_homomorphism(subring_generated k' av,k) sg /\
          (!y. y IN av
               ==> (sg y = ring_0 k <=>
                    y = ring_0 k' \/ ~(ring_inv k' y IN av))) /\
          (!c. c IN ring_carrier k ==> sg(i c) = c)
          ==> ?(oo:D->bool) (rho:D->B).
                valuation_subring l' oo /\
                ring_homomorphism(subring_generated l' oo,l) rho /\
                (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f) /\
                (!y. y IN oo
                     ==> (rho y = ring_0 l <=>
                          y = ring_0 l' \/ ~(ring_inv l' y IN oo))) /\
                (!u. u IN ring_carrier l' /\ ~(u = ring_0 l')
                     ==> ?c. c IN ring_carrier k' /\
                             ring_mul l' (h' c) u IN oo /\
                             ~(rho(ring_mul l' (h' c) u) = ring_0 l)) /\
                (!c. c IN ring_carrier k' /\ h' c IN oo
                     ==> ?b. b IN ring_carrier k /\ rho(h' c) = h b)`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(fun th -> MP_TAC(MATCH_MP
        CURVE_BASE_CHANGE_REGULAR_PROLONGATION_RETRACTION th) THEN
                           STRIP_ASSUME_TAC th) THEN
      REWRITE_TAC[regular_prolongation; o_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `oo:D->bool` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rho:D->B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "sec")) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vs") MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hin") MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rh") MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im") MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "comm") (LABEL_TAC "reg")) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `c:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(c:C) IN av` ASSUME_TAC THENL
       [REMOVE_THEN "hin" (MP_TAC o SPEC `c:C`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `(sg:C->A) c` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `(av:C->bool) subring_of k'` ASSUME_TAC THENL
         [UNDISCH_TAC `valuation_subring k' (av:C->bool)` THEN
          SIMP_TAC[valuation_subring];
          ALL_TAC] THEN
        UNDISCH_TAC `ring_homomorphism(subring_generated k' av,k) (sg:C->A)`
          THEN
        ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `c:C` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        REMOVE_THEN "comm" (MP_TAC o SPEC `c:C`) THEN ASM_REWRITE_TAC[]]) in
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`]
      ALGEBRAICALLY_CLOSED_VALUATION_SUBRING_RETRACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `av:C->bool` (X_CHOOSE_TAC `sg:C->A`)) THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                         `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                         `av:C->bool`; `sg:C->A`] q4_sec) THEN
    ASM_REWRITE_TAC[]
);;

let CURVE_SPECIALITY_INDEX_BASE_TRANSPORT = prove
 (`!(k:A ring) (k':C ring) (l:B ring) (h:A->B) (h':C->B) (e:A->C)
   (d:(B->bool)frag).
     field_extension (k,l) h /\ field_extension (k',l) h' /\
     ring_isomorphism (k,k') e /\
     (!c. c IN ring_carrier k ==> h'(e c) = h c) /\
     d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
     ==> curve_speciality_index (k',l) h' d = curve_speciality_index (k,l) h d`,
  let bt_cs = prove
   (`!(k:A ring) (k':C ring) (f:A->C) (G:B group) (s:A->B->B) (s':C->B->B).
       ring_isomorphism (k,k') f /\
       (!a. a IN ring_carrier k ==> s' (f a) = s a)
       ==> (!t. module_span k' (G,s') t = module_span k (G,s) t) /\
           (finitely_generated_module k' (G,s') <=>
            finitely_generated_module k (G,s)) /\
           module_dimension k' (G,s') = module_dimension k (G,s)`,
    let lemma = prove
     (`!(k:A ring) (k':C ring) (f:A->C) (g:C->A) (G:B group) (s:A->B->B)
        (s':C->B->B).
         ring_isomorphisms (k,k') (f,g) /\
         (!a. a IN ring_carrier k ==> s' (f a) = s a)
         ==> (!t. submodule k' (G,s') t ==> submodule k (G,s) t) /\
             (!b. module_independent k' (G,s') b
                  ==> module_independent k (G,s) b)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphisms; GSYM CONJ_ASSOC] THEN
      INTRO_TAC "hf hg gf fg sf" THEN
      SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (f:A->C) a IN ring_carrier k'`
      (LABEL_TAC "fc") THENL
       [USE_THEN "hf" (MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism])
         THEN
        SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `t:B->bool` THEN REWRITE_TAC[submodule] THEN
        INTRO_TAC "sg sm" THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN INTRO_TAC "ak xt" THEN
        USE_THEN "ak" (fun th -> USE_THEN "sf"
          (SUBST1_TAC o SYM o C MATCH_MP th)) THEN
        USE_THEN "sm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `b:B->bool` THEN REWRITE_TAC[module_independent] THEN
      INTRO_TAC "bs ind" THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN
      INTRO_TAC "ft tb ck sum" THEN
      USE_THEN "ind" (MP_TAC o SPECL [`t:B->bool`; `(f:A->C) o (c:B->A)`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
         [X_GEN_TAC `y:B` THEN DISCH_TAC THEN USE_THEN "fc" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[];
          REMOVE_THEN "sum" (SUBST1_TAC o SYM) THEN
          MATCH_MP_TAC GROUP_SUM_EQ THEN
          X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
          AP_THM_TAC THEN USE_THEN "sf" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "z") THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(g:C->A) ((f:A->C) ((c:B->A) y))` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "gf" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        USE_THEN "z" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `(y:B) IN (t:B->bool)`)]) THEN
        USE_THEN "hg" (MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0)]) in
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_isomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:C->A` (LABEL_TAC "iso"))
      (LABEL_TAC "sf")) THEN
    SUBGOAL_THEN
     `!b:C. b IN ring_carrier k' ==> (s:A->B->B) ((g:C->A) b) = (s':C->B->B) b`
    (LABEL_TAC "sg") THENL
     [USE_THEN "iso" (MP_TAC o REWRITE_RULE[ring_isomorphisms;
       ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
      X_GEN_TAC `b:C` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(s':C->B->B) ((f:A->C) ((g:C->A) b))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "sf" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        AP_TERM_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!t. submodule k' (G,s':C->B->B) t <=> submodule (k:A ring) (G:B group,s)
       t) /\
      (!b. module_independent k' (G,s':C->B->B) b <=>
           module_independent (k:A ring) (G:B group,s) b)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `f:A->C`; `g:C->A`; `G:B group`;
                     `s:A->B->B`; `s':C->B->B`] lemma) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`; `k:A ring`; `g:C->A`; `f:A->C`; `G:B group`;
                     `s':C->B->B`; `s:A->B->B`] lemma) THEN
      ANTS_TAC THENL
       [ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
      REPEAT STRIP_TAC THEN EQ_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. module_span k' (G,s':C->B->B) t = module_span (k:A ring) (G:B group,s)
       t`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[module_span]; ALL_TAC] THEN
    ASM_REWRITE_TAC[finitely_generated_module; module_dimension; module_basis])
      in
  let bt_q = prove
   (`!(k:A ring) (k':C ring) (f:A->C) (G:B group) (s:A->B->B) (s':C->B->B)
      (X:B->bool).
       ring_isomorphism (k,k') f /\
       (!a. a IN ring_carrier k ==> s' (f a) = s a)
       ==> (if finitely_generated_module k'
                 (quotient_module (G,s') (module_span k' (G,s') X))
            then module_dimension k'
                 (quotient_module (G,s') (module_span k' (G,s') X))
            else 0) =
           (if finitely_generated_module k
                 (quotient_module (G,s) (module_span k (G,s) X))
            then module_dimension k
                 (quotient_module (G,s) (module_span k (G,s) X))
            else 0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP bt_cs th]) THEN
    ABBREV_TAC `n = module_span (k:A ring) (G:B group,(s:A->B->B)) X` THEN
    REWRITE_TAC[quotient_module] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `f:A->C`;
      `quotient_group (G:B group) (n:B->bool)`;
      `\(a:A) (c:B->bool). group_setmul (G:B group) n (IMAGE ((s:A->B->B) a)
        c)`;
      `\(b:C) (c:B->bool).
         group_setmul (G:B group) n (IMAGE ((s':C->B->B) b) c)`] bt_cs) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
    INTRO_TAC "!k k' l h h' e d; fe fe2 iso he dc" THEN
    SUBGOAL_THEN
     `!w:B->bool. curve_place (k',l) (h':C->B) w <=>
                  curve_place (k:A ring,l:B ring) (h:A->B) w`
    (LABEL_TAC "pl") THENL
     [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:B ring`; `l:B ring`; `h:A->B`;
                     `h':C->B`; `e:A->C`; `I:B->B`] CURVE_PLACE_TRANSPORT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_ISOMORPHISM_I; I_THM]; ALL_TAC] THEN
      REWRITE_TAC[I_THM; IMAGE_I] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1")
        (CONJUNCTS_THEN2 (LABEL_TAC "p2") (K ALL_TAC))) THEN
      X_GEN_TAC `w:B->bool` THEN EQ_TAC THENL
       [DISCH_TAC THEN REMOVE_THEN "p2" (MP_TAC o SPEC `w:B->bool`) THEN
        ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
        REWRITE_TAC[UNWIND_THM2];
        USE_THEN "p1" MATCH_ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[curve_speciality_index] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF; algebra_module] THEN
    MATCH_MP_TAC bt_q THEN EXISTS_TAC `e:A->C` THEN ASM_SIMP_TAC[]
);;

let CURVE_GENUS_PIC0_CONSTANT_FIELD_TRANSPORT = prove
 (`!(k:A ring) (k':C ring) (l:B ring) (h:A->B) (h':C->B) (i:A->C).
     field_extension (k,l) h /\ field_extension (k',l) h' /\
     ring_isomorphism (k,k') i /\
     (!c. c IN ring_carrier k ==> h c = h'(i c))
     ==> curve_genus (k,l) h = curve_genus (k',l) h' /\
         ?f. group_isomorphism (curve_pic0 (k,l) h,curve_pic0 (k',l) h') f`,
  let bc_places = prove
   (`!(k:A ring) (k':C ring) (l:B ring) (h:A->B) (h':C->B) (i:A->C).
       field_extension (k,l) h /\ field_extension (k',l) h' /\
       ring_isomorphism (k,k') i /\
       (!c. c IN ring_carrier k ==> h c = h'(i c))
       ==> (!w. curve_place (k',l) h' w <=> curve_place (k,l) h w) /\
           (!w. curve_place (k,l) h w
                ==> curve_place_degree (k',l) h' w = curve_place_degree (k,l) h
                  w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:B ring`; `l:B ring`; `h:A->B`;
                   `h':C->B`; `i:A->C`; `I:B->B`] CURVE_PLACE_TRANSPORT) THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I; IMAGE_I; I_THM] THEN
    MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:B ring`; `h:A->B`; `h':C->B`;
                 `i:A->C`] bc_places) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l:B ring`; `h:A->B`; `h':C->B`;
                   `i:A->C`; `frag_0:(B->bool)frag`]
                  CURVE_SPECIALITY_INDEX_BASE_TRANSPORT) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                 EMPTY_SUBSET] THEN
    REWRITE_TAC[curve_genus] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. frag_support d SUBSET {w | curve_place (k,l) (h:A->B) w}
        ==> curve_divisor_degree (k',l) (h':C->B) d =
            curve_divisor_degree (k,l) h d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[curve_divisor_degree] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) w` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_pic0 (k',l) (h':C->B) = curve_pic0 (k,l) (h:A->B)`
  SUBST1_TAC THENL
   [REWRITE_TAC[curve_pic0; curve_principal_divisors] THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
    BINOP_TAC THENL [AP_TERM_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; FREE_ABELIAN_GROUP] THEN
    ASM_SMT_TAC[];
    EXISTS_TAC `\x:(B->bool)frag->bool. x` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM_ID]]);;

let CURVE_PLACE_INTEGRAL_CENTRE_EQ =
  (* CICE b1 (neutral local): a residue constant a of x at v.                *)
  let cice_b1 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (v:B->bool).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_place (k,l) h v /\
          transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          x IN v
          ==> ?a. a IN ring_carrier k /\
                  ring_sub l x (h a) IN
                  {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`]
      CURVE_PLACE_RESIDUE_CONSTANT_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
    SIMP_TAC[transcendental_over]) in
  (* CICE b2 (neutral local): w INTER K0 = v INTER K0, a place of (k,K0). *)
  let cice_b2 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (a:A) (v:B->bool) (w:B->bool).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          transcendental_over (k,l) h x /\
          finite_extension (subfield_generated l (x INSERT IMAGE h (ring_carrier
            k)),l) I /\
          a IN ring_carrier k /\
          curve_place (k,l) h v /\ curve_place (k,l) h w /\
          ring_sub l x (h a) IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z
            IN v))} /\
          ring_sub l x (h a) IN {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z
            IN w))}
          ==> {y | y IN ring_carrier (subfield_generated l (x INSERT IMAGE h
            (ring_carrier k))) /\ I y IN w} = {y | y IN ring_carrier
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k))) /\ I y
                IN v} /\
              curve_place (k,subfield_generated l (x INSERT IMAGE h
                (ring_carrier k))) h {y | y IN ring_carrier (subfield_generated
                  l (x INSERT IMAGE h (ring_carrier k))) /\ I y IN v}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (h:A->B) a IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
        FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check
         (fun th -> is_binary "SUBSET" (concl th))) THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l x ((h:A->B) a) IN ring_carrier l /\
                  ~(ring_sub l x ((h:A->B) a) = ring_0 l)` STRIP_ASSUME_TAC
                    THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
        TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN SIMP_TAC[EQ_SYM_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:B->bool. curve_place (k,l) h u /\ ring_sub l x (h a) IN {z | z IN u /\
       (z = ring_0 l \/ ~(ring_inv l z IN u))}
                  ==> &0:int < curve_ord l u (ring_sub l x ((h:A->B) a))`
     ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ring_sub l x ((h:A->B) a)`] CURVE_ORD_SIGN_SETS) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `u:B->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`; `w:B->bool`]
      CURVE_SUBFIELD_ZERO_PLACE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`; `v:B->bool`]
      CURVE_SUBFIELD_ZERO_PLACE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`;
                   `{y:B | y IN ring_carrier (subfield_generated (l:B ring)
                     ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))) /\
                     I y IN (v:B->bool)}`;
                   `{y:B | y IN ring_carrier (subfield_generated (l:B ring)
                     ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))) /\
                     I y IN (w:B->bool)}`] CURVE_SUBFIELD_ZERO_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN ASM_REWRITE_TAC[]) in
  (* CICE b3 (neutral local): CURVE_PLACE_CENTRE at (k,K0,l,h,I,v0,w). *)
  let cice_b3 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (a:A) (v:B->bool) (w:B->bool).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          a IN ring_carrier k /\
          curve_place (k,l) h v /\ curve_place (k,l) h w /\
          ring_sub l x (h a) IN
           {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))} /\
          ring_sub l x (h a) IN
           {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
          ==> {z | integral_element
                    (subring_generated
                      (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
                      {y | y IN ring_carrier
                            (subfield_generated l
                              (x INSERT IMAGE h (ring_carrier k))) /\
                           I y IN v},l) I z} SUBSET w /\
              maximal_ideal
               (subring_generated l
                 {z | integral_element
                    (subring_generated
                      (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
                      {y | y IN ring_carrier
                            (subfield_generated l
                              (x INSERT IMAGE h (ring_carrier k))) /\
                           I y IN v},l) I z})
               ({z | integral_element
                    (subring_generated
                      (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
                      {y | y IN ring_carrier
                            (subfield_generated l
                              (x INSERT IMAGE h (ring_carrier k))) /\
                           I y IN v},l) I z} INTER
                {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`;
                   `v:B->bool`; `w:B->bool`] cice_b2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `subfield_generated (l:B ring)
        ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))`;
      `l:B ring`; `h:A->B`; `I:B->B`;
      `{y:B | y IN ring_carrier (subfield_generated (l:B ring)
               ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))) /\
              I y IN (v:B->bool)}`;
      `w:B->bool`] CURVE_PLACE_CENTRE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[I_O_ID] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[SUBSET; IN_INSERT] THEN SIMP_TAC[];
      REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      SIMP_TAC[];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o GEN_REWRITE_RULE I [EXTENSION] o
        check (is_eq o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; I_THM]]) in
  let cice_b4a_sp = map (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`])
    [CURVE_ORD_MUL; CURVE_ORD_POW] in
  let CICE_B4A_TAC =
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN
     `!z:B. z IN ring_carrier l /\ ~(z = ring_0 l)
            ==> ((z IN w <=> ~(curve_ord l w z < &0:int)) /\
                 (~(ring_inv l z IN w) <=> &0:int < curve_ord l w z))`
     ASSUME_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `z:B`]
        CURVE_ORD_SIGN_SETS) THEN
      ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN(MP_TAC o SPEC `w:B->bool`)) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th]));
      ALL_TAC] THEN
    SUBGOAL_THEN `&0:int < curve_ord l w (g:B)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g:B`) THEN
      REWRITE_TAC[ASSUME `g:B IN ring_carrier l`;
                  ASSUME `~(g:B = ring_0 l)`;
                  ASSUME `~(ring_inv l (g:B) IN w)`] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      ALL_TAC] THEN
    EXISTS_TAC `num_of_int(abs(curve_ord l w (y:B)))` THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l g (num_of_int(abs(curve_ord l w (y:B))))) y
      IN ring_carrier l /\
      ~(ring_mul l (ring_pow l g (num_of_int(abs(curve_ord l w (y:B))))) y =
        ring_0 l)`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ring_pow l g (num_of_int(abs(curve_ord l w (y:B))))`;
                   `y:B`] (el 0 cice_b4a_sp)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`g:B`; `num_of_int(abs(curve_ord l w (y:B)))`]
      (el 1 cice_b4a_sp)) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `abs(curve_ord l w (y:B))` INT_OF_NUM_OF_INT) THEN
    REWRITE_TAC[INT_ABS_POS] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `&0:int <= abs(curve_ord l w (y:B)) * (curve_ord l w (g:B) - &1)`
     MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_ABS_POS] THEN
      UNDISCH_TAC `&0:int < curve_ord l w (g:B)` THEN
      INT_ARITH_TAC (* int: &0 < og ==> &0 <= og - &1 *);
      INT_ARITH_TAC (* int: &0 <= |oy|*(og-1) ==> ~(|oy|*og + oy < &0) *)] in
  (* CICE b4a (neutral local): g^N y IN w for g IN m_w nonzero.            *)
  let cice_b4a = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (w:B->bool) (g:B) (y:B).
          field_extension (k,l) h /\ curve_place (k,l) h w /\
          g IN ring_carrier l /\ ~(g = ring_0 l) /\ ~(ring_inv l g IN w) /\
          y IN ring_carrier l /\ ~(y = ring_0 l)
          ==> ?N. ring_mul l (ring_pow l g N) y IN w`,
    CICE_B4A_TAC) in
  (* CICE b4u (neutral local): x - h b is a unit at w if x - h a IN m_w, a != b.
    *)
  let cice_b4u = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (a:A) (b:A) (w:B->bool).
          field_extension (k,l) h /\ transcendental_over (k,l) h x /\
          curve_place (k,l) h w /\
          a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b) /\
          ring_sub l x (h a) IN
           {z | z IN w /\ (z = ring_0 l \/ ~(ring_inv l z IN w))}
          ==> ring_sub l x (h b) IN ring_carrier l /\
              ~(ring_sub l x (h b) = ring_0 l) /\
              ring_sub l x (h b) IN w /\ ring_inv l (ring_sub l x (h b)) IN w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `!z:B. z IN w ==> z IN ring_carrier l` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (h:A->B) a IN ring_carrier l /\
                  (h:A->B) b IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_add l (ring_sub l ((h:A->B) a) (h b))
                   (ring_sub l (x:B) (h a)) = ring_sub l x (h b)`
    ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!c:A. c IN ring_carrier k
                  ==> ~(ring_sub l (x:B) ((h:A->B) c) = ring_0 l)`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `c:A`]
          TRANSCENDENTAL_OVER_SUB_IMAGE_NONZERO) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN REWRITE_TAC[EQ_SYM_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) (ring_sub k a b) = ring_0 l)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_sub k (a:A) b`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord l w (ring_sub l (x:B) ((h:A->B) a))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_sub l (x:B) ((h:A->B) a)`]
        CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l ((h:A->B) (ring_sub k a b)) IN w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `ring_sub k (a:A) b`] CURVE_PLACE_CONST_IN_MAXIMAL_IDEAL)
                       THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l w ((h:A->B) (ring_sub k a b)) = &0`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `(h:A->B) (ring_sub k a b)`] CURVE_PLACE_UNIT_ORD) THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l w (ring_sub l (x:B) ((h:A->B) b)) = &0`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `ring_sub l (x:B) ((h:A->B) b)`)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                     `(h:A->B) (ring_sub k a b)`;
                     `ring_sub l (x:B) ((h:A->B) a)`] CURVE_ORD_ADD_STRICT) THEN
      ASM_SIMP_TAC[RING_SUB];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l (x:B) ((h:A->B) b)`] CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[RING_SUB]) in
  (* CICE b4s v2, with g nonzero (neutral local): the step of b4b at one pole p
    of y with x IN p. *)
  let cice_b4s = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (a:A) (v:B->bool) (q:B->bool)
      (p:B->bool) (y:B).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h v /\ curve_place (k,l) h q /\
          curve_place (k,l) h p /\ a IN ring_carrier k /\
          ring_sub l x (h a) IN
           {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))} /\
          ring_sub l x (h a) IN
           {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))} /\
          x IN p /\
          ~(ring_sub l x (h a) IN
            {z | z IN p /\ (z = ring_0 l \/ ~(ring_inv l z IN p))}) /\
          y IN ring_carrier l /\ ~(y IN p)
          ==> ?g. g IN ring_carrier l /\ ~(g = ring_0 l) /\
                  g IN v /\ g IN q /\
                  ring_inv l g IN v /\ ring_inv l g IN q /\
                  (!w. curve_place (k,l) h w /\ x IN w ==> g IN w) /\
                  ring_mul l g y IN p`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t] CURVE_PLACE_IMP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`v:B->bool`; `q:B->bool`; `p:B->bool`] THEN
    SUBGOAL_THEN `~(y:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `p:B->bool`]
      cice_b1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      rand(rator(concl th)) = `ring_sub l (x:B) ((h:A->B) c)`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gp")) THEN
    SUBGOAL_THEN `~(a:A = c)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`; `c:A`; t]
        cice_b4u) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`v:B->bool`; `q:B->bool`] THEN
    SUBGOAL_THEN `~(ring_inv l (ring_sub l (x:B) ((h:A->B) c)) IN p)`
    ASSUME_TAC THENL [REMOVE_THEN "gp" MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`;
                   `ring_sub l (x:B) ((h:A->B) c)`; `y:B`] cice_b4a) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `N:num`)] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w /\ (x:B) IN w
          ==> ring_pow l (ring_sub l x (h(c:A))) (N:num) IN w`
    ASSUME_TAC THENL
     [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
        CURVE_PLACE_IMP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[IN_SUBRING_SUB];
      ALL_TAC] THEN
    EXISTS_TAC `ring_pow l (ring_sub l (x:B) ((h:A->B) c)) (N:num)` THEN
    ASM_SIMP_TAC[RING_POW; RING_INV_POW; IN_SUBRING_POW; FIELD_POW_EQ_0]) in
  (* CICE b4b v2, with s nonzero (neutral local): CLEAR, by FINITE_INDUCT_STRONG
    over a set P of poles. *)
  let cice_b4b = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (a:A) (v:B->bool) (q:B->bool).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h v /\ curve_place (k,l) h q /\
          a IN ring_carrier k /\
          ring_sub l x (h a) IN
           {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))} /\
          ring_sub l x (h a) IN
           {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))}
          ==> !P. FINITE P
                  ==> (!p. p IN P
                           ==> curve_place (k,l) h p /\ x IN p /\
                               ~(ring_sub l x (h a) IN
                                 {z | z IN p /\
                                      (z = ring_0 l \/ ~(ring_inv l z IN p))}))
                  ==> !y. y IN ring_carrier l /\
                          (!w. curve_place (k,l) h w /\ x IN w /\ ~(y IN w)
                               ==> w IN P)
                          ==> ?s. s IN ring_carrier l /\ ~(s = ring_0 l) /\
                                  s IN v /\ s IN q /\
                                  ring_inv l s IN v /\ ring_inv l s IN q /\
                                  integral_element
                                   (subring_generated l
                                     (x INSERT IMAGE h (ring_carrier k)),l) I
                                   (ring_mul l s y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t] CURVE_PLACE_IMP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`v:B->bool`; `q:B->bool`] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN BETA_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY] THEN X_GEN_TAC `y:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bad")) THEN
      EXISTS_TAC `ring_1 l:B` THEN
      ASM_SIMP_TAC[RING_1; RING_INV_1; RING_MUL_LID; FIELD_NONTRIVIAL] THEN
      MATCH_MP_TAC CURVE_INTEGRAL_ADJOIN_OF_PLACES THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      REMOVE_THEN "bad" (MP_TAC o SPEC `w:B->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:B->bool`; `P:(B->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih0") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "Pc")) THEN
    REMOVE_THEN "ih0" (fun th -> USE_THEN "Pc" (LABEL_TAC "ih" o MP th)) THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bad")) THEN
    ASM_CASES_TAC `(y:B) IN p` THENL
     [REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(w:B->bool = p)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((y:B) IN p)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "bad" (MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`; `v:B->bool`;
                   `q:B->bool`; `p:B->bool`; `y:B`] cice_b4s) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC)] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `ring_mul l (g:B) (y:B)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((y:B) IN w)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~(ring_mul l (g:B) (y:B) IN w)` THEN
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
          CURVE_PLACE_IMP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(w:B->bool = p)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(ring_mul l (g:B) (y:B) IN p)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "bad" (MP_TAC o SPEC `w:B->bool`) THEN
      ASM_REWRITE_TAC[IN_INSERT];
      DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `ring_mul l (s:B) (g:B)` THEN
    ASM_SIMP_TAC[RING_INV_MUL; RING_MUL; GSYM RING_MUL_ASSOC; IN_SUBRING_MUL;
                 FIELD_MUL_EQ_0]) in
  (* CICE b4c (neutral local): the bridge, B INTER m_v SUBSET m_q. *)
  let cice_b4c = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (a:A) (v:B->bool) (q:B->bool) (y:B).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          a IN ring_carrier k /\
          curve_place (k,l) h v /\ curve_place (k,l) h q /\
          ring_sub l x (h a) IN
           {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))} /\
          ring_sub l x (h a) IN
           {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))} /\
          (!y. integral_element
                (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y
                  /\
               y IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}
               ==> y IN {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))})
                 /\
          y IN {z | integral_element
                    (subring_generated
                      (subfield_generated l (x INSERT IMAGE h (ring_carrier k)))
                      {y | y IN ring_carrier
                            (subfield_generated l
                              (x INSERT IMAGE h (ring_carrier k))) /\
                           I y IN v},l) I z} /\
          y IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}
          ==> y IN {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun t ->
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t] CURVE_PLACE_IMP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
     [`v:B->bool`; `q:B->bool`] THEN
    SUBGOAL_THEN `(y:B) IN v` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:B) IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}` THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC]
      THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`; `v:B->bool`;
                   `q:B->bool`] cice_b4b) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{w | curve_place (k,l) (h:A->B) w /\ (x:B) IN w /\ ~((y:B) IN w)}`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w /\ ~((y:B) IN w)}` THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[SUBSET; IN_ELIM_THM]] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `y:B`]
        CURVE_POLES_FINITE_TRANSCENDENTAL) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `p:B->bool` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`;
        `v:B->bool`;
                     `p:B->bool`] cice_b3) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_mul l (s:B) (y:B) IN ring_carrier l /\
                  ~(ring_mul l s y = ring_0 l)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (s:B) (y:B) IN
                  {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))}`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun (t, u) ->
        MP_TAC(ISPECL ([`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`] @ t) u)
          THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
       [[`ring_mul l (s:B) (y:B)`], CURVE_PLACE_NONUNIT_EQ_ORD_POS;
        [`s:B`; `y:B`], CURVE_ORD_MUL; [`s:B`], CURVE_PLACE_UNIT_ORD] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `y:B`]
        CURVE_PLACE_NONUNIT_EQ_ORD_POS) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY (fun (t, u) ->
      MP_TAC(ISPECL ([`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`] @ t) u)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
     [[`ring_mul l (s:B) (y:B)`], CURVE_PLACE_NONUNIT_EQ_ORD_POS;
      [`s:B`; `y:B`], CURVE_ORD_MUL; [`s:B`], CURVE_PLACE_UNIT_ORD;
      [`y:B`], CURVE_PLACE_NONUNIT_EQ_ORD_POS] THEN
    INT_ARITH_TAC) in
  (* CICE b5 (neutral local): from the shared centre, the two places agree. *)
  let cice_b5 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (a:A) (v:B->bool) (q:B->bool).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          ring_char k = 0 /\
          transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          a IN ring_carrier k /\
          curve_place (k,l) h v /\ curve_place (k,l) h q /\
          ring_sub l x (h a) IN
           {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))} /\
          ring_sub l x (h a) IN
           {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))} /\
          (!y. integral_element
                (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y
                  /\
               y IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}
               ==> y IN {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))})
          ==> q = v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `separable_extension
      (subfield_generated (l:B ring)
        ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring))),l) (I:B->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; RING_CHAR_SUBFIELD_GENERATED]
        THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [field_extension]) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`;
                   `v:B->bool`; `q:B->bool`] cice_b2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!y:B. y IN ring_carrier (subfield_generated (l:B ring)
              ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring))))
            ==> (I y IN (q:B->bool) <=>
                 y IN {y:B | y IN ring_carrier (subfield_generated l
                        (x INSERT IMAGE h (ring_carrier k))) /\ I y IN
                          (v:B->bool)})`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o GEN_REWRITE_RULE I [EXTENSION] o
        check (is_eq o concl)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; I_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:B. y IN ring_carrier (subfield_generated (l:B ring)
              ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring))))
            ==> (I y IN (v:B->bool) <=>
                 y IN {y:B | y IN ring_carrier (subfield_generated l
                        (x INSERT IMAGE h (ring_carrier k))) /\ I y IN v})`
    ASSUME_TAC THENL [SIMP_TAC[IN_ELIM_THM; I_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`;
                   `v:B->bool`; `v:B->bool`] cice_b3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`;
                   `v:B->bool`; `q:B->bool`] cice_b3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `!(R:B ring) (s:B->bool) (t:B->bool).
        maximal_ideal R s /\ maximal_ideal R t /\ s SUBSET t ==> t = s`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:B->bool` o check
        (fun th -> is_forall (concl th) && free_in `s:B->bool` (concl th))) THEN
      ASM_REWRITE_TAC[PSUBSET] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension ((k:A ring),subfield_generated (l:B ring)
        ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))) h` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[SUBSET; IN_INSERT] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `subfield_generated (l:B ring)
        ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))`;
      `l:B ring`; `h:A->B`; `I:B->B`;
      `{y:B | y IN ring_carrier (subfield_generated (l:B ring)
               ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))) /\
              I y IN (v:B->bool)}`;
      `q:B->bool`; `v:B->bool`] CURVE_PLACE_CENTRE_INJ) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[I_O_ID] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `subring_generated (l:B ring)
     {z:B | integral_element
       (subring_generated
         (subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A
           ring))))
         {y:B | y IN ring_carrier (subfield_generated l
                  (x INSERT IMAGE h (ring_carrier k))) /\ I y IN (v:B->bool)},l)
                    I z}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC cice_b4c THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `x:B`; `a:A`; `v:B->bool`] THEN
    ASM_REWRITE_TAC[]) in
  prove
  (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (v:B->bool) (q:B->bool).
        field_extension (k,l) h /\ algebraically_closed_field k /\
        ring_char k = 0 /\
        curve_place (k,l) h v /\ curve_place (k,l) h q /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        x IN v /\ x IN q /\
        (!y. integral_element
              (subring_generated l (x INSERT IMAGE h (ring_carrier k)),l) I y /\
             y IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}
             ==> y IN {z | z IN q /\ (z = ring_0 l \/ ~(ring_inv l z IN q))})
        ==> q = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
    [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `v:B->bool`] cice_b1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC cice_b5 THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
    [`subring_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
     `l:B ring`; `I:B->B`; `ring_sub l (x:B) ((h:A->B) a)`]
    INTEGRAL_ELEMENT_IMAGE) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[GSYM I_DEF] (ISPECL
     [`l:B ring`; `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
     RING_HOMOMORPHISM_INCLUSION));
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`subring_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
     `x:B`; `(h:A->B) a`] RING_SUB) THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
    `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
    ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET)];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
  ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE]);;

let CURVE_BASE_CHANGE_ORD_SUB_DIVISIBLE_DESCENT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (n:num) d d'.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_char k = 0 /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\ ~(n = 0) /\
        d IN group_carrier(free_abelian_group {v | curve_place (k,l) h v}) /\
        d' IN group_carrier
               (free_abelian_group {w | curve_place (k',l') h' w}) /\
        (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
               {y | y IN ring_carrier l /\ j y IN w} = v
               ==> dest_frag d' w = dest_frag d v) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v
                  ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
             ==> dest_frag d' w = &0) /\
        (?u. u IN ring_carrier l' /\ ~(u = ring_0 l') /\
             !w. curve_place (k',l') h' w
                 ==> (&n:int) divides (curve_ord l' w u - dest_frag d' w))
        ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                !v. curve_place (k,l) h v
                    ==> (&n:int) divides (curve_ord l v f - dest_frag d v)`,
  let r28_kb = prove
   (`!k l (h:A->B).
       field_extension (k,l) h
       ==> IMAGE h (ring_carrier k) subfield_of l /\
           ring_carrier(subfield_generated l (IMAGE h (ring_carrier k))) =
           IMAGE h (ring_carrier k) /\
           field_extension (subfield_generated l (IMAGE h (ring_carrier k)),l)
                           I /\
           ring_isomorphism (k,subfield_generated l (IMAGE h (ring_carrier k)))
                            h /\
           (!v. curve_place (subfield_generated l (IMAGE h (ring_carrier k)),l)
                            I v <=> curve_place (k,l) h v) /\
           (!v. curve_place (k,l) h v
                ==> curve_place_degree
                     (subfield_generated l (IMAGE h (ring_carrier k)),l) I v =
                    curve_place_degree (k,l) h v)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension;
      ring_monomorphism]) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD) THEN
    SUBGOAL_THEN
     `!v. curve_place (subfield_generated (l:B ring)
                        (IMAGE (h:A->B) (ring_carrier k)),l) I v <=>
          curve_place (k,l) h v`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[curve_place; I_THM; FORALL_IN_IMAGE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `subfield_generated (l:B ring) (IMAGE (h:A->B) (ring_carrier
                     k))`;
                   `l:B ring`; `l:B ring`; `h:A->B`; `I:B->B`; `h:A->B`;
                     `I:B->B`]
      CURVE_PLACE_TRANSPORT) THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I; I_THM; IMAGE_I;
                    FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]) in
  let r28_rp = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (oo:D->bool) (rho:D->B).
       field_extension (k,l) h /\ field_extension (k,k') i /\
       (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
       valuation_subring l' oo /\
       ring_homomorphism(subring_generated l' oo,l) rho /\
       (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f) /\
       (!y. y IN oo
            ==> (rho y = ring_0 l <=> y = ring_0 l' \/ ~(ring_inv l' y IN oo)))
              /\
       (!u. u IN ring_carrier l' /\ ~(u = ring_0 l')
            ==> ?c. c IN ring_carrier k' /\ ring_mul l' (h' c) u IN oo /\
                    ~(rho(ring_mul l' (h' c) u) = ring_0 l)) /\
       (!c. c IN ring_carrier k' /\ h' c IN oo
            ==> ?b. b IN ring_carrier k /\ rho(h' c) = h b)
       ==> regular_prolongation (k',l') h'
             {c | c IN ring_carrier k' /\ h' c IN oo} (l,rho o h') (oo,rho) /\
           IMAGE (rho o h') {c | c IN ring_carrier k' /\ h' c IN oo} =
           IMAGE h (ring_carrier k)`,
    INTRO_TAC "!k l k' l' h h' i j oo rho; fe1 fe3 comp vs rh sec ker reg cst"
      THEN
    SUBGOAL_THEN `IMAGE (rho:D->B) oo = ring_carrier l` ASSUME_TAC THENL
     [SUBGOAL_THEN `(oo:D->bool) subring_of l'` ASSUME_TAC THENL
       [UNDISCH_TAC `valuation_subring l' (oo:D->bool)` THEN
        SIMP_TAC[valuation_subring];
        ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `f:B` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `ring_homomorphism(subring_generated l' oo,l) (rho:D->B)`
          THEN
        ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `y:D` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN EXISTS_TAC `(j:B->D) f` THEN
        USE_THEN "sec" (MP_TAC o SPEC `f:B`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[regular_prolongation; o_THM; IN_ELIM_THM] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `f:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC) THEN
      USE_THEN "cst" (MP_TAC o SPEC `c:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(i:A->C) b` THEN
      SUBGOAL_THEN `(i:A->C) b IN ring_carrier k' /\ (h:A->B) b IN ring_carrier
        l`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `field_extension (k,k') (i:A->C)` THEN
        UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
        REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "comp" (MP_TAC o SPEC `b:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      USE_THEN "sec" (MP_TAC o SPEC `(h:A->B) b`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      UNDISCH_TAC `(j:B->D)((h:A->B) b) = (h':C->D)((i:A->C) b)` THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]]) in
  let r28_av = prove
   (`!k' l' (h':C->D) (oo:D->bool) (l:B ring) (rho:D->B).
       field_extension (k',l') h' /\ valuation_subring l' oo /\
       ring_homomorphism(subring_generated l' oo,l) rho /\
       (!y. y IN oo
            ==> (rho y = ring_0 l <=> y = ring_0 l' \/ ~(ring_inv l' y IN oo)))
       ==> valuation_subring k' {c | c IN ring_carrier k' /\ h' c IN oo} /\
           ring_homomorphism
            (subring_generated k' {c | c IN ring_carrier k' /\ h' c IN oo},l)
            (rho o h') /\
           (!y. y IN {c | c IN ring_carrier k' /\ h' c IN oo}
                ==> ((rho o h') y = ring_0 l <=>
                     y = ring_0 k' \/
                     ~(ring_inv k' y IN
                       {c | c IN ring_carrier k' /\ h' c IN oo})))`,
    INTRO_TAC "!k' l' h' oo l rho; fe vs rh ker" THEN
    ABBREV_TAC `av = {c | c IN ring_carrier k' /\ (h':C->D) c IN oo}` THEN
    SUBGOAL_THEN `!c:C. c IN av <=> c IN ring_carrier k' /\ (h':C->D) c IN oo`
    (LABEL_TAC "avd") THENL
     [EXPAND_TAC "av" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `(oo:D->bool) subring_of l'` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring l' (oo:D->bool)` THEN
      SIMP_TAC[valuation_subring]; ALL_TAC] THEN
    UNDISCH_TAC `field_extension (k',l') (h':C->D)` THEN
    REWRITE_TAC[field_extension; ring_monomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))) THEN
    MAP_EVERY (fun th -> ASSUME_TAC(MATCH_MP th
       (ASSUME `ring_homomorphism(k',l') (h':C->D)`)))
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
      RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
    SUBGOAL_THEN
     `!x:C. x IN ring_carrier k' ==> (h':C->D) x IN ring_carrier l'`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k',l') (h':C->D)` THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:C. x IN ring_carrier k'
                        ==> ((h':C->D) x = ring_0 l' <=> x = ring_0 k')`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:C` THEN DISCH_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_0];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN `(av:C->bool) subring_of k'` ASSUME_TAC THENL
     [UNDISCH_TAC `(oo:D->bool) subring_of l'` THEN
      ASM_SIMP_TAC[subring_of; SUBSET; RING_0; RING_1; RING_NEG; RING_ADD;
                   RING_MUL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[valuation_subring] THEN X_GEN_TAC `x:C` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `valuation_subring l' (oo:D->bool)` THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `(h':C->D) x` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated l' (oo:D->bool)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                   CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier k' /\ (h':C->D) y IN oo`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:C) IN av` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "ker" (MP_TAC o SPEC `(h':C->D) y`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:C`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]) in
  let r28_kc = prove
   (`!k l (h:A->B).
       field_extension (k,l) h /\ curve_over (k,l) h
       ==> curve_over (subfield_generated l (IMAGE h (ring_carrier k)),l) I`,
    INTRO_TAC "!k l h; fe co" THEN
    USE_THEN "fe" (STRIP_ASSUME_TAC o MATCH_MP r28_kb) THEN
    SUBGOAL_THEN
     `!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B)
       w})
          ==> curve_divisor_degree
               (subfield_generated (l:B ring) (IMAGE h (ring_carrier k)),l) I d
                 =
              curve_divisor_degree (k,l) h d`
    (LABEL_TAC "dd") THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; curve_divisor_degree] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ISUM_EQ THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `kahler_module (subfield_generated (l:B ring) (IMAGE (h:A->B) (ring_carrier
       k)),l)
                    I = kahler_module (k,l) h`
    (LABEL_TAC "km") THENL
     [REWRITE_TAC[kahler_module; kahler_relations; derivation_relations; I_THM]
       THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN SMT_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "co" (MP_TAC o REWRITE_RULE[curve_over;
      curve_has_principal_divisors]) THEN
    REWRITE_TAC[curve_over; curve_has_principal_divisors] THEN ASM_REWRITE_TAC[]
      THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[]]) in
  let r28_si = prove
   (`!(k:A ring) (l:B ring) (h:A->B).
       field_extension (k,l) h
       ==> curve_speciality_index
            (subfield_generated l (IMAGE h (ring_carrier k)),l) I frag_0 =
           curve_speciality_index (k,l) h frag_0`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP r28_kb) THEN
    MATCH_MP_TAC CURVE_SPECIALITY_INDEX_BASE_TRANSPORT THEN
    EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[I_THM; FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                    EMPTY_SUBSET]) in
  let r28_gl = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\
          (?x. transcendental_over (k,l) h x /\
               finite_extension
                (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                    I) /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
                I) /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          algebraically_closed_field k' /\
          curve_over (k,l) h /\ curve_over (k',l') h'
          ==> curve_speciality_index
               (subfield_generated l (IMAGE h (ring_carrier k)),l) I frag_0 =
              curve_speciality_index (k',l') h' frag_0`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
      CURVE_BASE_CHANGE_GENUS_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[curve_genus] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC r28_si THEN ASM_REWRITE_TAC[]) in
  let r28_x2 = prove
   (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (oo:D->bool)
      (rho:D->B) (x0:B).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\ ring_char k = 0 /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
                I) /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f) /\
          transcendental_over (k,l) h x0 /\
          finite_extension
           (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I
          ==> j x0 IN oo /\
              transcendental_over
               (subfield_generated l (IMAGE h (ring_carrier k)),l) I
               (rho (j x0)) /\
              finite_extension
               (subfield_generated l (rho (j x0) INSERT IMAGE h (ring_carrier
                 k)),
                l) I /\
              extension_degree
               (subfield_generated l' (j x0 INSERT IMAGE h' (ring_carrier k')),
                l') I =
              extension_degree
               (subfield_generated l (rho (j x0) INSERT IMAGE h (ring_carrier
                 k)),
                l) I`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASSUME_TAC(MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER
      (ASSUME `transcendental_over (k,l) (h:A->B) x0`)) THEN
    SUBGOAL_THEN `?y. transcendental_over (k',l') (h':C->D) y` ASSUME_TAC THENL
     [EXISTS_TAC `x:D` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->D) x0 IN oo /\ (rho:D->B)(j x0) = x0` STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(MATCH_MP r28_kb
        (ASSUME `field_extension (k,l) (h:A->B)`)) THEN STRIP_TAC THEN
      REWRITE_TAC[transcendental_over] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`h:A->B`; `I:B->B`; `k:A ring`;
        `subfield_generated l (IMAGE (h:A->B) (ring_carrier k))`;
        `l:B ring`; `x0:B`] ALGEBRAIC_OVER_ISOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
      REWRITE_TAC[I_O_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x0` THEN
      SIMP_TAC[transcendental_over];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_BASE_CHANGE_ADJOIN_DEGREE_EQ
        THEN
      EXISTS_TAC `i:A->C` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `separable_extension
         (subfield_generated l (x0 INSERT IMAGE (h:A->B) (ring_carrier k)),l) I`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
        ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                     RING_CHAR_SUBFIELD_GENERATED] THEN
        UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
        UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN
        MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE; field_extension];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `x0:B`]
        CURVE_BASE_CHANGE_SEPARATING_IMAGE) THEN
      ASM_SIMP_TAC[]]) in
  let r28_pm2 = prove
   (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) (h:A->B) (h':C->D) (i:A->C)
     (j:B->D) (oo:D->bool) (rho:D->B) (x0:B).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
          algebraically_closed_field k /\
          (?x. transcendental_over (k,l) h x /\
               finite_extension
                (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                    I) /\
          (?x. transcendental_over (k',l') h' x /\
               finite_extension
                (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
                I) /\
          subfield_generated l'
           (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
          ring_char k = 0 /\ algebraically_closed_field k' /\
          curve_over (k,l) h /\ curve_over (k',l') h' /\
          valuation_subring l' oo /\
          ring_homomorphism(subring_generated l' oo,l) rho /\
          (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f) /\
          (!y. y IN oo
               ==> (rho y = ring_0 l <=> y = ring_0 l' \/ ~(ring_inv l' y IN
                 oo)))
          /\
          (!u. u IN ring_carrier l' /\ ~(u = ring_0 l')
               ==> ?c. c IN ring_carrier k' /\ ring_mul l' (h' c) u IN oo /\
                       ~(rho(ring_mul l' (h' c) u) = ring_0 l)) /\
          (!c. c IN ring_carrier k' /\ h' c IN oo
               ==> ?b. b IN ring_carrier k /\ rho(h' c) = h b) /\
          transcendental_over (k,l) h x0 /\
          finite_extension
           (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I
          ==> ?pm:(D->bool)->(B->bool).
               (!pl. curve_place (k',l') h' pl
                     ==> curve_place
                          (subfield_generated l (IMAGE h (ring_carrier k)),l) I
                          (pm pl)) /\
               (!f d wb.
                  f IN oo /\ ~(rho f = ring_0 l) /\
                  d IN group_carrier
                        (free_abelian_group {pl | curve_place (k',l') h' pl}) /\
                  (!pl. curve_place (k',l') h' pl
                        ==> dest_frag d pl = curve_ord l' pl f) /\
                  curve_place
                   (subfield_generated l (IMAGE h (ring_carrier k)),l) I wb
                  ==> dest_frag (frag_extend (frag_of o pm) d) wb =
                      curve_ord l wb (rho f)) /\
               (!pl.
                 curve_place (k',l') h' pl
                 ==> curve_place (k,l) h (pm pl) /\
                     ((?a. a IN {c | c IN ring_carrier k' /\ h' c IN oo} /\
                           ring_sub l' (j x0) (h' a) IN
                           {y | y IN pl /\
                                (y = ring_0 l' \/ ~(ring_inv l' y IN pl))})
                      ==> !e a. e IN oo /\
                                integral_element
                                 (subring_generated l'
                                   (j x0 INSERT IMAGE h' (ring_carrier k')),l')
                                 I e /\
                                a IN {c | c IN ring_carrier k' /\ h' c IN oo} /\
                                ring_sub l' e (h' a) IN
                                {y | y IN pl /\
                                     (y = ring_0 l' \/ ~(ring_inv l' y IN pl))}
                                ==> ring_sub l (rho e) ((rho o h') a) IN
                                    {y | y IN pm pl /\
                                         (y = ring_0 l \/
                                          ~(ring_inv l y IN pm pl))}) /\
                     (~(?a. a IN {c | c IN ring_carrier k' /\ h' c IN oo} /\
                            ring_sub l' (j x0) (h' a) IN
                            {y | y IN pl /\
                                 (y = ring_0 l' \/ ~(ring_inv l' y IN pl))})
                      ==> !e a. e IN oo /\
                                integral_element
                                 (subring_generated l'
                                   (ring_inv l' (j x0) INSERT
                                    IMAGE h' (ring_carrier k')),l')
                                 I e /\
                                a IN {c | c IN ring_carrier k' /\ h' c IN oo} /\
                                ring_sub l' e (h' a) IN
                                {y | y IN pl /\
                                     (y = ring_0 l' \/ ~(ring_inv l' y IN pl))}
                                ==> ring_sub l (rho e) ((rho o h') a) IN
                                    {y | y IN pm pl /\
                                         (y = ring_0 l \/
                                          ~(ring_inv l y IN pm pl))}))`
  ,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `i:A->C`; `j:B->D`; `oo:D->bool`; `rho:D->B`] r28_rp) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`k':C ring`; `l':D ring`; `h':C->D`; `oo:D->bool`;
      `l:B ring`; `rho:D->B`] r28_av) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `i:A->C`; `j:B->D`] r28_gl) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `i:A->C`; `j:B->D`; `oo:D->bool`; `rho:D->B`; `x0:B`]
      r28_x2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`] r28_kc) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension (k:A ring,l:B ring) (h:A->B)` THEN
      SIMP_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
      `{c | c IN ring_carrier k' /\ (h':C->D) c IN oo}`; `l:B ring`;
      `(rho:D->B) o (h':C->D)`; `oo:D->bool`; `rho:D->B`; `(j:B->D) x0`]
      REGULAR_PROLONGATION_RESIDUE_INTEGRAL_SURJECTIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
      `{c | c IN ring_carrier k' /\ (h':C->D) c IN oo}`; `l:B ring`;
      `(rho:D->B) o (h':C->D)`; `oo:D->bool`; `rho:D->B`; `(j:B->D) x0`]
      REGULAR_PROLONGATION_PLACE_MAP_ORD_CENTRE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `pm:(D->bool)->(B->bool)`
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
       (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4"))))) THEN
    EXISTS_TAC `pm:(D->bool)->(B->bool)` THEN
    CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "c2" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `pl:D->bool` THEN
    MP_TAC(MATCH_MP r28_kb
     (ASSUME `field_extension (k:A ring,l:B ring) (h:A->B)`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(funpow 4 CONJUNCT2 th))])
      THEN
    MATCH_MP_TAC(TAUT
     `(A /\ P ==> C /\ Q) /\ (A /\ ~P ==> C /\ R)
      ==> (A ==> C /\ (P ==> Q) /\ (~P ==> R))`) THEN
    CONJ_TAC THENL
     [USE_THEN "c3" (ACCEPT_TAC o SPEC `pl:D->bool`);
      USE_THEN "c4" (ACCEPT_TAC o SPEC `pl:D->bool`)]
  ) in
  let r28_b1 = prove
   (`!(k:A ring) (l:B ring) (h:A->B) (x:B) (v:B->bool).
          field_extension (k,l) h /\ algebraically_closed_field k /\
          curve_place (k,l) h v /\
          transcendental_over (k,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
          x IN v
          ==> ?a. a IN ring_carrier k /\
                  ring_sub l x (h a) IN
                  {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `x:B`]
      CURVE_PLACE_RESIDUE_CONSTANT_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `transcendental_over (k,l) (h:A->B) x` THEN
    SIMP_TAC[transcendental_over]) in
  let r28_r7a = prove
   (`!(k:A ring) (l:B ring) (k':C ring) (l':D ring) (h:A->B) (h':C->D) (i:A->C)
     (j:B->D) (rho:D->B) (oo:D->bool) (av:C->bool) (pm:(D->bool)->(B->bool))
     (x1:B) (v:B->bool) (w:D->bool).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c) /\ i c IN av) /\
          algebraically_closed_field k /\ ring_char k = 0 /\
          (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f) /\
          transcendental_over (k,l) h x1 /\
          finite_extension
           (subfield_generated l (x1 INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h v /\ curve_place (k',l') h' w /\
          {y | y IN ring_carrier l /\ j y IN w} = v /\
          curve_place (k,l) h (pm w) /\ x1 IN v /\
          (!e a. e IN oo /\
                 integral_element
                  (subring_generated l'
                    (j x1 INSERT IMAGE h' (ring_carrier k')),l') I e /\
                 a IN av /\
                 ring_sub l' e (h' a) IN
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                 ==> ring_sub l (rho e) ((rho o h') a) IN
                     {y | y IN pm w /\
                          (y = ring_0 l \/ ~(ring_inv l y IN pm w))})
          ==> pm w = v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_INTEGRAL_CENTRE_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `x1:B`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(q ==> p) /\ q ==> p /\ q`) THEN CONJ_TAC THENL
    [DISCH_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x1:B`; `v:B->bool`]
       r28_b1) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)
       THEN
     SUBGOAL_THEN
      `ring_sub (l:B ring) (x1:B) ((h:A->B) c) IN
       {z:B | z IN (pm:(D->bool)->(B->bool)) (w:D->bool) /\
              (z = ring_0 l \/ ~(ring_inv l z IN pm w))}`
      MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MP_TAC(ISPECL
        [`subring_generated (l:B ring)
           ((x1:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))`;
         `l:B ring`; `I:B->B`; `ring_sub (l:B ring) (x1:B) ((h:A->B) c)`]
        INTEGRAL_ELEMENT_IMAGE) THEN
      REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [ACCEPT_TAC(REWRITE_RULE[GSYM I_DEF] (ISPECL
         [`l:B ring`; `(x1:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring))`]
         RING_HOMOMORPHISM_INCLUSION));
        ALL_TAC] THEN
      MP_TAC(ISPECL
        [`subring_generated (l:B ring)
           ((x1:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))`;
         `x1:B`; `(h:A->B) c`] RING_SUB) THEN
      REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN
        `(x1:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)) SUBSET
         ring_carrier (l:B ring)`
        ASSUME_TAC THENL
       [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
         [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
          FIRST_ASSUM(ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET)];
        ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_SIMP_TAC[IN_INSERT; FUN_IN_IMAGE];
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
     SUBGOAL_THEN `(pm:(D->bool)->(B->bool)) w subring_of (l:B ring) /\
                   (h:A->B) c IN pm w` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
      SIMP_TAC[ASSUME `(c:A) IN ring_carrier (k:A ring)`];
      ALL_TAC] THEN
     SUBGOAL_THEN `(x1:B) IN ring_carrier (l:B ring) /\ (h:A->B) c IN
       ring_carrier l`
       STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
        MP_TAC(MATCH_MP FIELD_EXTENSION_IMP_SUBSET
          (ASSUME `field_extension ((k:A ring),(l:B ring)) (h:A->B)`)) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
     SUBGOAL_THEN
       `ring_add (l:B ring) (ring_sub l (x1:B) ((h:A->B) c)) (h c) = x1`
       (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[RING_RULE `ring_add (r:B ring) (ring_sub r (x:B) y) y = x`];
      ALL_TAC] THEN
     UNDISCH_TAC `(pm:(D->bool)->(B->bool)) w subring_of (l:B ring)` THEN
     REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
     FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     X_GEN_TAC `y:B` THEN STRIP_TAC THEN
     SUBGOAL_THEN `ring_homomorphism ((k:A ring),(l:B ring)) (h:A->B) /\
                   ring_homomorphism ((l:B ring),(l':D ring)) (j:B->D) /\
                   ring_homomorphism ((k:A ring),(k':C ring)) (i:A->C) /\
                   ring_homomorphism ((k':C ring),(l':D ring)) (h':C->D)`
       STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
     SUBGOAL_THEN `(y:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER); ALL_TAC]
       THEN
     SUBGOAL_THEN
       `(h':C->D) ((i:A->C) (ring_0 (k:A ring))) = ring_0 (l':D ring) /\
        (i:A->C) (ring_0 (k:A ring)) IN (av:C->bool) /\
        (rho:D->B) (ring_0 (l':D ring)) = ring_0 (l:B ring)`
       STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o C MP (SPEC `k:A ring` RING_0) o
                    SPEC `ring_0 (k:A ring)`) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism ((k:A ring),(l:B ring)) (h:A->B)`)) THEN
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o C MP (SPEC `k:A ring` RING_0) o
                    SPEC `ring_0 (k:A ring)`);
        FIRST_ASSUM(MP_TAC o CONJUNCT2 o C MP (ISPEC `l:B ring` RING_0) o
                    SPEC `ring_0 (l:B ring)`) THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism ((l:B ring),(l':D ring)) (j:B->D)`)) THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
     SUBGOAL_THEN `(j:B->D) y IN ring_carrier (l':D ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism ((l:B ring),(l':D ring)) (j:B->D)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
     FIRST_ASSUM(MP_TAC o C MP (ASSUME `(y:B) IN ring_carrier (l:B ring)`) o
                 SPEC `y:B`) THEN STRIP_TAC THEN
     FIRST_ASSUM(MP_TAC o SPECL [`(j:B->D) y`; `(i:A->C) (ring_0 (k:A ring))`])
       THEN
     REWRITE_TAC[o_THM;
       ASSUME `(h':C->D) ((i:A->C) (ring_0 (k:A ring))) = ring_0 (l':D ring)`;
       ASSUME `(rho:D->B) (ring_0 (l':D ring)) = ring_0 (l:B ring)`;
       ASSUME `(rho:D->B) ((j:B->D) y) = y`;
       ASSUME `(i:A->C) (ring_0 (k:A ring)) IN (av:C->bool)`;
       ASSUME `(j:B->D) y IN (oo:D->bool)`;
       MATCH_MP RING_SUB_RZERO (ASSUME `(j:B->D) y IN ring_carrier (l':D
         ring)`);
       MATCH_MP RING_SUB_RZERO (ASSUME `(y:B) IN ring_carrier (l:B ring)`)] THEN
     DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`subring_generated (l:B ring)
          ((x1:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))`;
        `l':D ring`; `j:B->D`;
        `(j:B->D) x1 INSERT IMAGE (h':C->D) (ring_carrier (k':C ring))`;
        `(j:B->D) y`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
      SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
       ASSUME `ring_homomorphism ((l:B ring),(l':D ring)) (j:B->D)`] THEN
      CONJ_TAC THENL
      [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
         `(x1:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring))`]
         SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
       ANTS_TAC THENL
       [ASM_REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
        [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
         FIRST_ASSUM(ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET)];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
       MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
       REWRITE_TAC[IMAGE_CLAUSES; INSERT_SUBSET; IN_INSERT] THEN
       REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INSERT] THEN
       X_GEN_TAC `c:A` THEN DISCH_TAC THEN DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE]
         THEN
       EXISTS_TAC `(i:A->C) c` THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          C MP (ASSUME `(c:A) IN ring_carrier (k:A ring)`) o SPEC `c:A`);
        UNDISCH_TAC `ring_homomorphism ((k:A ring),(k':C ring)) (i:A->C)` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]];
       MP_TAC(ISPECL [`subring_generated (l:B ring)
           ((x1:B) INSERT IMAGE (h:A->B) (ring_carrier (k:A ring)))`;
         `l:B ring`; `l':D ring`; `I:B->B`; `j:B->D`; `y:B`]
         INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
       REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION]];
      UNDISCH_TAC `(y:B) IN {z | z IN (v:B->bool) /\
                     (z = ring_0 (l:B ring) \/ ~(ring_inv l z IN v))}` THEN
      EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `y = ring_0 (l:B ring)` THEN ASM_REWRITE_TAC[] THENL
      [SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism ((l:B ring),(l':D ring)) (j:B->D)`)];
       MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`] FIELD_HOMOMORPHISM_INV)
         THEN
       ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP CURVE_PLACE_IMP th]);
        ALL_TAC] THEN
       DISCH_THEN(fun th -> SIMP_TAC
        [GSYM(MATCH_MP th (ASSUME `(y:B) IN ring_carrier (l:B ring)`));
         MATCH_MP RING_INV (ASSUME `(y:B) IN ring_carrier (l:B ring)`)]) THEN
       CONV_TAC TAUT]]]) in
  let r28_r7 = prove ( `!(k:A ring) (l:B ring) (k':C ring) (l':D ring) (h:A->B)
    (h':C->D) (i:A->C)
     (j:B->D) (rho:D->B) (oo:D->bool) (av:C->bool) (pm:(D->bool)->(B->bool))
     (x0:B) (v:B->bool) (w:D->bool).
          field_extension (k,l) h /\ field_extension (k',l') h' /\
          field_extension (k,k') i /\ field_extension (l,l') j /\
          (!c. c IN ring_carrier k ==> j(h c) = h'(i c) /\ i c IN av) /\
          av SUBSET ring_carrier k' /\
          algebraically_closed_field k /\ ring_char k = 0 /\
          (!f. f IN ring_carrier l ==> j f IN oo /\ rho(j f) = f) /\
          transcendental_over (k,l) h x0 /\
          finite_extension
           (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
          curve_place (k,l) h v /\ curve_place (k',l') h' w /\
          {y | y IN ring_carrier l /\ j y IN w} = v /\
          curve_place (k,l) h (pm w) /\
          ((?a. a IN av /\
                ring_sub l' (j x0) (h' a) IN
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
           ==> !e a. e IN oo /\
                     integral_element
                      (subring_generated l'
                        (j x0 INSERT IMAGE h' (ring_carrier k')),l') I e /\
                     a IN av /\
                     ring_sub l' e (h' a) IN
                     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                     ==> ring_sub l (rho e) ((rho o h') a) IN
                         {y | y IN pm w /\
                              (y = ring_0 l \/ ~(ring_inv l y IN pm w))}) /\
          (~(?a. a IN av /\
                 ring_sub l' (j x0) (h' a) IN
                 {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
           ==> !e a. e IN oo /\
                     integral_element
                      (subring_generated l'
                        (ring_inv l' (j x0) INSERT IMAGE h' (ring_carrier k')),
                       l') I e /\
                     a IN av /\
                     ring_sub l' e (h' a) IN
                     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}
                     ==> ring_sub l (rho e) ((rho o h') a) IN
                         {y | y IN pm w /\
                              (y = ring_0 l \/ ~(ring_inv l y IN pm w))})
          ==> pm w = v`,
  (REPEAT GEN_TAC THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [MP_TAC(MATCH_MP CURVE_PLACE_IMP (ASSUME
       `curve_place ((k:A ring),(l:B ring)) (h:A->B) (v:B->bool)`)) THEN
         SIMP_TAC[];
     MP_TAC(MATCH_MP CURVE_PLACE_IMP (ASSUME
       `curve_place ((k':C ring),(l':D ring)) (h':C->D) (w:D->bool)`)) THEN
         SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_homomorphism ((k:A ring),(l:B ring)) (h:A->B) /\
     ring_homomorphism ((l:B ring),(l':D ring)) (j:B->D) /\
     ring_homomorphism ((k:A ring),(k':C ring)) (i:A->C) /\
     ring_homomorphism ((k':C ring),(l':D ring)) (h':C->D)` STRIP_ASSUME_TAC
       THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
  (SUBGOAL_THEN `(x0:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER); ALL_TAC])
     THEN
  (SUBGOAL_THEN `(j:B->D) (x0:B) IN ring_carrier (l':D ring)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP FIELD_EXTENSION_IMP_SUBSET
     (ASSUME `field_extension ((l:B ring),(l':D ring)) (j:B->D)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `(j:B->D) (ring_inv (l:B ring) (x0:B)) = ring_inv (l':D ring) (j
    x0)`
     ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`] FIELD_HOMOMORPHISM_INV)
     THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]) THEN
  (SUBGOAL_THEN `(i:A->C) (ring_0 (k:A ring)) IN (av:C->bool) /\
     (h':C->D) (i (ring_0 k)) = ring_0 (l':D ring)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `ring_0 (k:A ring)`) THEN REWRITE_TAC[RING_0] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism ((k:A ring),(l:B ring)) (h:A->B)`);
     MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism ((l:B ring),(l':D ring)) (j:B->D)`)]; ALL_TAC])
        THEN
  (SUBGOAL_THEN `ring_sub (l':D ring) ((j:B->D) (x0:B)) (ring_0 l') = j x0`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_RULE `ring_sub (r:D ring) (x:D) (ring_0 r) = x`];
     ALL_TAC]) THEN
  (ASM_CASES_TAC `?a:C. a IN (av:C->bool) /\
     ring_sub (l':D ring) ((j:B->D) (x0:B)) ((h':C->D) a) IN
     {y | y IN (w:D->bool) /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`) THENL
   [(FIRST_X_ASSUM(fun th -> let a = lhand(concl th) in
     if is_exists a then MP_TAC(MP th (ASSUME a)) else failwith "r7P") THEN
       DISCH_TAC) THEN
    (MATCH_MP_TAC (ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`;
     `h':C->D`; `i:A->C`; `j:B->D`; `rho:D->B`; `oo:D->bool`; `av:C->bool`;
     `pm:(D->bool)->(B->bool)`; `x0:B`; `v:B->bool`; `w:D->bool`] r28_r7a) THEN
   ASM_REWRITE_TAC[]) THEN
    (FIRST_X_ASSUM(X_CHOOSE_THEN `a:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[IN_ELIM_THM])))) THEN
    (SUBGOAL_THEN `(a:C) IN ring_carrier (k':C ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `(av:C->bool) SUBSET ring_carrier (k':C ring)` THEN
     REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN `(h':C->D) a IN (w:D->bool) /\ h' a IN ring_carrier (l':D
      ring) /\
     (w:D->bool) subring_of (l':D ring)` STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP CURVE_PLACE_IMP (ASSUME
      `curve_place ((k':C ring),(l':D ring)) (h':C->D) (w:D->bool)`)) THEN
    REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `ring_add (l':D ring) (ring_sub l' ((j:B->D) (x0:B)) ((h':C->D)
     a)) (h' a) =
     j x0` (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add (r:D ring) (ring_sub r (x:D) y) y = x`];
     ALL_TAC] THEN
   UNDISCH_TAC `(w:D->bool) subring_of (l':D ring)` THEN REWRITE_TAC[subring_of]
     THEN
   STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM
     ACCEPT_TAC);
    (FIRST_X_ASSUM(fun th -> let a = lhand(concl th) in
     if is_neg a then MP_TAC(MP th (ASSUME a)) else failwith "r7nP") THEN
       DISCH_TAC) THEN
    (MATCH_MP_TAC (ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`;
     `h':C->D`; `i:A->C`; `j:B->D`; `rho:D->B`; `oo:D->bool`; `av:C->bool`;
     `pm:(D->bool)->(B->bool)`; `ring_inv (l:B ring) (x0:B)`; `v:B->bool`;
       `w:D->bool`]
     r28_r7a) THEN
   ASM_SIMP_TAC[TRANSCENDENTAL_OVER_RING_INV; SUBFIELD_GENERATED_INSERT_INV])
     THEN
    (ASM_CASES_TAC `(x0:B) IN (v:B->bool)`) THENL
    [(SUBGOAL_THEN `(j:B->D) (x0:B) IN (w:D->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `(x0:B) IN (v:B->bool)` THEN EXPAND_TAC "v" THEN
     REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[]; ALL_TAC] THEN
   FIRST_ASSUM(MP_TAC o SPEC `(i:A->C) (ring_0 (k:A ring))` o
     REWRITE_RULE[NOT_EXISTS_THM] o
     check (is_neg o concl)) THEN
   ASM_REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
   EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_INV]);
     (MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP CURVE_PLACE_IMP (ASSUME
     `curve_place ((k:A ring),(l:B ring)) (h:A->B) (v:B->bool)`)))) THEN
   REWRITE_TAC[valuation_subring] THEN
   DISCH_THEN(MP_TAC o SPEC `x0:B` o CONJUNCT2 o CONJUNCT2) THEN
   ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((x0:B) IN (v:B->bool))` THEN ASM_REWRITE_TAC[]
     THEN
    MP_TAC(MATCH_MP CURVE_PLACE_IMP (ASSUME
     `curve_place ((k:A ring),(l:B ring)) (h:A->B) (v:B->bool)`)) THEN
       SIMP_TAC[];
    REWRITE_TAC[]])]]) in
  let r28_u1 = prove (
   `!(k:A ring) (l:B ring) (k':C ring) (l':D ring) (h':C->D) (i:A->C)
     (oo:D->bool) (rho:D->B) (x1:D) (n:num) (d':(D->bool)frag) (u:D).
          (!y. y IN ring_carrier l' /\ ~(y = ring_0 l')
               ==> ?c. c IN ring_carrier k' /\ ring_mul l' (h' c) y IN oo /\
                       ~(rho(ring_mul l' (h' c) y) = ring_0 l)) /\
          (!y. y IN oo
               ==> (rho y = ring_0 l <=> y = ring_0 l' \/ ~(ring_inv l' y IN
                 oo)))
          /\
          field_extension (k',l') h' /\ field_extension (k,k') i /\
          ring_char k = 0 /\ transcendental_over (k',l') h' x1 /\
          finite_extension
           (subfield_generated l' (x1 INSERT IMAGE h' (ring_carrier k')),l') I
             /\
          u IN ring_carrier l' /\ ~(u = ring_0 l') /\
          (!w. curve_place (k',l') h' w
               ==> (&n:int) divides (curve_ord l' w u - dest_frag d' w))
          ==> ?u1 dd. u1 IN oo /\ ~(rho u1 = ring_0 l) /\
                      dd IN group_carrier
                            (free_abelian_group {w | curve_place (k',l') h' w})
                              /\
                      (!w. curve_place (k',l') h' w
                           ==> dest_frag dd w = curve_ord l' w u1) /\
                      (!w. curve_place (k',l') h' w
                           ==> (&n:int) divides
                               (curve_ord l' w u1 - dest_frag d' w))`
  ,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `u:D`) STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(c = ring_0 (k':C ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~((rho:D->B)(ring_mul (l':D ring) ((h':C->D) c) u) = ring_0 (l:B ring))`
      THEN UNDISCH_TAC `ring_mul (l':D ring) ((h':C->D) c) u IN (oo:D->bool)`
        THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (MATCH_MP
       FIELD_EXTENSION_IMP_HOMOMORPHISM
        (ASSUME `field_extension (k':C ring,l':D ring) (h':C->D)`))) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN NO_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul (l':D ring) ((h':C->D) c) u IN ring_carrier l' /\
                  ~(ring_mul (l':D ring) ((h':C->D) c) u = ring_0 l')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `c:C`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[RING_MUL; FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN NO_TAC;
        FIRST_ASSUM(MP_TAC o SPEC `ring_mul (l':D ring) ((h':C->D) c) u`) THEN
        UNDISCH_TAC
         `~((rho:D->B)(ring_mul (l':D ring) ((h':C->D) c) u) = ring_0 (l:B
           ring))`
        THEN UNDISCH_TAC `ring_mul (l':D ring) ((h':C->D) c) u IN (oo:D->bool)`
        THEN CONV_TAC TAUT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `x1:D`]
      CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
      MP_TAC(MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE
       (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM
         (ASSUME `field_extension (k:A ring,k':C ring) (i:A->C)`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    REWRITE_TAC[curve_has_principal_divisors] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mul (l':D ring) ((h':C->D) c) u`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dd:(D->bool)frag` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (l':D ring) ((h':C->D) c) u`; `dd:(D->bool)frag`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`; `c:C`;
                   `u:D`] CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]
  ) in
  let r28_pf = prove
   (`!(r:A->B) d y.
          dest_frag (frag_extend (frag_of o r) d) y =
          isum {x | x IN frag_support d /\ r x = y} (dest_frag d)`,
    (* Library/frag.ml *)
    ACCEPT_TAC DEST_FRAG_EXTEND_FRAG_OF_O) in
  let r28_dv = prove (
   `!(s:(D->bool)->bool) (t:(B->bool)->bool) (pm:(D->bool)->(B->bool))
     (n:num) (dd:(D->bool)frag) (d':(D->bool)frag) (d:(B->bool)frag).
          dd IN group_carrier (free_abelian_group s) /\
          d' IN group_carrier (free_abelian_group s) /\
          (!w. w IN s ==> (&n:int) divides (dest_frag dd w - dest_frag d' w)) /\
          (!v. v IN t
               ==> ?w. w IN s /\ pm w = v /\ dest_frag d' w = dest_frag d v /\
                       !w'. w' IN s /\ pm w' = v /\ ~(dest_frag d' w' = &0)
                            ==> w' = w)
          ==> !v. v IN t
                  ==> (&n:int) divides
                      (dest_frag (frag_extend (frag_of o pm) dd) v -
                       dest_frag d v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. ~(dest_frag dd x = (&0:int)) \/ ~(dest_frag d' x = &0)
                      ==> (x:D->bool) IN s` ASSUME_TAC THENL
     [UNDISCH_TAC `d' IN group_carrier (free_abelian_group (s:(D->bool)->bool))`
      THEN
      UNDISCH_TAC `dd IN group_carrier (free_abelian_group (s:(D->bool)->bool))`
      THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support]
        THEN
      REPEAT DISCH_TAC THEN X_GEN_TAC `x:D->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN NO_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:D->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `dest_frag d (v:B->bool) =
      dest_frag (frag_extend (frag_of o (pm:(D->bool)->(B->bool))) d') v`
    SUBST1_TAC THENL
     [REWRITE_TAC[r28_pf; frag_support; IN_ELIM_THM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rand(concl th) = `dest_frag d (v:B->bool)`)) THEN
      ASM_CASES_TAC `dest_frag d' (w0:D->bool) = (&0:int)` THENL
       [SUBGOAL_THEN `{x | ~(dest_frag d' x = (&0:int)) /\
                           (pm:(D->bool)->(B->bool)) x = v} = {}`
        SUBST1_TAC THENL
         [GEN_REWRITE_TAC I [EXTENSION] THEN
          REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
          X_GEN_TAC `x:D->bool` THEN STRIP_TAC THEN
          UNDISCH_TAC `dest_frag d' (w0:D->bool) = (&0:int)` THEN
          SUBGOAL_THEN `(x:D->bool) = w0` (fun th -> REWRITE_TAC[GSYM th]) THENL
           [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC;
            ASM_REWRITE_TAC[]];
          ASM_REWRITE_TAC[ISUM_CLAUSES]];
        SUBGOAL_THEN `{x | ~(dest_frag d' x = (&0:int)) /\
                           (pm:(D->bool)->(B->bool)) x = v} = {w0}`
        SUBST1_TAC THENL
         [GEN_REWRITE_TAC I [EXTENSION] THEN
          REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
          X_GEN_TAC `x:D->bool` THEN EQ_TAC THENL
           [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
            DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
          REWRITE_TAC[ISUM_SING]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. dest_frag (frag_extend (frag_of o (pm:(D->bool)->(B->bool))) dd) a -
          dest_frag (frag_extend (frag_of o pm) d') a =
          dest_frag (frag_extend (frag_of o pm) (frag_sub dd d')) a`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[FRAG_EXTEND_SUB; DEST_FRAG_SUB]; ALL_TAC] THEN
    REWRITE_TAC[r28_pf] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPEC `\x:int. (&n:int) divides x`
      ISUM_CLOSED))
    THEN REWRITE_TAC[INTEGER_RULE `!d:int. d divides &0`;
      INTEGER_RULE `!d a b:int. d divides a /\ d divides b ==> d divides (a +
        b)`;
      IN_ELIM_THM; frag_support; DEST_FRAG_SUB] THEN
    X_GEN_TAC `a:D->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `~(dest_frag dd (a:D->bool) - dest_frag d' a = (&0:int))` THEN
    INT_ARITH_TAC) in
  let r28_kbeq = CONJUNCT1(funpow 4 CONJUNCT2 (MATCH_MP r28_kb
    (ASSUME `field_extension (k:A ring,l:B ring) (h:A->B)`))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
                         CURVE_BASE_CHANGE_CONSTANT_REDUCTION_EXISTS) THEN
        ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
          EXISTS_TAC `x':D` THEN ASM_REWRITE_TAC[]];
         ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `oo:D->bool`
          (X_CHOOSE_THEN `rho:D->B` STRIP_ASSUME_TAC))) THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                       `oo:D->bool`; `rho:D->B`; `x:B`] r28_pm2) THEN
        ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
          EXISTS_TAC `x':D` THEN ASM_REWRITE_TAC[]];
         ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `pm:(D->bool)->(B->bool)` STRIP_ASSUME_TAC))
          THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h':C->D`; `i:A->C`; `oo:D->bool`; `rho:D->B`;
                       `x':D`; `n:num`; `d':(D->bool)frag`; `u:D`]
                      r28_u1) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `u1:D`
          (X_CHOOSE_THEN `dd:(D->bool)frag` STRIP_ASSUME_TAC))) THEN
  (EXISTS_TAC `(rho:D->B) u1` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [SUBGOAL_THEN `(oo:D->bool) subring_of l'` ASSUME_TAC THENL
     [UNDISCH_TAC `valuation_subring (l':D ring) oo` THEN
      SIMP_TAC[valuation_subring]; ALL_TAC] THEN
     MP_TAC(ISPECL [`subring_generated (l':D ring) oo`; `l:B ring`;
                    `rho:D->B`; `u1:D`] RING_HOMOMORPHISM_IN_CARRIER) THEN
     ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
     ALL_TAC]) THEN
  (MP_TAC(ISPECL [`{w:D->bool | curve_place (k':C ring,l':D ring) (h':C->D)
                                      w}`;
                       `{v:B->bool | curve_place (k:A ring,l:B ring) (h:A->B)
                         v}`;
                       `pm:(D->bool)->(B->bool)`; `n:num`;
                       `dd:(D->bool)frag`; `d':(D->bool)frag`;
                       `d:(B->bool)frag`] r28_dv) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `dest_frag (dd:(D->bool)frag) w = curve_ord l' w (u1:D)`
        SUBST1_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC];
     DISCH_TAC THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
     SUBGOAL_THEN
      `curve_ord (l:B ring) v ((rho:D->B) u1) =
       dest_frag (frag_extend (frag_of o (pm:(D->bool)->(B->bool))) dd) v`
      SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
       THEN
      FIRST [REWRITE_TAC[r28_kbeq] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             REWRITE_TAC[GSYM r28_kbeq] THEN ASM_REWRITE_TAC[] THEN NO_TAC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]) THEN
  (SUBGOAL_THEN
    `!w v. curve_place (k':C ring,l':D ring) (h':C->D) w /\
           curve_place (k:A ring,l:B ring) (h:A->B) v /\
           {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v
           ==> (pm:(D->bool)->(B->bool)) w = v`
    ASSUME_TAC THENL
    [REPEAT GEN_TAC THEN STRIP_TAC THEN
     FIRST_ASSUM(fun th ->
       if is_conj(rand(snd(dest_forall(concl th))))
       then MP_TAC(SPEC `w:D->bool` th) else NO_TAC) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
     MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `rho:D->B`; `oo:D->bool`;
       `{c:C | c IN ring_carrier k' /\ (h':C->D) c IN oo}`;
       `pm:(D->bool)->(B->bool)`; `x:B`; `v:B->bool`; `w:D->bool`] r28_r7) THEN
     ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
     CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
     X_GEN_TAC `c:A` THEN DISCH_TAC THEN
     SUBGOAL_THEN `(h':C->D)((i:A->C) c) = (j:B->D)(h(c:A))` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
     REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `c:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]];
     ALL_TAC]) THEN
  (X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
      CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED_CHAR0) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `x':D` THEN ASM_REWRITE_TAC[]];
     ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:D->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:D->bool` THEN
    SUBGOAL_THEN `(pm:(D->bool)->(B->bool)) w = v` ASSUME_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `w':D->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
  (SUBGOAL_THEN
      `?v':B->bool. curve_place (k:A ring,l:B ring) (h:A->B) v' /\
                    {y | y IN ring_carrier l /\ (j:B->D) y IN w'} = v'`
      STRIP_ASSUME_TAC THENL
    [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
     UNDISCH_TAC `~(dest_frag (d':(D->bool)frag) w' = &0)` THEN
     REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `v'':B->bool` THEN REPEAT DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
     EXISTS_TAC `v'':B->bool` THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
    SUBGOAL_THEN `(pm:(D->bool)->(B->bool)) w' = v'` MP_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)));;
