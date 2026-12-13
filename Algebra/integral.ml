(* ========================================================================= *)
(* Integral dependence (Atiyah-Macdonald, chapter 5) for an r-algebra given  *)
(* by a ring homomorphism h: r -> s, on top of ANT/integral.ml, which has    *)
(* integral_element (the integral closure of r in s along h is the set       *)
(* {x | integral_element (r,s) h x}), the determinant trick in ring_span     *)
(* form, closure under the ring operations, transitivity and integrally      *)
(* closed domains. Here: the finiteness conditions of A-M 5.1 in terms of    *)
(* modules, from the Cayley-Hamilton theorem for modules; integral           *)
(* extensions; quotients and localizations; integrality over an ideal, the   *)
(* minimal polynomial over an integrally closed domain and going down (A-M   *)
(* 5.14-5.16).                                                               *)
(* ========================================================================= *)

needs "Library/linear_algebra.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/integral.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;

(* ------------------------------------------------------------------------- *)
(* Integral elements, from ANT/integral.ml: integral_element (r,s) h x       *)
(* means that x is a root of a monic polynomial over r mapped into s by      *)
(* h. The form produced by Cayley-Hamilton: sum_{i=0..n} h(c i) x^i = 0      *)
(* with leading coefficient c n = 1.                                         *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_ALT = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h
        ==> (integral_element (r,s) h x <=>
             x IN ring_carrier s /\
             ?n c. (!i. c i IN ring_carrier r) /\ c n = ring_1 r /\
                   ring_sum s (0..n)
                    (\i. ring_mul s (h(c i)) (ring_pow s x i)) = ring_0 s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_element] THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier s` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`poly_deg r (p:(1->num)->A)`; `\i. coeff i (p:(1->num)->A)`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[monic]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
      ASM_MESON_TAC[IN_POLY_RING_CARRIER];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(\v:1. x):1->B`;
                     `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `\m:1->num. if m one <= n then (c:num->A)(m one) else ring_0 r` THEN
    ABBREV_TAC
     `p = \m:1->num. if m one <= n then (c:num->A)(m one) else ring_0 r` THEN
    SUBGOAL_THEN
     `!d. coeff d (p:(1->num)->A) = if d <= n then c d else ring_0 r`
    ASSUME_TAC THENL [EXPAND_TAC "p" THEN REWRITE_TAC[coeff]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_powerseries r (p:(1->num)->A)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_POWERSERIES_COEFF] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_polynomial r (p:(1->num)->A)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_COEFF_BOUND THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    ASM_CASES_TAC `ring_1 r:A = ring_0 r` THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MONIC_IN_TRIVIAL_RING THEN
        ASM_REWRITE_TAC[TRIVIAL_RING_10];
        SUBGOAL_THEN `trivial_ring(s:B ring)` MP_TAC THENL
         [REWRITE_TAC[TRIVIAL_RING_10] THEN
          ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
          REWRITE_TAC[trivial_ring] THEN
          MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                         `p:(1->num)->A`; `(\v:1. x):1->B`] POLY_EXTEND) THEN
          SET_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg r (p:(1->num)->A) = n` ASSUME_TAC THENL
     [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN ASM_REWRITE_TAC[LE_REFL] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[monic; LE_REFL] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(\v:1. x):1->B`;
                   `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
    ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum s (0..n) (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s x i))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality is preserved by a commutative square of homomorphisms: if     *)
(* h': r' -> s', f: r -> r' and g: s -> s' satisfy h' o f = g o h on r,      *)
(* then g maps elements integral over r to elements integral over r'.        *)
(* This covers quotients, localizations, compositions and subrings. In       *)
(* particular x is integral over any subring containing the image, by        *)
(* the inclusion I (INTEGRAL_ELEMENT_OVER_SUBRING, ANT/integral.ml).         *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN = prove
 (`!r s r' s' (h:A->B) (h':C->D) f g x.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r',s') h' /\
        ring_homomorphism(r,r') f /\ ring_homomorphism(s,s') g /\
        (!a. a IN ring_carrier r ==> h'(f a) = g(h a)) /\
        integral_element (r,s) h x
        ==> integral_element (r',s') h' (g x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_homomorphism] o check (fun th ->
      rand(concl th) = t)))
   [`h:A->B`; `f:A->C`; `g:B->D`] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `(f:A->C) o (c:num->A)`] THEN
  ASM_SIMP_TAC[o_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(g:B->D) (ring_sum s (0..n)
               (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s x i)))` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]] THEN
  MP_TAC(ISPECL
   [`\i. ring_mul s ((h:A->B)((c:num->A) i)) (ring_pow s x i)`; `0..n`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism(s,s') (g:B->D)`))) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`s:B ring`; `s':D ring`; `g:B->D`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`s:B ring`; `s':D ring`; `g:B->D`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_POW]);;

let INTEGRAL_ELEMENT_SUM = prove
 (`!r s (h:A->B) (f:K->B) k.
        ring_homomorphism(r,s) h /\
        (!i. i IN k ==> integral_element (r,s) h (f i))
        ==> integral_element (r,s) h (ring_sum s k f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_CLOSED THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_0; INTEGRAL_ELEMENT_ADD]);;

let INTEGRAL_ELEMENT_PRODUCT = prove
 (`!r s (h:A->B) (f:K->B) k.
        ring_homomorphism(r,s) h /\
        (!i. i IN k ==> integral_element (r,s) h (f i))
        ==> integral_element (r,s) h (ring_product s k f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PRODUCT_CLOSED THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_1; INTEGRAL_ELEMENT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The integral closure {x | integral_element (r,s) h x} (ANT/integral.ml);  *)
(* Atiyah-Macdonald 5.5 in the form that the integral closure of r in s is   *)
(* its own integral closure in s.                                            *)
(* ------------------------------------------------------------------------- *)

let IN_INTEGRAL_CLOSURE = prove
 (`!r s (h:A->B) x.
        x IN {x | integral_element (r,s) h x} <=> integral_element (r,s) h x`,
  REWRITE_TAC[IN_ELIM_THM]);;

let INTEGRAL_CLOSURE_SUBSET = prove
 (`!r s (h:A->B). {x | integral_element (r,s) h x} SUBSET ring_carrier s`,
  REWRITE_TAC[SUBSET; IN_INTEGRAL_CLOSURE; INTEGRAL_ELEMENT_IN_CARRIER]);;

let INTEGRAL_CLOSURE_INTEGRAL_CLOSURE = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> {y | integral_element
             (subring_generated s ({x | integral_element (r,s) h x}),s) I y} =
            {x | integral_element (r,s) h x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated s ({x | integral_element (r,s) (h:A->B) x}),s) I`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_HOMOMORPHISM_I; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INTEGRAL_CLOSURE] THEN X_GEN_TAC `x:B` THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:B`]
      INTEGRAL_CLOSURE_IDEMPOT) THEN
    ASM_REWRITE_TAC[IN_INTEGRAL_CLOSURE];
    DISCH_TAC THEN
    SUBGOAL_THEN `x = I(x:B)` SUBST1_TAC THENL
     [REWRITE_TAC[I_THM]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; INTEGRAL_CLOSURE_SUBRING;
                 IN_INTEGRAL_CLOSURE]]);;

(* ------------------------------------------------------------------------- *)
(* Integral extensions: h: r -> s is integral if every element of s is       *)
(* integral over r. They compose (Atiyah-Macdonald 5.4).                     *)
(* ------------------------------------------------------------------------- *)

let integral_extension = new_definition
 `integral_extension (r,s) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        !x. x IN ring_carrier s ==> integral_element (r,s) h x`;;

let INTEGRAL_EXTENSION_IMP_HOMOMORPHISM = prove
 (`!r s (h:A->B). integral_extension (r,s) h ==> ring_homomorphism(r,s) h`,
  SIMP_TAC[integral_extension]);;

let INTEGRAL_EXTENSION_EQ_INTEGRAL_CLOSURE = prove
 (`!r s (h:A->B).
        integral_extension (r,s) h <=>
        ring_homomorphism(r,s) h /\ {x | integral_element (r,s) h x} =
          ring_carrier s`,
  REWRITE_TAC[integral_extension; GSYM SUBSET_ANTISYM_EQ;
              INTEGRAL_CLOSURE_SUBSET; SUBSET; IN_INTEGRAL_CLOSURE]);;

let INTEGRAL_EXTENSION_TRANS = prove
 (`!r s t (h:A->B) (g:B->C).
        integral_extension (r,s) h /\ integral_extension (s,t) g
        ==> integral_extension (r,t) (g o h)`,
  REWRITE_TAC[integral_extension] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    MATCH_MP_TAC INTEGRAL_ELEMENT_TRANS THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras (algebras.ml): finite_algebra (r,s) h means that h is a   *)
(* ring homomorphism and s is finitely generated as an r-module, that is,    *)
(* the r-span of a finite set. For the subring generated by t, the           *)
(* homomorphism condition says that the image of r lies in it. A product of  *)
(* finitely many finite algebras is finite (FINITE_ALGEBRA_PRODUCT_RING).    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_RING_SPAN = prove
 (`!r s (h:A->B).
        finite_algebra (r,s) h <=>
        ring_homomorphism(r,s) h /\
        ?b. FINITE b /\ b SUBSET ring_carrier s /\
            ring_span (r,s) h b = ring_carrier s`,
  REWRITE_TAC[finite_algebra] THEN
  MESON_TAC[FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN]);;

let FINITE_ALGEBRA_SUBRING_GENERATED = prove
 (`!r s (h:A->B) t.
        finite_algebra (r,subring_generated s t) h <=>
        ring_homomorphism(r,s) h /\
        IMAGE h (ring_carrier r) SUBSET ring_carrier(subring_generated s t) /\
        finitely_generated_module r
         (algebra_module (r,subring_generated s t) h)`,
  REWRITE_TAC[finite_algebra; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
              CONJ_ASSOC]);;

let FINITE_ALGEBRA_PRODUCT_RING = prove
 (`!k s (a:K->B ring) (h:K->A->B).
        FINITE s /\ (!i. i IN s ==> finite_algebra (k,a i) (h i))
        ==> finite_algebra (k,product_ring s a)
                           (\c. RESTRICTION s (\i. h i c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i IN s ==> ring_homomorphism (k,(a:K->B ring) i) ((h:K->A->B) i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. i IN s /\ c IN ring_carrier k
          ==> (h:K->A->B) i c IN ring_carrier((a:K->B ring) i)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. !i. i IN s
            ==> FINITE(b i) /\ b i SUBSET ring_carrier((a:K->B ring) i) /\
                ring_span (k,a i) ((h:K->A->B) i) (b i) = ring_carrier(a i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "finite_algebra"))
          (concl th))) THEN
    ASM_SIMP_TAC[finite_algebra; FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,product_ring s a)
      (\c:A. RESTRICTION s (\i:K. (h:K->A->B) i c))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[finite_algebra; FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN] THEN
  ABBREV_TAC
   `e = \i (z:B). RESTRICTION s
                   (\j:K. if j = i then z else ring_0((a:K->B ring) j))` THEN
  SUBGOAL_THEN
   `!i z. i IN s /\ z IN ring_carrier((a:K->B ring) i)
          ==> (e:K->B->K->B) i z IN ring_carrier(product_ring s a)`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC `B = UNIONS (IMAGE (\i. IMAGE ((e:K->B->K->B) i) (b i)) s)` THEN
  EXISTS_TAC `B:(K->B)->bool` THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "B" THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    EXPAND_TAC "B" THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE; SUBSET] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  SUBGOAL_THEN
   `!i z. i IN s /\ z IN ring_carrier((a:K->B ring) i)
          ==> (e:K->B->K->B) i z IN
              ring_span (k,product_ring s a)
                        (\c. RESTRICTION s (\i. (h:K->A->B) i c)) B`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN s` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!z. z IN ring_span (k,(a:K->B ring) i) ((h:K->A->B) i) (b i)
          ==> (e:K->B->K->B) i z IN
              ring_span (k,product_ring s a)
                        (\c. RESTRICTION s (\i. h i c)) B`
    MP_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ring_span"))
            (concl th))) THEN
      ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC ring_span_INDUCT THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(e:K->B->K->B) i (ring_0 (a i)) = ring_0(product_ring s a)`
      SUBST1_TAC THENL
       [EXPAND_TAC "e" THEN REWRITE_TAC[PRODUCT_RING] THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_SPAN_0]];
      X_GEN_TAC `z:B` THEN STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_INC THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "B" THEN
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
      EXISTS_TAC `i:K` THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(e:K->B->K->B) i (ring_add (a i) x y) =
        ring_add (product_ring s a) (e i x) (e i y)`
      SUBST1_TAC THENL
       [EXPAND_TAC "e" THEN REWRITE_TAC[PRODUCT_RING] THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
        MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(e:K->B->K->B) i (ring_mul (a i) (h i c) x) =
        ring_mul (product_ring s a) (RESTRICTION s (\j. (h:K->A->B) j c))
                 (e i x)`
      SUBST1_TAC THENL
       [EXPAND_TAC "e" THEN REWRITE_TAC[PRODUCT_RING] THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`\c:A. RESTRICTION s (\i:K. (h:K->A->B) i c)`; `k:A ring`;
        `product_ring s (a:K->B ring)`; `B:(K->B)->bool`; `c:A`;
        `(e:K->B->K->B) i x`] RING_SPAN_MUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:K->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i IN s ==> (y:K->B) i IN ring_carrier(a i)` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:K->B) IN ring_carrier(product_ring s a)` THEN
    SIMP_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y = ring_sum (product_ring s a) s (\i. (e:K->B->K->B) i (y i))`
  SUBST1_TAC THENL
   [ALL_TAC; MATCH_MP_TAC RING_SPAN_SUM THEN ASM_SIMP_TAC[]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC [`s:K->bool`; `\i. ring_carrier((a:K->B ring) i)`] THEN
  REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(y:K->B) IN ring_carrier(product_ring s a)` THEN
    REWRITE_TAC[PRODUCT_RING];
    REWRITE_TAC[RING_SUM];
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]] THEN
  EXPAND_TAC "e" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum ((a:K->B ring) j) s
             (\i. if i = j then (y:K->B) j else ring_0 (a j))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_DELTA];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_SMT_TAC[]]);;

(* A Nakayama corollary. If f: s -> t is a homomorphism of r-algebras, t is  *)
(* finite over r, a is in the Jacobson radical of r and every element of t   *)
(* is f(y) + a z, then the image of f, an r-submodule, is all of t           *)
(* (FINITE_ALGEBRA_NAKAYAMA_SURJECTIVE, by MODULE_NAKAYAMA_JACOBSON).        *)
let FINITE_ALGEBRA_NAKAYAMA_SURJECTIVE = prove
 (`!(r:A ring) (s:B ring) (t:C ring) i j f a.
        ring_homomorphism(r,s) i /\ finite_algebra(r,t) j /\
        ring_homomorphism(s,t) f /\
        (!x. x IN ring_carrier r ==> f(i x) = j x) /\
        a IN jacobson_radical r /\
        (!x. x IN ring_carrier t
             ==> ?y z. y IN ring_carrier s /\ z IN ring_carrier t /\
                       x = ring_add t (f y) (ring_mul t (j a) z))
        ==> IMAGE f (ring_carrier s) = ring_carrier t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[JACOBSON_RADICAL_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
   check (fun th -> concl th = `ring_homomorphism(r:A ring,t:C ring) j`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
   check (fun th -> concl th = `ring_homomorphism(s:B ring,t:C ring) f`)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_additive_group(t:C ring)`;
    `\a x. ring_mul t ((j:A->C) a) x`; `ring_carrier(t:C ring)`;
    `IMAGE (f:B->C) (ring_carrier s)`; `a:A`] MODULE_NAKAYAMA_JACOBSON) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `j:A->C`]
      MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `ring_additive_group(t:C ring)` CARRIER_SUBGROUP_OF) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      ASM_SIMP_TAC[RING_MUL]];
    REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; SUBSET] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_0 s:B` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXISTS_TAC `ring_neg s y:B` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_NEG];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN X_GEN_TAC `y':B` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_add s y y':B` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_ADD];
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_mul s ((i:A->B) b) y` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    MP_TAC(ASSUME `finite_algebra(r:A ring,t:C ring) j`) THEN
    REWRITE_TAC[finite_algebra; algebra_module] THEN
    MP_TAC(ISPEC `ring_additive_group(t:C ring)`
      SUBGROUP_GENERATED_GROUP_CARRIER) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:C`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`(f:B->C) y`; `z:C`] THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The determinant trick (Atiyah-Macdonald 5.1, (iv) implies (i), in the     *)
(* general form): if an s-module M is faithful and finitely generated as an  *)
(* r-module, by restriction of scalars along h, then every element of s is   *)
(* integral over r. Cayley-Hamilton for the action of x on M gives a monic   *)
(* polynomial over r whose value at x annihilates M. With M = s: a finite    *)
(* r-algebra is integral over r.                                             *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_FAITHFUL_MODULE = prove
 (`!r s (h:A->B) G (e:B->C->C).
        ring_homomorphism(r,s) h /\ module s (G,e) /\
        module_annihilator s (G,e) = {ring_0 s} /\
        finitely_generated_module r (G,\a. e (h a))
        ==> integral_extension (r,s) h`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[integral_extension] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finitely_generated_module]) THEN
  SUBGOAL_THEN `module r (G:C group,(\a:A. (e:B->C->C) (h a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:C group`; `\a:A. (e:B->C->C) ((h:A->B) a)`;
                 `(e:B->C->C) x`; `b:C->bool`] MODULE_CAYLEY_HAMILTON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC)] THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_ALT] THEN
  MAP_EVERY EXISTS_TAC [`CARD(b:C->bool)`; `c:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum s (0..CARD(b:C->bool))
     (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s x i)) IN
    module_annihilator s (G:C group,e)`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
  REWRITE_TAC[module_annihilator; IN_ELIM_THM; RING_SUM] THEN
  X_GEN_TAC `m:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`; `0..CARD(b:C->bool)`;
                 `\i. ring_mul s ((h:A->B)((c:num->A) i)) (ring_pow s x i)`;
                 `m:C`] MODULE_RING_SUM_SMUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:B ring`; `G:C group`; `e:B->C->C`; `x:B`; `m:C`]
    MODULE_ITER_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_POW; MATCH_MP MODULE_MUL_SMUL
   (ASSUME `module s (G:C group,e:B->C->C)`)]);;

let FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION = prove
 (`!r s (h:A->B). finite_algebra (r,s) h ==> integral_extension (r,s) h`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `ring_additive_group s:B group`; `ring_mul s:B->B->B`]
    INTEGRAL_EXTENSION_FAITHFUL_MODULE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
              REWRITE_RULE[ring_module] MODULE_ANNIHILATOR_RING_MODULE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_module; ETA_AX]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The span computation behind A-M 5.1 and 2.16: if the span S of a          *)
(* finite set b is a subring of s and x is a root of a monic polynomial      *)
(* of degree n with coefficients c i in S, then the products u * x^i with    *)
(* u in b and i < n span the subring generated by x and S. (Compare          *)
(* INTEGRAL_SPAN_ADJOIN in ANT/integral.ml, which gives a finite span        *)
(* stable under x, not the subring itself.)                                  *)
(* ------------------------------------------------------------------------- *)

let RING_SPAN_ADJOIN_INTEGRAL = prove
 (`!r s (h:A->B) b x c n.
        ring_homomorphism(r,s) h /\ FINITE b /\ b SUBSET ring_carrier s /\
        x IN ring_carrier s /\ ring_1 s IN ring_span (r,s) h b /\
        (!y z. y IN ring_span (r,s) h b /\ z IN ring_span (r,s) h b
               ==> ring_mul s y z IN ring_span (r,s) h b) /\
        (!i. c i IN ring_span (r,s) h b) /\ c n = ring_1 s /\
        ring_sum s (0..n) (\i. ring_mul s (c i) (ring_pow s x i)) = ring_0 s
        ==> ring_span (r,s) h
             {ring_mul s u (ring_pow s x i) | u IN b /\ i < n} =
            ring_carrier(subring_generated s (x INSERT ring_span (r,s) h b))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `b' = {ring_mul s u (ring_pow s x i) | (u:B) IN b /\ i < n}` THEN
  MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `b:B->bool`]
    RING_SPAN_SUBSET) THEN
  MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `b':B->bool`]
    RING_SPAN_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!u. u IN b ==> u IN ring_span (r,s) (h:A->B) b`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_SPAN_SUPERSET; SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `trivial_ring(s:B ring)` MP_TAC THENL
     [REWRITE_TAC[TRIVIAL_RING_10] THEN UNDISCH_TAC
       `ring_sum (s:B ring) (0..0) (\i. ring_mul s (c i) (ring_pow s x i)) =
        ring_0 s` THEN
      ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW; ring_pow;
                   RING_MUL_LID; RING_1];
      REWRITE_TAC[trivial_ring] THEN DISCH_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    MP_TAC(ISPECL [`s:B ring`; `x INSERT ring_span (r,s) (h:A->B) b`]
      RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
    MP_TAC(ISPECL [`s:B ring`; `x INSERT ring_span (r,s) (h:A->B) b`]
      RING_0_IN_SUBRING_GENERATED) THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `b':B->bool`]
      RING_SPAN_0) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (s:B ring) x n =
    ring_neg s
     (ring_sum s (0..n-1) (\i. ring_mul s (c i) (ring_pow s x i)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sum (s:B ring) (0..n) (\i. ring_mul s (c i) (ring_pow s x i)) =
      ring_0 s` THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_RIGHT; LE_0; LE_1; RING_MUL; RING_POW;
                 RING_MUL_LID] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (s:B ring) a b = ring_0 s ==> b = ring_neg s a`) THEN
    ASM_SIMP_TAC[RING_SUM; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z i. z IN ring_span (r,s) h b /\ i < n
          ==> ring_mul s z (ring_pow s x i) IN ring_span (r,s) (h:A->B) b'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`;
                   `b':B->bool`; `ring_pow s x i:B`] INTEGRAL_SPAN_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW] THEN X_GEN_TAC `u:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_SYM; RING_POW] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
      ASM_SIMP_TAC[RING_MUL_SYM; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_span (r,s) h b'
        ==> ring_mul s x y IN ring_span (r,s) (h:A->B) b'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_SPAN_LMUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `v:B` THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))
     ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul s (x:B) (ring_mul s u (ring_pow s x i)) =
      ring_mul s u (ring_pow s x (SUC i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC(RING_RULE
       `ring_mul (s:B ring) x (ring_mul s u y) =
        ring_mul s u (ring_mul s x y)`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ASM_CASES_TAC `SUC i < n` THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      SUBGOAL_THEN `SUC i = n` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]] THEN
    ASM_SIMP_TAC[RING_MUL_RNEG; RING_SUM; GSYM RING_SUM_LMUL; RING_MUL;
                 RING_POW; FINITE_NUMSEG] THEN
    MATCH_MP_TAC RING_SPAN_NEG THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_SUM THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
      check (can (find_term ((=) `b':B->bool`)) o concl)) THEN
    ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z y. z IN ring_span (r,s) h b /\ y IN ring_span (r,s) h b'
          ==> ring_mul s z y IN ring_span (r,s) (h:A->B) b'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b':B->bool`;
                   `b':B->bool`; `z:B`] INTEGRAL_SPAN_LMUL) THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "b'" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `v:B` THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))
     ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 s IN ring_span (r,s) (h:A->B) b'` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`ring_1 s:B`; `0`] o
      check (can (find_term ((=) `ring_pow s x i:B`)) o concl)) THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_LID; RING_1; LE_1];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(subring_generated s
        (IMAGE (h:A->B) (ring_carrier r) UNION b'))` THEN
    REWRITE_TAC[RING_SPAN_SUBSET_SUBRING_GENERATED] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED; UNION_SUBSET] THEN
    SUBGOAL_THEN
     `!y. y IN ring_span (r,s) h b
          ==> y IN ring_carrier
                (subring_generated s (x INSERT ring_span (r,s) (h:A->B) b))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN ASM_REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `(h:A->B) a = ring_mul s (h a) (ring_1 s)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_RID];
        MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[]];
      EXPAND_TAC "b'" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL_IN_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_POW_IN_SUBRING_GENERATED THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN ASM_REWRITE_TAC[SUBSET]];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b':B->bool`;
                   `x INSERT ring_span (r,s) (h:A->B) b`]
      RING_SPAN_MUL_SUBRING_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT] THEN ASM_SMT_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`z:B`; `ring_1 s:B`])] THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `(z:B) IN t ==> t SUBSET u ==> z IN u`)) THEN
      MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET]
        RING_CARRIER_SUBRING_GENERATED_SUBSET)) THEN
      SIMP_TAC[RING_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* Adjoining to a subring that is a finite r-algebra an element integral     *)
(* over it gives a finite r-algebra again; so integral elements              *)
(* x_1, ..., x_n generate, with the image of r, a subring that is a finite   *)
(* r-algebra (Atiyah-Macdonald 5.2). And s is finite over r iff it is        *)
(* integral over r and of finite type.                                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_ADJOIN_INTEGRAL = prove
 (`!r s (h:A->B) t x.
        finite_algebra (r,subring_generated s t) h /\
        integral_element (subring_generated s t,s) I x
        ==> finite_algebra (r,subring_generated s (x INSERT t)) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ALGEBRA_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) SUBSET
    ring_carrier(subring_generated s (x INSERT t))`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS `ring_carrier(subring_generated s t):B->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_MONO THEN SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `t:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x INSERT t:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subring_generated s t:B ring`; `s:B ring`; `I:B->B`; `x:B`]
    INTEGRAL_ELEMENT_ALT) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
               I_THM; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->B` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `{ring_mul s u (ring_pow s x i) | (u:B) IN b /\ i < n}` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\u i. ring_mul s u (ring_pow s x i):B`; `b:B->bool`;
                   `\u:B. {i:num | i < n}`] FINITE_PRODUCT_DEPENDENT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_POW] THEN ASM_SMT_TAC[SUBSET];
    SUBGOAL_THEN
     `subring_generated s ((x:B) INSERT t) =
      subring_generated s (x INSERT ring_span (r,s) (h:A->B) b)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[SUBRING_GENERATED_INSERT];
      MATCH_MP_TAC RING_SPAN_ADJOIN_INTEGRAL THEN EXISTS_TAC `c:num->B` THEN
      ASM_REWRITE_TAC[RING_1_IN_SUBRING_GENERATED;
                      RING_MUL_IN_SUBRING_GENERATED]]]);;

let FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL = prove
 (`!r s (h:A->B) k.
        ring_homomorphism(r,s) h /\ FINITE k /\
        (!x. x IN k ==> integral_element (r,s) h x)
        ==> finite_algebra
             (r,subring_generated s (k UNION IMAGE h (ring_carrier r))) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  DISCH_TAC THEN SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_EMPTY; FINITE_ALGEBRA_SUBRING_GENERATED] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `IMAGE (h:A->B) (ring_carrier r)`]
      FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_SUBSET_CARRIER_SUBSET] THEN
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `{ring_1 s:B}` THEN
    ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; RING_1; RING_SPAN_SING] THEN
    SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier r) subring_of s`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_MESON_TAC[RING_MUL_RID];
    MAP_EVERY X_GEN_TAC [`x:B`; `k:B->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[SET_RULE
     `((x:B) INSERT k) UNION t = x INSERT (k UNION t)`] THEN
    SUBGOAL_THEN
     `IMAGE (h:A->B) (ring_carrier r) SUBSET
      ring_carrier(subring_generated s (k UNION IMAGE h (ring_carrier r)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_CARRIER_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_ALGEBRA_ADJOIN_INTEGRAL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN
    EXISTS_TAC `r:A ring` THEN EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[]]);;

let FINITE_ALGEBRA_EQ_INTEGRAL_FINITE_TYPE = prove
 (`!r s (h:A->B).
        finite_algebra (r,s) h <=>
        integral_extension (r,s) h /\ finite_type_algebra (r,s) h`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION;
             FINITE_IMP_FINITE_TYPE_ALGEBRA];
    REWRITE_TAC[finite_type_algebra] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k:B->bool` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `k:B->bool`]
      FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
    ONCE_REWRITE_TAC[UNION_COMM] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[integral_extension]) THEN
    ASM_MESON_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.1, (iii) implies (i): an element of a subring that is  *)
(* a finite r-algebra is integral over r; and (iv) implies (i), for a module *)
(* of any type.                                                              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_FINITE_ALGEBRA_SUBRING = prove
 (`!r s (h:A->B) t x.
        finite_algebra (r,subring_generated s t) h /\
        x IN ring_carrier(subring_generated s t)
        ==> integral_element (r,s) h x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_ALGEBRA_SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated s t) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `ring_carrier(subring_generated s t):B->bool`; `x:B`]
    INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated s t:B ring`; `h:A->B`]
    FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  ASM_SIMP_TAC[integral_extension; finite_algebra]);;

let INTEGRAL_ELEMENT_FAITHFUL_MODULE = prove
 (`!r s (h:A->B) x G (e:B->C->C).
        ring_homomorphism(r,s) h /\ x IN ring_carrier s /\
        module (subring_generated s (x INSERT IMAGE h (ring_carrier r)))
               (G,e) /\
        module_annihilator
          (subring_generated s (x INSERT IMAGE h (ring_carrier r))) (G,e) =
        {ring_0 s} /\
        finitely_generated_module r (G,\a. e (h a))
        ==> integral_element (r,s) h x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = (x:B) INSERT IMAGE (h:A->B) (ring_carrier r)` THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier(subring_generated s t) /\
    IMAGE (h:A->B) (ring_carrier r) SUBSET ring_carrier(subring_generated s t)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INSERT_SUBSET] THEN EXPAND_TAC "t" THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    ASM_SMT_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated s t) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `ring_carrier(subring_generated s t):B->bool`; `x:B`]
    INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated s t:B ring`; `h:A->B`;
                 `G:C group`; `e:B->C->C`]
    INTEGRAL_EXTENSION_FAITHFUL_MODULE) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; integral_extension] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.1: the equivalent conditions for x to be integral over *)
(* r, with r[x] the subring generated by x and the image of r: (ii) r[x] is  *)
(* a finite r-algebra; (iii) x lies in a subring that is a finite r-algebra; *)
(* (iv) there is a faithful r[x]-module finitely generated as an r-module.   *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h /\ x IN ring_carrier s
        ==> (integral_element (r,s) h x <=>
             finite_algebra
              (r,subring_generated s (x INSERT IMAGE h (ring_carrier r))) h)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `{x:B}`]
      FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[SET_RULE `{x:B} UNION t = x INSERT t`];
    MATCH_MP_TAC INTEGRAL_ELEMENT_FINITE_ALGEBRA_SUBRING THEN
    EXISTS_TAC `(x:B) INSERT IMAGE (h:A->B) (ring_carrier r)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_INSERT; INSERT_SUBSET] THEN
    ASM_SMT_TAC[ring_homomorphism]]);;

let INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA_SUBRING = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h
        ==> (integral_element (r,s) h x <=>
             ?t. t subring_of s /\ x IN t /\
                 finite_algebra (r,subring_generated s t) h)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
    EXISTS_TAC
     `ring_carrier(subring_generated s
        ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r)))` THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED;
                SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA;
                  SUBRING_GENERATED_INC; INSERT_SUBSET; ring_homomorphism;
                  IN_INSERT];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `t:B->bool` THEN
    STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FINITE_ALGEBRA_SUBRING THEN
    EXISTS_TAC `t:B->bool` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]]);;

let INTEGRAL_ELEMENT_EQ_FAITHFUL_MODULE = prove
 (`!r s (h:A->B) x.
        ring_homomorphism(r,s) h /\ x IN ring_carrier s
        ==> (integral_element (r,s) h x <=>
             ?G (e:B->B->B).
                module
                  (subring_generated s (x INSERT IMAGE h (ring_carrier r)))
                  (G,e) /\
                module_annihilator
                  (subring_generated s (x INSERT IMAGE h (ring_carrier r)))
                  (G,e) = {ring_0 s} /\
                finitely_generated_module r (G,\a. e (h a)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_ELEMENT_EQ_FINITE_ALGEBRA; finite_algebra] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group
        (subring_generated s ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r)))`;
      `ring_mul s:B->B->B`] THEN
    MP_TAC(ISPEC
     `subring_generated s ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r))`
     MODULE_RING_MODULE) THEN
    MP_TAC(ISPEC
     `subring_generated s ((x:B) INSERT IMAGE (h:A->B) (ring_carrier r))`
     MODULE_ANNIHILATOR_RING_MODULE) THEN
    RULE_ASSUM_TAC(REWRITE_RULE
     [algebra_module; ETA_AX; CONJUNCT2 SUBRING_GENERATED]) THEN
    REWRITE_TAC[ring_module; CONJUNCT2 SUBRING_GENERATED] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`G:B group`; `e:B->B->B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:C`] INTEGRAL_ELEMENT_FAITHFUL_MODULE) THEN
    MAP_EVERY EXISTS_TAC [`G:B group`; `e:B->B->B`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.6: integrality passes to quotients and to              *)
(* localizations. (i) If s is integral over r, then s/j is integral over     *)
(* r/i by any homomorphism g compatible with h; one exists when h maps i     *)
(* into j (QUOTIENT_RING_HOMOMORPHISM_EXISTS), e.g. for the contraction      *)
(* i of j. (ii) For a multiplicative system m of r, the localization of s    *)
(* at h(m) is integral over the localization of r at m.                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_QUOTIENT_RING = prove
 (`!r s (h:A->B) i j g.
        integral_extension (r,s) h /\ ring_ideal r i /\ ring_ideal s j /\
        ring_homomorphism(quotient_ring r i,quotient_ring s j) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_coset r i a) = ring_coset s j (h a))
        ==> integral_extension (quotient_ring r i,quotient_ring s j) g`,
  REWRITE_TAC[integral_extension] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `x IN ring_carrier(quotient_ring s (j:B->bool))` THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `s:B ring`; `h:A->B`; `ring_coset r (i:A->bool)`] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]);;

let INTEGRAL_EXTENSION_LOCALIZATION = prove
 (`!r s (h:A->B) m g.
        integral_extension (r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a))
        ==> integral_extension (ring_localization r m,
                                ring_localization s (IMAGE h m)) g`,
  REWRITE_TAC[integral_extension] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  UNDISCH_TAC `x IN ring_carrier(ring_localization s (IMAGE (h:A->B) m))` THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; IN_ELIM_THM;
               LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:B`; `u:B`] THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC))
   SUBST1_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; FUN_IN_IMAGE; ring_div] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
   (ASSUME `(t:A) IN ring_carrier r`))]) THEN
  MP_TAC(ISPECL [`ring_localization r (m:A->bool)`;
                 `ring_localization s (IMAGE (h:A->B) m)`;
                 `g:(A#A->bool)->(B#B->bool)`] RING_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_fractionate r m (t:A)`) THEN
  ASM_SIMP_TAC[RING_UNIT_FRACTIONATE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `s:B ring`; `h:A->B`; `ring_fractionate r (m:A->bool)`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_SIMP_TAC[RING_INV; RING_FRACTIONATE_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* In a domain s, a nonzero element y integral over r divides a nonzero      *)
(* element of the image of r: peel off the constant terms of a monic         *)
(* relation until one is nonzero (induction on the degree).                  *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_DIVIDES_IMAGE = prove
 (`!r s (h:A->B) y.
        integral_domain s /\ ring_homomorphism(r,s) h /\
        integral_element (r,s) h y /\ ~(y = ring_0 s)
        ==> ?a. a IN ring_carrier r /\ ~(h a = ring_0 s) /\
                ring_divides s y (h a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  UNDISCH_TAC `integral_element (r,s) (h:A->B) y` THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_ALT; LEFT_IMP_EXISTS_THM] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ring_sum s (0..0) (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s y i)) =
      ring_0 s` THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW; ring_pow;
                 RING_MUL_RID; RING_1; MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(r,s) (h:A->B)`)] THEN
    ASM_MESON_TAC[integral_domain];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
  ABBREV_TAC
   `w = ring_sum s (0..n)
          (\i. ring_mul s ((h:A->B)(c(i + 1))) (ring_pow s y i))` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sum s (0..SUC n)
       (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s y i)) = ring_0 s` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    GEN_REWRITE_TAC RAND_CONV
     [MATCH_MP RING_SUM_CLAUSES_LEFT (SPEC `SUC n` LE_0)] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    REWRITE_TAC[ADD1; RING_SUM_OFFSET] THEN
    BINOP_TAC THENL
     [ASM_SIMP_TAC[ring_pow; RING_MUL_RID]; EXPAND_TAC "w"] THEN
    MP_TAC(ISPECL [`s:B ring`;
                   `\i. ring_mul s ((h:A->B)(c(i + 1))) (ring_pow s y i)`;
                   `y:B`; `0..n`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (s:B ring) a (ring_mul s y z) =
      ring_mul s y (ring_mul s a z)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_CASES_TAC `(h:A->B)(c 0) = ring_0 s` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `\i. (c:num->A)(i + 1)` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[GSYM ADD1] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s` THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    EXPAND_TAC "w" THEN REWRITE_TAC[ADD1];
    EXISTS_TAC `(c:num->A) 0` THEN ASM_REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_neg s w:B` THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    UNDISCH_TAC `ring_add s ((h:A->B)(c 0)) (ring_mul s y w) = ring_0 s` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add (s:B ring) a (ring_mul s y w) = ring_0 s
      ==> a = ring_mul s y (ring_neg s w)`) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If h is injective and the inverse in s of h a is integral over r, then    *)
(* a is a unit of r: multiply a monic relation for 1/(h a) of degree n by    *)
(* (h a)^n. So for an integral extension the units of r are those that       *)
(* become units of s.                                                        *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_INV_UNIT = prove
 (`!r s (h:A->B) a.
        ring_monomorphism(r,s) h /\ a IN ring_carrier r /\
        ring_unit s (h a) /\ integral_element (r,s) h (ring_inv s (h a))
        ==> ring_unit r a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  ABBREV_TAC `z = (h:A->B) a` THEN ABBREV_TAC `y = ring_inv s (z:B)` THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier s /\ (y:B) IN ring_carrier s /\
    ring_mul s y z = ring_1 s`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["y"; "z"] THEN
    ASM_SIMP_TAC[RING_MUL_LINV; RING_INV] THEN
    EXPAND_TAC "z" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `integral_element (r,s) (h:A->B) y` THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_ALT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> ring_pow s z (n - i) =
            ring_mul s (ring_pow s y i) (ring_pow s (z:B) n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `n = (n - i) + (i:num)` (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [th])
    THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[RING_POW_ADD]] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul s (ring_pow s z (n - i))
               (ring_pow s (ring_mul s y (z:B)) i)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID; RING_POW];
      ASM_SIMP_TAC[RING_MUL_POW] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (s:B ring) b (ring_mul s a c) =
        ring_mul s a (ring_mul s b c)`) THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r (0..n) (\i. ring_mul r ((c:num->A) i) (ring_pow r a (n - i))) =
    ring_0 r`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REWRITE_TAC[RING_SUM; RING_0] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(r,s) (h:A->B)`)] THEN
    MP_TAC(ISPECL
     [`\i. ring_mul r ((c:num->A) i) (ring_pow r a (n - i))`; `0..n`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(r,s) (h:A->B)`))) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul s (ring_sum s (0..n)
                    (\i. ring_mul s ((h:A->B)(c i)) (ring_pow s y i)))
                 (ring_pow s z n)` THEN
    CONJ_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]] THEN
    ASM_SIMP_TAC[GSYM RING_SUM_RMUL; FINITE_NUMSEG; RING_MUL; RING_POW] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; o_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_POW] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (s:B ring) a (ring_mul s b c) =
      ring_mul s (ring_mul s a b) c`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_MUL; RING_POW; SUB_REFL;
                 ring_pow; RING_MUL_RID; RING_1] THEN
    DISCH_TAC THEN EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_0];
    FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?m. n = SUC m`))] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0; RING_MUL; RING_POW; SUB_REFL;
               ring_pow; RING_MUL_RID; RING_1] THEN
  SUBGOAL_THEN
   `ring_sum r (0..m)
      (\i. ring_mul r ((c:num->A) i) (ring_pow r a (SUC m - i))) =
    ring_mul r a
      (ring_sum r (0..m) (\i. ring_mul r (c i) (ring_pow r a (m - i))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_POW] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i <= m ==> SUC m - i = SUC(m - i)`] THEN
    REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:A ring) c (ring_mul r a p) =
      ring_mul r a (ring_mul r c p)`) THEN
    ASM_SIMP_TAC[RING_POW];
    DISCH_TAC] THEN
  EXISTS_TAC
   `ring_neg r (ring_sum r (0..m)
      (\i. ring_mul r ((c:num->A) i) (ring_pow r a (m - i))))` THEN
  SIMP_TAC[RING_NEG; RING_SUM] THEN
  UNDISCH_TAC
   `ring_add r
     (ring_mul r a
       (ring_sum r (0..m) (\i. ring_mul r ((c:num->A) i)
                                          (ring_pow r a (m - i)))))
     (ring_1 r) = ring_0 r` THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add (r:A ring) (ring_mul r a v) (ring_1 r) = ring_0 r
    ==> ring_mul r a (ring_neg r v) = ring_1 r`) THEN
  ASM_SIMP_TAC[RING_SUM]);;

let INTEGRAL_EXTENSION_UNIT = prove
 (`!r s (h:A->B) a.
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        a IN ring_carrier r
        ==> (ring_unit s (h a) <=> ring_unit r a)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a:A`]
      INTEGRAL_ELEMENT_INV_UNIT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[integral_extension; ring_unit]) THEN
    ASM_MESON_TAC[RING_INV];
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_MESON_TAC[integral_extension]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality of inverses (A-M 5.22): if 1 = sum d_i x^i with all d_i in an *)
(* ideal m of r whose complement consists of units, then 1/x is integral over *)
(* r. That an element x of a field lying in r[1/x] is integral over r is     *)
(* INTEGRAL_ELEMENT_IN_ADJOIN_INV in ANT/integral.ml; Chevalley's extension  *)
(* theorem is in ANT/valuation_ring.ml.                                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_INV_FROM_RELATION = prove
 (`!(k:A ring) r m x n d.
        field k /\ r subring_of k /\ ring_ideal (subring_generated k r) m /\
        (!z. z IN r /\ ~(z IN m) ==> ~(z = ring_0 k) /\ ring_inv k z IN r) /\
        ~(ring_1 k IN m) /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\
        (!i. d i IN m) /\
        ring_sum k (0..n) (\i. ring_mul k (d i) (ring_pow k x i)) = ring_1 k
        ==> integral_element (subring_generated k r,k) I (ring_inv k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `m SUBSET r /\ r SUBSET ring_carrier k /\
    (!a b. a IN r /\ b IN r ==> ring_add k a b IN r) /\
    (!a b. a IN r /\ b IN r ==> ring_mul k a b IN r) /\
    (!a. a IN r ==> ring_neg k a IN r) /\
    (!a b. a IN m /\ b IN m ==> ring_add k a b IN m) /\
    ring_1 k IN r /\ ring_0 k IN (m:A->bool)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_ideal (subring_generated k r) (m:A->bool)` THEN
    UNDISCH_TAC `(r:A->bool) subring_of k` THEN
    SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
             CONJUNCT2 SUBRING_GENERATED] THEN
    SIMP_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (d:num->A) i IN r /\ d i IN ring_carrier k` ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC
     `ring_sum k (0..n) (\i. ring_mul k (d i) (ring_pow k x i)) =
      ring_1 k:A` THEN
    ASM_SIMP_TAC[NUMSEG_SING; RING_SUM_SING; ring_pow; RING_MUL_RID;
                 RING_MUL; RING_1] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` SUBST_ALL_TAC o
    MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?p. n = SUC p`)) THEN
  ABBREV_TAC `u = ring_sub k (ring_1 k) ((d:num->A) 0)` THEN
  SUBGOAL_THEN `(u:A) IN r /\ ~(u IN m)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k:A IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k:A = ring_add k (ring_add k (ring_1 k)
                   (ring_neg k (d 0))) (d 0)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_RULE
       `ring_add r (ring_add r a (ring_neg r b)) b = (a:A)`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:A = ring_0 k) /\ ring_inv k u IN r` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ring_inv k u IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `y = ring_inv k (x:A)` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ring_mul k (ring_pow k (y:A) i) (ring_pow k x i) =
                    ring_1 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_LINV; RING_POW_ONE];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = ring_sum k (0..p)
         (\j. ring_mul k ((d:num->A) (SUC p - j)) (ring_pow k y j))` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k u (ring_pow k y (SUC p)) = (t:A)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow k y (SUC p) =
      ring_sum k (0..SUC p)
       (\j. ring_mul k ((d:num->A) (SUC p - j)) (ring_pow k y j))`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_mul k (ring_pow k y (SUC p))
         (ring_sum k (0..SUC p)
           (\i. ring_mul k ((d:num->A) i) (ring_pow k x i)))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID; RING_POW]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
        `\i. ring_mul k ((d:num->A) i) (ring_pow k x i)`; `0`; `SUC p`]
        RING_SUM_REFLECT) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; LT; SUB_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_pow k (y:A) (SUC p) =
        ring_mul k (ring_pow k y j) (ring_pow k y (SUC p - j))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW; RING_RULE
       `ring_mul k b c = ring_1 k
        ==> ring_mul k (ring_mul k a b) (ring_mul k d c) =
            ring_mul k d (a:A)`];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_pow k y (SUC p) =
      ring_sum k (0..SUC p)
       (\j. ring_mul k ((d:num->A) (SUC p - j)) (ring_pow k y j))` THEN
    REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; SUB_REFL] THEN
    EXPAND_TAC "u" THEN
    MP_TAC(RING_RULE
     `ring_pow k y (SUC p) =
      ring_add k t (ring_mul k ((d:num->A) 0) (ring_pow k y (SUC p)))
      ==> ring_mul k (ring_sub k (ring_1 k) (d 0)) (ring_pow k y (SUC p)) =
          (t:A)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (r:A->bool)`; `k:A ring`; `I:A->A`;
                 `y:A`] INTEGRAL_ELEMENT_EXPLICIT) THEN
  REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION] THEN
  REWRITE_TAC[GSYM I_DEF; I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `SUC p` THEN
  EXISTS_TAC
   `\j. ring_neg k (ring_mul k (ring_inv k u) ((d:num->A) (SUC p - j)))` THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; LT_0] THEN
  REWRITE_TAC[NUMSEG_LT; NOT_SUC; SUC_SUB1] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL; RING_POW; RING_INV] THEN
  ASM_SIMP_TAC[RING_SUM_NEG; FINITE_NUMSEG; RING_MUL; RING_POW;
               GSYM RING_MUL_ASSOC] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  MP_TAC(RING_RULE
   `ring_mul k u (ring_pow k y (SUC p)) = t /\
    ring_mul k (ring_inv k u) u = ring_1 k
    ==> ring_add k (ring_pow k y (SUC p))
          (ring_neg k (ring_mul k (ring_inv k u) (t:A))) = ring_0 k`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_LINV]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.7: if s is an integral domain containing r (h          *)
(* injective) and integral over it, then r is a field iff s is.              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_FIELD = prove
 (`!r s (h:A->B).
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        integral_domain s
        ==> (field r <=> field s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r ==> ((h:A->B) a = ring_0 s <=> a = ring_0 r)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_REWRITE_TAC[RING_0] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0];
      DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  REWRITE_TAC[FIELD_EQ_ALL_UNITS] THEN EQ_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[integral_domain];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `y:B`]
      INTEGRAL_ELEMENT_DIVIDES_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[integral_extension];
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)] THEN
    MATCH_MP_TAC RING_UNIT_DIVISOR THEN EXISTS_TAC `(h:A->B) a` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `a:A`]
      INTEGRAL_EXTENSION_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Clearing denominators (the heart of Atiyah-Macdonald 5.12): if b/1 in     *)
(* the localization of s at h(m) is integral over the localization of r      *)
(* at m, then h(t) b is integral over r for some t in m. Bring the           *)
(* coefficients of a monic relation to a common denominator d, scale by      *)
(* h(d), and kill the resulting relation in s by an element h(t1).           *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_FRACTIONATE = prove
 (`!r s (h:A->B) m g b.
        ring_homomorphism(r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a)) /\
        b IN ring_carrier s /\
        integral_element (ring_localization r m,
                          ring_localization s (IMAGE h m)) g
                         (ring_fractionate s (IMAGE h m) b)
        ==> ?t. t IN m /\ integral_element (r,s) h (ring_mul s (h t) b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier s`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(ring_localization r m)
        ==> (g:(A#A->bool)->(B#B->bool)) x IN
            ring_carrier(ring_localization s (IMAGE (h:A->B) m))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_localization r (m:A->bool)`;
                 `ring_localization s (IMAGE (h:A->B) m)`;
                 `g:(A#A->bool)->(B#B->bool)`;
                 `ring_fractionate s (IMAGE (h:A->B) m) b`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `e:num->(A#A->bool)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
                 `IMAGE (e:num->(A#A->bool)) {i | i < n}`]
    RING_LOCALIZATION_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (LABEL_TAC "den")) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (a:num->A) i IN ring_carrier r /\
            (e:num->(A#A->bool)) i IN ring_carrier(ring_localization r m) /\
            (g:(A#A->bool)->(B#B->bool)) (e i) IN
            ring_carrier(ring_localization s (IMAGE (h:A->B) m))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Y = ring_mul s ((h:A->B) d) b` THEN
  SUBGOAL_THEN `(Y:B) IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> ring_fractionate s (IMAGE (h:A->B) m) x IN
            ring_carrier(ring_localization s (IMAGE h m))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,ring_localization s (IMAGE (h:A->B) m))
                     (ring_fractionate s (IMAGE h m))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul (ring_localization s (IMAGE (h:A->B) m))
              ((g:(A#A->bool)->(B#B->bool)) (e i))
              (ring_pow (ring_localization s (IMAGE h m))
                 (ring_fractionate s (IMAGE h m) (h d)) (n - i)) =
            ring_fractionate s (IMAGE h m)
              (h(ring_mul r ((a:num->A) i) (ring_pow r d (n - 1 - i))))`
  (LABEL_TAC "coeff") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < n:num`) o check (fun th ->
      can (find_term ((=) `g:(A#A->bool)->(B#B->bool)`)) (concl th) &&
      is_forall (concl th) && not(is_eq(snd(strip_forall(concl th)))))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_fractionate r m (d:A) IN ring_carrier(ring_localization r m)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `n - i = SUC(n - 1 - i)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]] THEN
    SUBGOAL_THEN
     `ring_fractionate s (IMAGE (h:A->B) m) (h d) =
      (g:(A#A->bool)->(B#B->bool)) (ring_fractionate r m d)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_fractionate r m
        (ring_mul r ((a:num->A) i) (ring_pow r d (n - 1 - i))) =
      ring_mul (ring_localization r m) (ring_fractionate r m d)
       (ring_mul (ring_localization r m) (e i)
         (ring_pow (ring_localization r m) (ring_fractionate r m d)
                   (n - 1 - i)))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `ring_localization r (m:A->bool)`;
                     `ring_fractionate r (m:A->bool)`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`r:A ring`; `ring_localization r (m:A->bool)`;
                     `ring_fractionate r (m:A->bool)`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; RING_POW] THEN
      REPEAT DISCH_TAC THEN
      USE_THEN "den" (MP_TAC o C MATCH_MP (ASSUME `i < n:num`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (l:(A#A->bool) ring) (ring_mul l d e) p =
        ring_mul l d (ring_mul l e p)`) THEN
      ASM_SIMP_TAC[RING_POW];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r ((a:num->A) i) (ring_pow r d (n - 1 - i)) IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(g:(A#A->bool)->(B#B->bool))
       (ring_fractionate r m
         (ring_mul r ((a:num->A) i) (ring_pow r d (n - 1 - i))))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_localization r (m:A->bool)`;
                   `ring_localization s (IMAGE (h:A->B) m)`;
                   `g:(A#A->bool)->(B#B->bool)`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`ring_localization r (m:A->bool)`;
                   `ring_localization s (IMAGE (h:A->B) m)`;
                   `g:(A#A->bool)->(B#B->bool)`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (l:(B#B->bool) ring) a (ring_mul l b c) =
      ring_mul l b (ring_mul l a c)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate s (IMAGE (h:A->B) m) (h(d:A)) IN
    ring_carrier(ring_localization s (IMAGE h m)) /\
    ring_fractionate s (IMAGE (h:A->B) m) b IN
    ring_carrier(ring_localization s (IMAGE h m)) /\
    ring_fractionate s (IMAGE (h:A->B) m) Y IN
    ring_carrier(ring_localization s (IMAGE h m))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (ring_localization s (IMAGE (h:A->B) m))
     (ring_pow (ring_localization s (IMAGE h m))
       (ring_fractionate s (IMAGE h m) Y) n)
     (ring_sum (ring_localization s (IMAGE h m)) {i | i < n}
       (\i. ring_mul (ring_localization s (IMAGE h m))
             (ring_fractionate s (IMAGE h m)
               (h(ring_mul r ((a:num->A) i) (ring_pow r d (n - 1 - i)))))
             (ring_pow (ring_localization s (IMAGE h m))
               (ring_fractionate s (IMAGE h m) Y) i))) =
    ring_0 (ring_localization s (IMAGE h m))`
  (LABEL_TAC "E1") THENL
   [MP_TAC(ISPECL [`ring_localization s (IMAGE (h:A->B) m)`;
                   `ring_fractionate s (IMAGE (h:A->B) m) (h(d:A))`;
                   `ring_fractionate s (IMAGE (h:A->B) m) b`;
                   `ring_1(ring_localization s (IMAGE (h:A->B) m))`;
                   `\i:num. (g:(A#A->bool)->(B#B->bool)) (e i)`; `n:num`]
      INTEGRAL_HOMOGENEOUS_SCALE) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_POW_ONE; RING_POW] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    SUBGOAL_THEN
     `ring_mul (ring_localization s (IMAGE (h:A->B) m))
        (ring_fractionate s (IMAGE h m) (h d))
        (ring_fractionate s (IMAGE h m) b) =
      ring_fractionate s (IMAGE h m) Y`
    SUBST1_TAC THENL
     [EXPAND_TAC "Y" THEN
      MP_TAC(ISPECL [`s:B ring`; `ring_localization s (IMAGE (h:A->B) m)`;
                     `ring_fractionate s (IMAGE (h:A->B) m)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (ring_localization s (IMAGE (h:A->B) m))
        (ring_mul (ring_localization s (IMAGE h m))
          ((g:(A#A->bool)->(B#B->bool)) (e i))
          (ring_pow (ring_localization s (IMAGE h m))
            (ring_fractionate s (IMAGE h m) (h d)) (n - i)))
        (ring_pow (ring_localization s (IMAGE h m))
          (ring_fractionate s (IMAGE h m) Y) i)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC(RING_RULE
       `ring_mul (l:(B#B->bool) ring) (ring_mul l a p) z =
        ring_mul l a (ring_mul l z p)`) THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = ring_add s (ring_pow s Y n)
         (ring_sum s {i | i < n}
           (\i. ring_mul s
                 ((h:A->B)(ring_mul r ((a:num->A) i)
                                     (ring_pow r d (n - 1 - i))))
                 (ring_mul s (ring_pow s Y i)
                             (ring_pow s (ring_1 s) (n - i)))))` THEN
  SUBGOAL_THEN `(P:B) IN ring_carrier s` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate s (IMAGE (h:A->B) m) P =
    ring_0 (ring_localization s (IMAGE h m))`
  MP_TAC THENL
   [REMOVE_THEN "E1" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`s:B ring`; `ring_localization s (IMAGE (h:A->B) m)`;
                   `ring_fractionate s (IMAGE (h:A->B) m)`; `Y:B`;
                   `ring_1 s:B`;
                   `\i. (h:A->B)(ring_mul r ((a:num->A) i)
                                 (ring_pow r d (n - 1 - i)))`; `n:num`]
      INTEGRAL_HOMOGENEOUS_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `ring_localization s (IMAGE (h:A->B) m)`;
                   `ring_fractionate s (IMAGE (h:A->B) m)`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID; RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0_GEN; EXISTS_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t1:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul r t1 d:A` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MULTSYS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul s ((h:A->B)(ring_mul r t1 d)) b = ring_mul s (h t1) Y`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(t1:A) IN ring_carrier r`)
           (ASSUME `(d:A) IN ring_carrier r`))]) THEN
    EXPAND_TAC "Y" THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (s:B ring) (ring_mul s x y) z =
      ring_mul s x (ring_mul s y z)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul s ((h:A->B) t1) P = ring_0 s` THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[ring_pow; LT; EMPTY_GSPEC] THEN
    REWRITE_TAC[RING_SUM_CLAUSES] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_1; RING_MUL_RID] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_ELEMENT_0];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\i. ring_mul r (ring_mul r ((a:num->A) i) (ring_pow r d (n - 1 - i)))
                    (ring_pow r t1 (n - i))`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  TRANS_TAC EQ_TRANS `ring_mul s (ring_pow s ((h:A->B) t1) n) P` THEN
  CONJ_TAC THENL
   [EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`s:B ring`; `(h:A->B) t1`; `Y:B`; `ring_1 s:B`;
                   `\i. (h:A->B)(ring_mul r ((a:num->A) i)
                                 (ring_pow r d (n - 1 - i)))`; `n:num`]
      INTEGRAL_HOMOGENEOUS_SCALE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_MUL; RING_POW];
      DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (s:B ring) (ring_mul s c q) z =
      ring_mul s c (ring_mul s z q)`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
      MATCH_MP (MESON[num_CASES] `~(n = 0) ==> ?k. n = SUC k`)) THEN
    REWRITE_TAC[ring_pow] THEN
    UNDISCH_TAC `ring_mul s ((h:A->B) t1) P = ring_0 s` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (s:B ring) x p = ring_0 s
      ==> ring_mul s (ring_mul s x y) p = ring_0 s`) THEN
    ASM_SIMP_TAC[RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* A fraction b/h(t) with b integral over r is integral over the             *)
(* localization of r at m.                                                   *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_LOCALIZATION = prove
 (`!r s (h:A->B) m g b t.
        ring_homomorphism(r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a)) /\
        integral_element (r,s) h b /\ t IN m
        ==> integral_element (ring_localization r m,
                              ring_localization s (IMAGE h m)) g
                             (ring_localequiv s (IMAGE h m) (b,h t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ (b:B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS; INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV_SPLIT; FUN_IN_IMAGE; ring_div] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
   (ASSUME `(t:A) IN ring_carrier r`))]) THEN
  MP_TAC(ISPECL [`ring_localization r (m:A->bool)`;
                 `ring_localization s (IMAGE (h:A->B) m)`;
                 `g:(A#A->bool)->(B#B->bool)`] RING_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_fractionate r m (t:A)`) THEN
  ASM_SIMP_TAC[RING_UNIT_FRACTIONATE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `s:B ring`; `h:A->B`; `ring_fractionate r (m:A->bool)`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE];
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_SIMP_TAC[RING_INV; RING_FRACTIONATE_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.12: the integral closure of the localization of r      *)
(* at m in the localization of s at h(m) consists of the fractions b/h(t)    *)
(* with b in the integral closure of r in s and t in m.                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_LOCALIZATION = prove
 (`!r s (h:A->B) m g.
        ring_homomorphism(r,s) h /\ ring_multsys r m /\
        ring_homomorphism(ring_localization r m,
                          ring_localization s (IMAGE h m)) g /\
        (!a. a IN ring_carrier r
             ==> g(ring_fractionate r m a) =
                 ring_fractionate s (IMAGE h m) (h a))
        ==> {x | integral_element (ring_localization r m,
                              ring_localization s (IMAGE h m)) g x} =
            {ring_localequiv s (IMAGE h m) (b,h t) | b,t |
             b IN {x | integral_element (r,s) h x} /\ t IN m}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier s`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_INTEGRAL_CLOSURE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_LOCALIZATION THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SUBSET; IN_INTEGRAL_CLOSURE] THEN
  X_GEN_TAC `x:B#B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM;
               IN_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`b:B`; `u:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t0:A` STRIP_ASSUME_TAC))
   SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(t0:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`;
                 `g:(A#A->bool)->(B#B->bool)`; `b:B`]
    INTEGRAL_ELEMENT_FRACTIONATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_fractionate s (IMAGE (h:A->B) m) b =
      ring_mul (ring_localization s (IMAGE h m))
       (ring_localequiv s (IMAGE h m) (b,h t0))
       ((g:(A#A->bool)->(B#B->bool)) (ring_fractionate r m t0))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_fractionate] THEN
      ASM_SIMP_TAC[RING_LOCALIZATION_MUL; FUN_IN_IMAGE; RING_1;
                   RING_MULTSYS] THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN
      MP_TAC(ISPECL [`s:B ring`; `IMAGE (h:A->B) m`; `b:B`; `ring_1 s:B`;
                     `ring_mul s b ((h:A->B) t0)`; `(h:A->B) t0`]
        RING_LOCALEQUIV_EQUIV) THEN
      ASM_SIMP_TAC[RING_MUL; RING_1; RING_MULTSYS; FUN_IN_IMAGE] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_LOCALEQUIV; RING_MUL; RING_1; RING_MULTSYS;
                   FUN_IN_IMAGE] THEN
      EXISTS_TAC `(h:A->B) t0` THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (s:B ring) u (ring_sub s x (ring_mul s x (ring_1 s))) =
        ring_0 s`) THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
      ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]];
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INTEGRAL_CLOSURE] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul s ((h:A->B) t) b`; `ring_mul r t t0:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
   (CONJ (ASSUME `(t:A) IN ring_carrier r`)
         (ASSUME `(t0:A) IN ring_carrier r`))]) THEN
  SUBGOAL_THEN
   `ring_mul s ((h:A->B) t) (h t0) IN IMAGE h m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
     (CONJ (ASSUME `(t:A) IN ring_carrier r`)
           (ASSUME `(t0:A) IN ring_carrier r`)))]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_MESON_TAC[RING_MULTSYS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `IMAGE (h:A->B) m`; `b:B`; `(h:A->B) t0`;
                 `ring_mul s ((h:A->B) t) b`;
                 `ring_mul s ((h:A->B) t) (h t0)`]
    RING_LOCALEQUIV_EQUIV) THEN
  ASM_SIMP_TAC[RING_MUL; FUN_IN_IMAGE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_LOCALEQUIV; RING_MUL; FUN_IN_IMAGE] THEN
  EXISTS_TAC `(h:A->B) t0` THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (s:B ring) u
     (ring_sub s (ring_mul s b (ring_mul s x y))
                 (ring_mul s (ring_mul s x b) y)) =
    ring_0 s`) THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.8: in an integral extension, a prime q of s is         *)
(* maximal iff its contraction to r is (by 5.6 and 5.7 for r/q^c and         *)
(* s/q).                                                                     *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_IDEAL_INTEGRAL_EXTENSION = prove
 (`!r s (h:A->B) q.
        integral_extension (r,s) h /\ prime_ideal s q
        ==> (maximal_ideal r {a | a IN ring_carrier r /\ h a IN q} <=>
             maximal_ideal s q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  ABBREV_TAC `p = {a | a IN ring_carrier r /\ (h:A->B) a IN q}` THEN
  SUBGOAL_THEN `ring_ideal r (p:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`quotient_ring r (p:A->bool)`; `quotient_ring s (q:B->bool)`;
                 `g:(A->bool)->(B->bool)`] INTEGRAL_EXTENSION_FIELD) THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EXTENSION_QUOTIENT_RING THEN
    EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "p" THEN
    MATCH_MP_TAC RING_MONOMORPHISM_QUOTIENT_CONTRACTION THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_THEN `{a | a IN ring_carrier r /\
                                            (h:A->B) a IN q} = p`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.9 (incomparability): two primes q SUBSET q' of s       *)
(* with the same contraction are equal. Pass to s/q, a domain integral       *)
(* over r/q^c, where an element of q'/q would divide a nonzero element of    *)
(* the image, which would come from the contraction of q'.                   *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_INCOMPARABILITY = prove
 (`!r s (h:A->B) q q'.
        integral_extension (r,s) h /\ prime_ideal s q /\ prime_ideal s q' /\
        q SUBSET q' /\
        {a | a IN ring_carrier r /\ h a IN q'} =
        {a | a IN ring_carrier r /\ h a IN q}
        ==> q' = q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL o
    check (fun th -> rand(concl th) = t))) [`q:B->bool`; `q':B->bool`] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  ABBREV_TAC `p = {a | a IN ring_carrier r /\ (h:A->B) a IN q}` THEN
  SUBGOAL_THEN `ring_ideal r (p:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p:A->bool`; `q:B->bool`]
    QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "p" THEN SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC)] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r (p:A->bool)`; `quotient_ring s (q:B->bool)`;
                 `g:(A->bool)->(B->bool)`; `ring_coset s q (y:B)`]
    INTEGRAL_ELEMENT_DIVIDES_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING; QUOTIENT_RING_0;
                 RING_COSET_EQ_IDEAL] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p:A->bool`;
                   `q:B->bool`; `g:(A->bool)->(B->bool)`]
      INTEGRAL_EXTENSION_QUOTIENT_RING) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[integral_extension] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0; EXISTS_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(g(ring_coset r p (a:A)) = (q:B->bool))` THEN
  ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; EXISTS_IN_GSPEC; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `x:B->bool` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) MP_TAC)))) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_MUL; RING_COSET_EQ; RING_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN p` MP_TAC THENL
   [UNDISCH_THEN `{a | a IN ring_carrier r /\ (h:A->B) a IN q'} = p`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:A->B) a =
      ring_add s (ring_sub s (h a) (ring_mul s y z)) (ring_mul s y z)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE `ring_add (s:B ring) (ring_sub s a b) b = a`) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
    UNDISCH_THEN `{a | a IN ring_carrier r /\ (h:A->B) a IN q} = p`
     (SUBST1_TAC o SYM) THEN
    SIMP_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.10 (lying over): if s is integral over r and the       *)
(* kernel of h lies in a prime p of r (e.g. h injective), some prime of s    *)
(* contracts to p. Localize at p, take a maximal ideal n of the (nonzero)    *)
(* localization of s, which contracts to the maximal ideal of r_p by 5.8,    *)
(* and contract n to s.                                                      *)
(* ------------------------------------------------------------------------- *)

let LYING_OVER_INTEGRAL_EXTENSION = prove
 (`!r s (h:A->B) p.
        integral_extension (r,s) h /\ prime_ideal r p /\
        ring_kernel(r,s) h SUBSET p
        ==> ?q. prime_ideal s q /\ {a | a IN ring_carrier r /\ h a IN q} = p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MULTSYS_NONPRIME) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> rand(concl th) = `h:A->B`)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  ABBREV_TAC `m = ring_carrier r DIFF (p:A->bool)` THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
    RING_LOCALIZATION_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A#A->bool)->(B#B->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `integral_extension(ring_localization r m,
                       ring_localization s (IMAGE (h:A->B) m)) g`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EXTENSION_LOCALIZATION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. maximal_ideal (ring_localization s (IMAGE (h:A->B) m)) n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IDEAL_EXISTS; TRIVIAL_RING_LOCALIZATION] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[IN_DIFF] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~((t:A) IN p)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> lhand(concl th) = `ring_kernel(r,s) (h:A->B)`)) THEN
    ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`ring_localization r (m:A->bool)`;
                 `ring_localization s (IMAGE (h:A->B) m)`;
                 `g:(A#A->bool)->(B#B->bool)`; `n:(B#B->bool)->bool`]
    MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`;
                 `{x | x IN ring_carrier(ring_localization r m) /\
                       (g:(A#A->bool)->(B#B->bool)) x IN n}`]
    MAXIMAL_IDEAL_LOCALIZATION_AT_PRIME_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `{b | b IN ring_carrier s /\
                   ring_fractionate s (IMAGE (h:A->B) m) b IN n}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `ring_localization s (IMAGE (h:A->B) m)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE; ETA_AX];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(SPEC `a:A` th)]) THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The form of lying over in Atiyah-Macdonald, for h injective.              *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_EXTENSION_LYING_OVER_MONOMORPHISM = prove
 (`!r s (h:A->B) p.
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        prime_ideal r p
        ==> ?q. prime_ideal s q /\ {a | a IN ring_carrier r /\ h a IN q} = p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC LYING_OVER_INTEGRAL_EXTENSION THEN
  ASM_REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `a = ring_0 r:A` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_REWRITE_TAC[RING_0] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ASM_MESON_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.11 (going up): if s is integral over r, q is a prime   *)
(* of s and p' a prime of r containing the contraction of q, then some       *)
(* prime q' of s containing q contracts to p'. Apply lying over to the       *)
(* injective integral extension r/q^c -> s/q and the image of p'.            *)
(* ------------------------------------------------------------------------- *)

let GOING_UP_INTEGRAL_EXTENSION = prove
 (`!r s (h:A->B) q p'.
        integral_extension (r,s) h /\ prime_ideal s q /\ prime_ideal r p' /\
        {a | a IN ring_carrier r /\ h a IN q} SUBSET p'
        ==> ?q'. prime_ideal s q' /\ q SUBSET q' /\
                 {a | a IN ring_carrier r /\ h a IN q'} = p'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL o
    check (fun th -> rand(concl th) = `q:B->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> rand(concl th) = `h:A->B`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `{a | a IN ring_carrier r /\ (h:A->B) a IN q}`; `q:B->bool`]
    QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `q:B->bool`;
                 `g:(A->bool)->(B->bool)`]
    RING_MONOMORPHISM_QUOTIENT_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `p = {a | a IN ring_carrier r /\ (h:A->B) a IN q}` THEN
  SUBGOAL_THEN `ring_ideal r (p:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `p':A->bool`]
    PRIME_IDEAL_QUOTIENT_RING_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r (p:A->bool)`; `quotient_ring s (q:B->bool)`;
                 `g:(A->bool)->(B->bool)`;
                 `IMAGE (ring_coset r (p:A->bool)) p'`]
    LYING_OVER_INTEGRAL_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EXTENSION_QUOTIENT_RING THEN
      EXISTS_TAC `h:A->B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `x = ring_0(quotient_ring r (p:A->bool))` SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      ASM_REWRITE_TAC[RING_0] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_0 r:A` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_0; IN_RING_IDEAL_0];
      ASM_SMT_TAC[IN_RING_IDEAL_0; PRIME_IMP_RING_IDEAL]];
    DISCH_THEN(X_CHOOSE_THEN `Q:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `{y | y IN ring_carrier s /\ ring_coset s q (y:B) IN
                                (Q:(B->bool)->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `quotient_ring s (q:B->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; ETA_AX];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_coset s q (y:B) = ring_0(quotient_ring s q)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
    UNDISCH_THEN
     `{x | x IN ring_carrier r /\
           ring_coset r p x IN IMAGE (ring_coset r p) p'} = p':A->bool`
     (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    UNDISCH_THEN
     `{x | x IN ring_carrier(quotient_ring r p) /\
           (g:(A->bool)->(B->bool)) x IN Q} =
      IMAGE (ring_coset r p) (p':A->bool)`
     (fun th -> REWRITE_TAC[SYM th]) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integrality over an ideal (Atiyah-Macdonald 5.14-5.15): x is integral     *)
(* over j if it is a root of a monic polynomial whose other coefficients lie *)
(* in j. A monic divisor, over a field, of the image of a monic polynomial   *)
(* over r has coefficients integral over r (through a splitting field, as    *)
(* ANT's INTEGRAL_ELEMENT_MONIC_DIVISOR does for the integers).              *)
(* ------------------------------------------------------------------------- *)

let integral_over_ideal = new_definition
 `integral_over_ideal (r:A ring,s:B ring) (h:A->B) j x <=>
        x IN ring_carrier s /\
        ?p. p IN ring_carrier(poly_ring r (:1)) /\ monic r p /\
            (!i. i < poly_deg r p ==> coeff i p IN j) /\
            poly_extend (r,s) h (\v:1. x) p = ring_0 s`;;

let INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN = prove
 (`!(r:A ring) (k:B ring) (h:A->B) p q.
        field k /\ ring_homomorphism(r,k) h /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        q IN ring_carrier(poly_ring r (:1)) /\ monic r q /\
        ring_divides (poly_ring k (:1)) p (h o q)
        ==> !i. integral_element (r,k) h (coeff i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`k:B ring`; `p:(1->num)->B`]
    SPLITTING_EXTENSION_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[MONIC_POLY_0; FIELD_IMP_NONTRIVIAL_RING];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`l:(B#num)ring`; `g:B->B#num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SPLITTING_EXTENSION_SPLITS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SPLITTING_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[poly_splits_over; field_extension] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(r,l) ((g:B->B#num) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S = {x | integral_element (r,l) ((g:B->B#num) o (h:A->B)) x}` THEN
  SUBGOAL_THEN `(S:B#num->bool) subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic l ((g:B->B#num) o (p:(1->num)->B))` ASSUME_TAC THENL
   [REWRITE_TAC[monic; COEFF_COMPOSE] THEN
    SUBGOAL_THEN `poly_deg l ((g:B->B#num) o (p:(1->num)->B)) = poly_deg k p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC POLY_DEG_MONOMORPHIC_IMAGE THEN
      ASM_MESON_TAC[RING_POLYNOMIAL];
      ALL_TAC] THEN
    UNDISCH_TAC `monic k (p:(1->num)->B)` THEN REWRITE_TAC[monic] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. s IN ring_carrier(poly_ring l (:1)) /\
        ((g:B->B#num) o (h:A->B)) o q = poly_mul l (g o (p:(1->num)->B)) s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM o_ASSOC] THEN
    MP_TAC(ISPECL [`poly_ring (k:B ring) (:1)`;
                   `poly_ring (l:(B#num)ring) (:1)`;
                   `\p:(1->num)->B. (g:B->B#num) o p`;
                   `p:(1->num)->B`;
                   `(h:A->B) o (q:(1->num)->A)`]
      RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS] THEN
    REWRITE_TAC[ring_divides; POLY_RING_CLAUSES] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l /\
        poly_eval l ((g:B->B#num) o (p:(1->num)->B)) z = ring_0 l
        ==> z IN S`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B#num` THEN STRIP_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; integral_element] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `q:(1->num)->A` THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN
    SUBGOAL_THEN
     `(g:B->B#num) o (p:(1->num)->B) IN ring_carrier(poly_ring l (:1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_MUL o lhand o snd) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[POLY_EVAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(B#num)ring`; `S:B#num->bool`;
                 `(g:B->B#num) o (p:(1->num)->B)`]
    POLY_SPLITS_IN_SUBRING_MONIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP POLY_SPLITS_IN_CARRIER) THEN
  DISCH_THEN(MP_TAC o SPEC `(\v:1. i:num)` o
    MATCH_MP POLY_MONOMIAL_IN_CARRIER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; o_THM] THEN
  EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:(B#num)ring`;
                 `h:A->B`; `g:B->B#num`; `coeff i (p:(1->num)->B)`]
    INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COEFF] THEN
  ASM_SMT_TAC[POLY_MONOMIAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The minimal polynomial over an integrally closed domain (Atiyah-Macdonald *)
(* 5.15): for r integrally closed, s a domain containing r and x in s        *)
(* integral over r, the minimal polynomial of x over the fraction field of r *)
(* has coefficients in r, so it divides in r[t] every polynomial over r      *)
(* vanishing at x. If x is integral over an ideal j, its coefficients below  *)
(* the leading one lie in the radical of j.                                  *)
(* ------------------------------------------------------------------------- *)

let INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES = prove
 (`!r s (h:A->B) x.
        integrally_closed r /\ integral_domain s /\
        ring_monomorphism(r,s) h /\ integral_element (r,s) h x
        ==> ?f. f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
                poly_extend (r,s) h (\v. x) f = ring_0 s /\
                !g. g IN ring_carrier(poly_ring r (:1)) /\
                    poly_extend (r,s) h (\v. x) g = ring_0 s
                    ==> ring_divides (poly_ring r (:1)) f g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `field(fraction_ring r) /\ field(fraction_ring s) /\
    ring_monomorphism(r,fraction_ring r)
      (ring_fractionate r {a:A | ring_regular r a}) /\
    ring_monomorphism(s,fraction_ring s)
      (ring_fractionate s {b:B | ring_regular s b})`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FRACTION_FIELD; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,fraction_ring r)
      (ring_fractionate r {a:A | ring_regular r a}) /\
    ring_homomorphism(s,fraction_ring s)
      (ring_fractionate s {b:B | ring_regular s b}) /\
    ring_homomorphism(r,fraction_ring s)
      (ring_fractionate s {b:B | ring_regular s b} o (h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{a:A | ring_regular r a}`;
                 `fraction_ring s:(B#B->bool)ring`;
                 `ring_fractionate s {b:B | ring_regular s b} o (h:A->B)`]
    RING_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[GSYM fraction_ring; RING_MULTSYS_REGULAR; o_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `a:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`] INTEGRAL_DOMAIN_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT;
      ISPECL [`s:B ring`; `fraction_ring s:(B#B->bool)ring`]
        RING_MONOMORPHISM_EQ_0;
      ISPECL [`r:A ring`; `s:B ring`] RING_MONOMORPHISM_EQ_0] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `G:(A#A->bool)->(B#B->bool)`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `field_extension(fraction_ring r,fraction_ring s)
      (G:(A#A->bool)->(B#B->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring r (:1))
        ==> poly_extend (fraction_ring r,fraction_ring s) G
              (\v. ring_fractionate s {b:B | ring_regular s b} x)
              (ring_fractionate r {a:A | ring_regular r a} o p) =
            ring_fractionate s {b:B | ring_regular s b}
              (poly_extend (r,s) (h:A->B) (\v. x) p)`
  (LABEL_TAC "eval") THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `fraction_ring s:(B#B->bool)ring`;
                   `h:A->B`; `(:1)`; `\v:1. (x:B)`;
                   `ring_fractionate s {b:B | ring_regular s b}`;
                   `p:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN BINOP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `m:1->num` THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      free_in `G:(A#A->bool)->(B#B->bool)` (concl th))) THEN
    MATCH_MP_TAC POLY_MONOMIAL_IN_CARRIER THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate r {a:A | ring_regular r a} o q
      IN ring_carrier(poly_ring (fraction_ring r) (:1)) /\
    ~(ring_fractionate r {a:A | ring_regular r a} o q =
      poly_0(fraction_ring r)) /\
    poly_extend (fraction_ring r,fraction_ring s) G
      (\v. ring_fractionate s {b:B | ring_regular s b} x)
      (ring_fractionate r {a:A | ring_regular r a} o q) =
    ring_0(fraction_ring s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`]
                    POLY_EQ_0_MONOMORPHIC_IMAGE; RING_POLYNOMIAL] THEN
      DISCH_TAC THEN UNDISCH_TAC `monic r (q:(1->num)->A)` THEN
      ASM_SIMP_TAC[MONIC_POLY_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
      ASM_SIMP_TAC[ISPECL [`s:B ring`; `fraction_ring s:(B#B->bool)ring`]
                    RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (fraction_ring r,fraction_ring s)
      (G:(A#A->bool)->(B#B->bool))
      (ring_fractionate s {b:B | ring_regular s b} x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_fractionate r {a:A | ring_regular r a} o (q:(1->num)->A)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A#A->bool)->(B#B->bool)`;
                 `fraction_ring r:(A#A->bool)ring`;
                 `fraction_ring s:(B#B->bool)ring`;
                 `ring_fractionate s {b:B | ring_regular s b} x`]
    MINIMAL_POLYNOMIAL_DEG_LE) THEN
  MP_TAC(ISPECL [`G:(A#A->bool)->(B#B->bool)`;
                 `fraction_ring r:(A#A->bool)ring`;
                 `fraction_ring s:(B#B->bool)ring`;
                 `ring_fractionate s {b:B | ring_regular s b} x`;
                 `ring_fractionate r {a:A | ring_regular r a} o
                  (q:(1->num)->A)`]
    MINIMAL_POLYNOMIAL_DIVIDES) THEN
  MP_TAC(ISPECL [`G:(A#A->bool)->(B#B->bool)`;
                 `fraction_ring r:(A#A->bool)ring`;
                 `fraction_ring s:(B#B->bool)ring`;
                 `ring_fractionate s {b:B | ring_regular s b} x`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`minimal_polynomial (fraction_ring r,fraction_ring s)
              (G:(A#A->bool)->(B#B->bool))
              (ring_fractionate s {b:B | ring_regular s b} x)`,
           `f0:(1->num)->(A#A->bool)`) THEN
  GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "deg") THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
                 `ring_fractionate r {a:A | ring_regular r a}`;
                 `f0:(1->num)->(A#A->bool)`; `q:(1->num)->A`]
    INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ?c. c IN ring_carrier r /\
            ring_fractionate r {a:A | ring_regular r a} c =
            coeff i (f0:(1->num)->(A#A->bool))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN
    UNDISCH_TAC `integrally_closed (r:A ring)` THEN
    REWRITE_TAC[integrally_closed] THEN
    DISCH_THEN(MP_TAC o SPEC `coeff i (f0:(1->num)->(A#A->bool))` o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c"))] THEN
  SUBGOAL_THEN
   `?f. f IN ring_carrier(poly_ring r (:1)) /\
        ring_fractionate r {a:A | ring_regular r a} o f = f0`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\m:1->num. (c:num->A) (m one)` THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_COMPOSE] THEN
      X_GEN_TAC `d:num` THEN USE_THEN "c" (MP_TAC o SPEC `d:num`) THEN
      SIMP_TAC[COEFF];
      DISCH_TAC] THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_COEFF] THEN
    REWRITE_TAC[COEFF] THEN
    CONJ_TAC THENL [USE_THEN "c" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{d | ~(coeff d (f0:(1->num)->(A#A->bool)) = ring_0(fraction_ring r))}`
    THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `f0 IN ring_carrier(poly_ring (fraction_ring r:(A#A->bool)ring) (:1))`
      THEN REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_COEFF] THEN
      SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
      USE_THEN "c" (MP_TAC o SPEC `d:num`) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      DISCH_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~((c:num->A) d = ring_0 r)` THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
                     `ring_fractionate r {a:A | ring_regular r a}`;
                     `(c:num->A) d`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `f0:(1->num)->(A#A->bool)`)) THEN
  SUBGOAL_THEN
   `poly_deg (fraction_ring r)
      (ring_fractionate r {a:A | ring_regular r a} o f) =
    poly_deg r (f:(1->num)->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_MONOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `monic r (f:(1->num)->A)` ASSUME_TAC THENL
   [REWRITE_TAC[monic] THEN
    UNDISCH_TAC
     `ring_monomorphism(r,fraction_ring r)
        (ring_fractionate r {a:A | ring_regular r a})` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_1; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL;
                 ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`]
                   RING_HOMOMORPHISM_1] THEN
    UNDISCH_TAC
     `monic (fraction_ring r)
        (ring_fractionate r {a:A | ring_regular r a} o f)` THEN
    ASM_REWRITE_TAC[monic; COEFF_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (r,s) (h:A->B) (\v:1. x) (f:(1->num)->A) = ring_0 s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `fraction_ring s:(B#B->bool)ring`;
                   `ring_fractionate s {b:B | ring_regular s b}`;
                   `poly_extend (r,s) (h:A->B) (\v:1. x) (f:(1->num)->A)`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "eval" (MP_TAC o SPEC `f:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `f:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:(1->num)->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `g:(1->num)->A`; `f:(1->num)->A`]
    POLY_DIVISION_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `monic r (f:(1->num)->A)` THEN SIMP_TAC[monic; RING_UNIT_1];
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)]] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(1->num)->A` (X_CHOOSE_THEN `R:(1->num)->A`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `g:(1->num)->A`)) THEN
  SUBGOAL_THEN `poly_extend (r,s) (h:A->B) (\v:1. x) (R:(1->num)->A) = ring_0 s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `s:B ring`;
                   `poly_extend (r,s) (h:A->B) (\v:1. x)`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `s:B ring`;
                   `poly_extend (r,s) (h:A->B) (\v:1. x)`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `poly_extend (r,s) (h:A->B) (\v. x)
        (ring_add (poly_ring r (:1)) (ring_mul (poly_ring r (:1)) Q f) R) =
      ring_0 s` THEN
    ASM_SIMP_TAC[RING_MUL; POLY_EXTEND; RING_MUL_RZERO; RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `R = ring_0(poly_ring r (:1)):(1->num)->A` SUBST_ALL_TAC THENL
   [REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_fractionate r {a:A | ring_regular r a} o (R:(1->num)->A) IN
      ring_carrier(poly_ring (fraction_ring r) (:1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg r (R:(1->num)->A) < poly_deg r (f:(1->num)->A)`
    MP_TAC THENL
     [UNDISCH_TAC
       `poly_deg r (R:(1->num)->A) < poly_deg r (f:(1->num)->A) \/
        R = poly_0 r` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM NOT_LE]] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `poly_deg r (f:(1->num)->A) =
      poly_deg (fraction_ring r)
        (ring_fractionate r {a:A | ring_regular r a} o f) /\
      poly_deg r (R:(1->num)->A) =
      poly_deg (fraction_ring r)
        (ring_fractionate r {a:A | ring_regular r a} o R)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC POLY_DEG_MONOMORPHIC_IMAGE THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL];
      ALL_TAC] THEN
    USE_THEN "deg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`]
                    POLY_EQ_0_MONOMORPHIC_IMAGE; RING_POLYNOMIAL];
      USE_THEN "eval" (MP_TAC o SPEC `R:(1->num)->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[ISPECL [`s:B ring`; `fraction_ring s:(B#B->bool)ring`]
                    RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL] THEN
  REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
  EXISTS_TAC `Q:(1->num)->A` THEN ASM_SMT_TAC[RING_MUL_SYM]);;

let INTEGRAL_OVER_IDEAL_MINIMAL_POLYNOMIAL = prove
 (`!r s (h:A->B) j x.
        integrally_closed r /\ integral_domain s /\
        ring_monomorphism(r,s) h /\ ring_ideal r j /\
        integral_over_ideal (r,s) h j x
        ==> ?f. f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
                poly_extend (r,s) h (\v. x) f = ring_0 s /\
                (!g. g IN ring_carrier(poly_ring r (:1)) /\
                     poly_extend (r,s) h (\v. x) g = ring_0 s
                     ==> ring_divides (poly_ring r (:1)) f g) /\
                !i. i < poly_deg r f ==> coeff i f IN radical r j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_over_ideal]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `x:B`]
    INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[integral_element] THEN
    EXISTS_TAC `P:(1->num)->A` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:(1->num)->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:(1->num)->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ring_divides]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[POLY_RING_CLAUSES] o SYM))))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_RADICAL_PRIME_IDEALS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `f:(1->num)->A`; `u:(1->num)->A`]
    MONIC_FACTOR_COEFFS_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `monic r (P:(1->num)->A)` THEN REWRITE_TAC[monic] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `ring_1 r:A`]
        RING_UNIT_NOT_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[RING_UNIT_1];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      UNDISCH_TAC `(j:A->bool) SUBSET p` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Gauss's lemma for integrally closed domains. Let r be integrally closed   *)
(* with fraction field K = fraction_ring r and j the embedding. If a monic a *)
(* IN K[x] divides j o f for a monic f over r, the coefficients of a are     *)
(* integral over r (INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN), hence in j(r), and  *)
(* a = j o b for a monic b over r (POLY_RING_MONOMORPHIC_PREIMAGE). If       *)
(* moreover h o f is irreducible over a field k for some h: r -> k, then j o *)
(* f is irreducible: a factorization into nonunits gives monic associates    *)
(* a', b' with j o f = a' b', so f = a0 b0 with a0, b0 monic of positive     *)
(* degree, and h o f = (h o a0)(h o b0) would factor too.                    *)
(* ------------------------------------------------------------------------- *)

let INTEGRALLY_CLOSED_MONIC_FACTOR = prove
 (`!(r:A ring) f a.
        integrally_closed r /\
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
        a IN ring_carrier(poly_ring (fraction_ring r) (:1)) /\
        monic (fraction_ring r) a /\
        ring_divides (poly_ring (fraction_ring r) (:1)) a
         (ring_fractionate r {x | ring_regular r x} o f)
        ==> ?b. b IN ring_carrier(poly_ring r (:1)) /\ monic r b /\
                ring_fractionate r {x | ring_regular r x} o b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [integrally_closed]) THEN
  ABBREV_TAC `j = ring_fractionate (r:A ring) {x | ring_regular r x}` THEN
  SUBGOAL_THEN
   `field(fraction_ring(r:A ring)) /\
    ring_monomorphism(r,fraction_ring r) (j:A->A#A->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    ASM_REWRITE_TAC[FRACTION_FIELD; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                 `a:(1->num)->A#A->bool`; `f:(1->num)->A`]
    INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`j:A->A#A->bool`; `r:A ring`; `fraction_ring(r:A ring)`;
                 `(:1)`; `a:(1->num)->A#A->bool`]
    POLY_RING_MONOMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:1->num` THEN
    SUBGOAL_THEN `(a:(1->num)->A#A->bool) m = coeff (m one) a`
    SUBST1_TAC THENL
     [REWRITE_TAC[COEFF] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      GEN_TAC THEN ONCE_REWRITE_TAC[one] THEN REWRITE_TAC[];
      ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `b:(1->num)->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `b:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `monic (fraction_ring r) (a:(1->num)->A#A->bool)` THEN
  UNDISCH_TAC `(j:A->A#A->bool) o (b:(1->num)->A) = a` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_polynomial r (b:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  REWRITE_TAC[monic; COEFF; o_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                 `b:(1->num)->A`] POLY_DEG_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`]
    RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                 `(b:(1->num)->A) (\v. poly_deg r b)`; `ring_1 r:A`]
    RING_MONOMORPHISM_INJECTIVE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_1] THEN
    ASM_SMT_TAC[ring_polynomial; ring_powerseries];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let INTEGRALLY_CLOSED_IRREDUCIBLE_REDUCTION = prove
 (`!(r:A ring) (k:B ring) h f.
        integrally_closed r /\ field k /\ ring_homomorphism(r,k) h /\
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
        ring_irreducible (poly_ring k (:1)) (h o f)
        ==> ring_irreducible (poly_ring (fraction_ring r) (:1))
              (ring_fractionate r {x | ring_regular r x} o f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  ABBREV_TAC `j = ring_fractionate (r:A ring) {x | ring_regular r x}` THEN
  SUBGOAL_THEN
   `field(fraction_ring(r:A ring)) /\
    ring_monomorphism(r,fraction_ring r) (j:A->A#A->bool)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    ASM_REWRITE_TAC[FRACTION_FIELD; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `~trivial_ring(fraction_ring(r:A ring)) /\ ~trivial_ring(k:B ring) /\
    integral_domain(fraction_ring(r:A ring)) /\ integral_domain(k:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                 `f:(1->num)->A`] MONIC_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `f:(1->num)->A`] MONIC_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(j:A->A#A->bool) o (f:(1->num)->A) IN
    ring_carrier(poly_ring (fraction_ring r) (:1)) /\
    (h:A->B) o (f:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(poly_deg r (f:(1->num)->A) = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible (poly_ring k (:1)) ((h:A->B) o f)` THEN
    REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN
    UNDISCH_TAC `~ring_unit (poly_ring k (:1)) ((h:A->B) o f)` THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) o (f:(1->num)->A)`]
      MONIC_UNIT_EQ_DEG_0) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_irreducible] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`fraction_ring(r:A ring)`;
                 `(j:A->A#A->bool) o (f:(1->num)->A)`]
    MONIC_UNIT_EQ_DEG_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING] THEN MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:(1->num)->A#A->bool`; `b:(1->num)->A#A->bool`] THEN
  STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((a:(1->num)->A#A->bool) = poly_0(fraction_ring r))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `monic (fraction_ring r) ((j:A->A#A->bool) o (f:(1->num)->A))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                    "ring_mul"
                with Failure _ -> false)) THEN
    ASM_SIMP_TAC[POLY_RING; POLY_MUL_0; MONIC_POLY_0; RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((b:(1->num)->A#A->bool) = poly_0(fraction_ring r))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `monic (fraction_ring r) ((j:A->A#A->bool) o (f:(1->num)->A))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                    "ring_mul"
                with Failure _ -> false)) THEN
    ASM_SIMP_TAC[POLY_RING; POLY_MUL_0; MONIC_POLY_0; RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_deg (fraction_ring r) (a:(1->num)->A#A->bool) = 0) /\
    ~(poly_deg (fraction_ring r) (b:(1->num)->A#A->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`fraction_ring(r:A ring)`; `(:1)`;
                     `a:(1->num)->A#A->bool`] POLY_DEG_EQ_0_UNIT);
      MP_TAC(ISPECL [`fraction_ring(r:A ring)`; `(:1)`;
                     `b:(1->num)->A#A->bool`] POLY_DEG_EQ_0_UNIT)] THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL; POLY_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fraction_ring(r:A ring)`; `a:(1->num)->A#A->bool`]
    FIELD_MONIC_ASSOCIATE) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':(1->num)->A#A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`fraction_ring(r:A ring)`; `b:(1->num)->A#A->bool`]
    FIELD_MONIC_ASSOCIATE) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':(1->num)->A#A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `poly_mul (fraction_ring r) a' b' =
    ring_mul (poly_ring (fraction_ring(r:A ring)) (:1)) a' b'`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_mul (fraction_ring r) a' b' = (j:A->A#A->bool) o (f:(1->num)->A)`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MONIC_ASSOCIATES_EQ THEN
    EXISTS_TAC `fraction_ring(r:A ring)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME
       `poly_mul (fraction_ring r) a' b' =
        ring_mul (poly_ring (fraction_ring(r:A ring)) (:1)) a' b'`)] THEN
      MATCH_MP_TAC MONIC_POLY_MUL THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
      FIRST_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                      "ring_mul"
                  with Failure _ -> false)) THEN
      MATCH_MP_TAC RING_ASSOCIATES_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (poly_ring (fraction_ring r) (:1)) a'
      ((j:A->A#A->bool) o (f:(1->num)->A)) /\
    ring_divides (poly_ring (fraction_ring r) (:1)) b'
      ((j:A->A#A->bool) o (f:(1->num)->A))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> try rhs(concl th) = `(j:A->A#A->bool) o (f:(1->num)->A)` &&
                    fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                    "poly_mul"
                with Failure _ -> false)) THEN
    REWRITE_TAC[ASSUME
     `poly_mul (fraction_ring r) a' b' =
      ring_mul (poly_ring (fraction_ring(r:A ring)) (:1)) a' b'`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_SIMP_TAC[RING_DIVIDES_REFL];
      MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[RING_DIVIDES_REFL]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `poly_mul (fraction_ring r) a' b' =
    ring_mul (poly_ring (fraction_ring(r:A ring)) (:1)) a' b'` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `a':(1->num)->A#A->bool`]
    INTEGRALLY_CLOSED_MONIC_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:(1->num)->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:(1->num)->A`; `b':(1->num)->A#A->bool`]
    INTEGRALLY_CLOSED_MONIC_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:(1->num)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_powerseries r (a0:(1->num)->A) /\
    ring_powerseries r (b0:(1->num)->A) /\
    poly_mul r a0 b0 IN ring_carrier(poly_ring r (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES; POLY_RING;
                  RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(1->num)->A) = poly_mul r a0 b0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                   `(:1)`] RING_MONOMORPHISM_POLY_RINGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`;
                   `poly_ring (fraction_ring(r:A ring)) (:1)`;
                   `\p:(1->num)->A. (j:A->A#A->bool) o p`;
                   `f:(1->num)->A`; `poly_mul r (a0:(1->num)->A) b0`]
      RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                   `a0:(1->num)->A`; `b0:(1->num)->A`]
      POLY_COMPOSE_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a0:(1->num)->A`]
    MONIC_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `b0:(1->num)->A`]
    MONIC_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                 `a0:(1->num)->A`] POLY_DEG_MONOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`; `j:A->A#A->bool`;
                 `b0:(1->num)->A`] POLY_DEG_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(poly_deg r (a0:(1->num)->A) = 0) /\ ~(poly_deg r (b0:(1->num)->A) = 0) /\
    (h:A->B) o (a0:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\
    (h:A->B) o (b0:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[];
      ALL_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_irreducible (poly_ring k (:1)) ((h:A->B) o (f:(1->num)->A))` THEN
  REWRITE_TAC[ring_irreducible] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(h:A->B) o (a0:(1->num)->A)`; `(h:A->B) o (b0:(1->num)->A)`] o
   CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) o (a0:(1->num)->A)`]
    MONIC_UNIT_EQ_DEG_0) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) o (b0:(1->num)->A)`]
    MONIC_UNIT_EQ_DEG_0) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The degree of a Kronecker extension. For a monic irreducible f over a     *)
(* field k the ideal (f) is maximal (MAXIMAL_IDEAL_SING, PID_POLY_RING), so  *)
(* l = poly_quotient k (:1) {f} is a field extension of k                    *)
(* (KRONECKER_FIELD_EXTENSION). It is generated by the class z of x          *)
(* (POLY_QUOTIENT), f(z) = 0 (POLY_QUOTIENT_RELATION), so f is the minimal   *)
(* polynomial of z (MINIMAL_POLYNOMIAL_UNIQUE) and [l : k] = deg f           *)
(* (EXTENSION_DEGREE_SIMPLE).                                                *)
(* ------------------------------------------------------------------------- *)

let KRONECKER_EXTENSION_DEGREE = prove
 (`!(k:A ring) f.
        field k /\ f IN ring_carrier(poly_ring k (:1)) /\ monic k f /\
        ring_irreducible (poly_ring k (:1)) f
        ==> field_extension (k,poly_quotient k (:1) {f})
                            (poly_quotient_const k (:1) {f}) /\
            extension_degree (k,poly_quotient k (:1) {f})
                             (poly_quotient_const k (:1) {f}) =
            poly_deg k f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal (poly_ring (k:A ring) (:1))
      (ideal_generated (poly_ring k (:1)) {f})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IDEAL_SING; PID_POLY_RING] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ring_irreducible];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ideal_generated (poly_ring (k:A ring) (:1)) {f}`]
    KRONECKER_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[GSYM poly_quotient; GSYM poly_quotient_const] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `{f:(1->num)->A}`] POLY_QUOTIENT) THEN
  REWRITE_TAC[IN_UNIV] THEN STRIP_TAC THEN
  ABBREV_TAC `z = poly_quotient_var (k:A ring) (:1) {f} one` THEN
  SUBGOAL_THEN `(\v:1. z) = poly_quotient_var (k:A ring) (:1) {f}`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN EXPAND_TAC "z" THEN MESON_TAC[one];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (k,poly_quotient k (:1) {f})
     (poly_quotient_const k (:1) {f}) (\v:1. z) (f:(1->num)->A) =
    ring_0(poly_quotient k (:1) {f})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC POLY_QUOTIENT_RELATION THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (k,poly_quotient k (:1) {f})
      (poly_quotient_const k (:1) {f}) (z:((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over] THEN CONJ_TAC THENL
     [EXPAND_TAC "z" THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `f:(1->num)->A` THEN ASM_REWRITE_TAC[POLY_RING] THEN
      MATCH_MP_TAC MONIC_IMP_NONZERO THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL; FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_quotient_const (k:A ring) (:1) {f}`; `k:A ring`;
                 `poly_quotient (k:A ring) (:1) {f}`;
                 `z:((1->num)->A)->bool`; `f:(1->num)->A`]
    MINIMAL_POLYNOMIAL_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_quotient_const (k:A ring) (:1) {f}`; `k:A ring`;
                 `poly_quotient (k:A ring) (:1) {f}`;
                 `z:((1->num)->A)->bool`] EXTENSION_DEGREE_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  SUBGOAL_THEN
   `(z:((1->num)->A)->bool) INSERT
    IMAGE (poly_quotient_const k (:1) {f}) (ring_carrier k) =
    IMAGE (poly_quotient_const k (:1) {f}) (ring_carrier k) UNION
    IMAGE (poly_quotient_var k (:1) {f}) (:1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_UNION; IN_IMAGE; IN_UNIV] THEN
    EXPAND_TAC "z" THEN SMT_TAC[one];
    ASM_REWRITE_TAC[]]);;

(* Quotients by monic polynomials. For f monic of positive degree, r embeds  *)
(* in r[x]/(f), which is a finite r-algebra (POLY_QUOTIENT_MONIC). An        *)
(* epimorphism h: r -> k induces an epimorphism r[x]/(f) -> k[x]/(h o f)     *)
(* compatible with the constants and the class of x                          *)
(* (POLY_QUOTIENT_REDUCTION_EPIMORPHISM).                                    *)
let POLY_QUOTIENT_MONIC = prove
 (`!(r:A ring) f.
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
        ~(poly_deg r f = 0)
        ==> ring_monomorphism(r,poly_quotient r (:1) {f})
              (poly_quotient_const r (:1) {f}) /\
            finite_algebra(r,poly_quotient r (:1) {f})
              (poly_quotient_const r (:1) {f})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT; POLY_QUOTIENT] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `poly_quotient_const r (:1) {f} (a:A) =
      ring_0 (poly_quotient r (:1) {f})` THEN
    REWRITE_TAC[poly_quotient_const; poly_quotient; o_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
                 RING_COSET_EQ_IDEAL; POLY_CONST;
                 IN_IDEAL_GENERATED_SING_EQ] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `poly_const r (a:A) = ring_0(poly_ring r (:1))` MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[POLY_RING; POLY_CONST_EQ_0]] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `poly_rem r (poly_const r (a:A)) f` THEN
    UNDISCH_TAC `monic r (f:(1->num)->A)` THEN REWRITE_TAC[monic] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[POLY_REM_UNIQUE; POLY_CONST; RING_UNIT_1; POLY_DEG_CONST;
                   RING_SUB_REFL; RING_DIVIDES_0] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[POLY_REM_UNIQUE; POLY_CONST; RING_UNIT_1; RING_0;
                   RING_SUB_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_quotient r (:1) {f:(1->num)->A}`;
                 `poly_quotient_const r (:1) {f:(1->num)->A}`;
                 `{poly_quotient_var r (:1) {f:(1->num)->A} one}`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  REWRITE_TAC[POLY_QUOTIENT; FINITE_SING; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[integral_element] THEN
    ASM_SIMP_TAC[POLY_QUOTIENT; IN_UNIV] THEN
    EXISTS_TAC `f:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\v:1. poly_quotient_var r (:1) {f:(1->num)->A} one) =
      poly_quotient_var r (:1) {f}`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_ONE_THM]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_QUOTIENT_RELATION THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated (poly_quotient r (:1) {f:(1->num)->A})
     ({poly_quotient_var r (:1) {f} one} UNION
      IMAGE (poly_quotient_const r (:1) {f}) (ring_carrier r)) =
    poly_quotient r (:1) {f}`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:1)`; `{f:(1->num)->A}`] POLY_QUOTIENT) THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[UNIV_1; IMAGE_CLAUSES] THEN SET_TAC[]);;

let POLY_QUOTIENT_REDUCTION_EPIMORPHISM = prove
 (`!(r:A ring) (k:B ring) h f.
        ring_epimorphism(r,k) h /\ f IN ring_carrier(poly_ring r (:1))
        ==> ?g. ring_epimorphism(poly_quotient r (:1) {f},
                                 poly_quotient k (:1) {h o f}) g /\
                (!a. a IN ring_carrier r
                     ==> g(poly_quotient_const r (:1) {f} a) =
                         poly_quotient_const k (:1) {h o f} (h a)) /\
                g(poly_quotient_var r (:1) {f} one) =
                poly_quotient_var k (:1) {h o f} one /\
                ring_kernel(poly_quotient r (:1) {f},
                            poly_quotient k (:1) {h o f}) g =
                ideal_generated (poly_quotient r (:1) {f})
                  (IMAGE (poly_quotient_const r (:1) {f})
                         (ring_kernel(r,k) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o ISPEC `(:1)` o
    MATCH_MP RING_HOMOMORPHISM_POLY_RINGS) THEN
  FIRST_ASSUM(ASSUME_TAC o ISPEC `(:1)` o
    MATCH_MP RING_EPIMORPHISM_POLY_RINGS) THEN
  SUBGOAL_THEN
   `(h:A->B) o (f:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `f:(1->num)->A` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_epimorphism(poly_ring r (:1),poly_quotient k (:1) {h o f})
     (ring_coset (poly_ring (k:B ring) (:1))
        (ideal_generated (poly_ring k (:1)) {(h:A->B) o (f:(1->num)->A)}) o
      (\p:(1->num)->A. (h:A->B) o p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_quotient] THEN MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (k:B ring) (:1)` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (:1)`;
    `poly_quotient (k:B ring) (:1) {(h:A->B) o (f:(1->num)->A)}`;
    `ideal_generated (poly_ring (r:A ring) (:1)) {f:(1->num)->A}`;
    `ring_coset (poly_ring (k:B ring) (:1))
       (ideal_generated (poly_ring k (:1)) {(h:A->B) o (f:(1->num)->A)}) o
     (\p:(1->num)->A. (h:A->B) o p)`]
   QUOTIENT_RING_UNIVERSAL_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[GSYM poly_quotient; RING_IDEAL_IDEAL_GENERATED] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
      ASM_SIMP_TAC[poly_quotient; QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
                   RING_COSET_EQ_IDEAL] THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING];
      MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:(((1->num)->A)->bool)->(((1->num)->B)->bool)` THEN
  REWRITE_TAC[o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[poly_quotient_const; o_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_CONST] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_CONST THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[poly_quotient_var] THEN
    ASM_SIMP_TAC[POLY_VAR; IN_UNIV] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_VAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[POLY_QUOTIENT];
      ALL_TAC] THEN
    REWRITE_TAC[poly_quotient_const; o_THM] THEN
    ASM_SIMP_TAC[POLY_CONST] THEN
    MP_TAC(INST_TYPE [`:1`,`:V`]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `a:A`]
        POLY_COMPOSE_HOMOMORPHISM_CONST)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[poly_quotient; QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[POLY_RING; poly_0]] THEN
  GEN_REWRITE_TAC LAND_CONV [ring_kernel] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IMP_CONJ] THEN
  SIMP_TAC[poly_quotient; QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) o (p:(1->num)->A) IN ring_carrier(poly_ring k (:1))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `p:(1->num)->A` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED; RING_0;
               RING_SUB_RZERO] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(1->num)->B` STRIP_ASSUME_TAC o
    last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `?u. u IN ring_carrier(poly_ring r (:1)) /\ (h:A->B) o u = w`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_epimorphism (poly_ring r (:1),poly_ring k (:1))
        (\p:(1->num)->A. (h:A->B) o p)` THEN
    REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `w:(1->num)->B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:(1->num)->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (poly_ring r (:1)) (ideal_generated (poly_ring r (:1)) {f}) p =
    ring_coset (poly_ring r (:1)) (ideal_generated (poly_ring r (:1)) {f})
     (ring_sub (poly_ring r (:1)) p
        (ring_mul (poly_ring r (:1)) f (u:(1->num)->A)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED; RING_SUB;
                 RING_MUL; RING_RULE
     `ring_sub r p (ring_sub r p (ring_mul r f u)) = ring_mul r f u:A`] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_MUL] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `u:(1->num)->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `!f:A->B s t x. IMAGE f s SUBSET t /\ x IN s ==> f x IN t`) THEN
  EXISTS_TAC
   `ideal_generated (poly_ring r (:1))
      (IMAGE (poly_const r) (ring_kernel(r,k) (h:A->B)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[poly_quotient_const; IMAGE_o] THEN
    MATCH_MP_TAC IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; POLY_CONST; ring_kernel;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_IDEAL_GENERATED_POLY_CONST THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; RING_SUB; RING_MUL] THEN
  SUBGOAL_THEN
   `(h:A->B) o ring_sub (poly_ring r (:1)) p
       (ring_mul (poly_ring r (:1)) f (u:(1->num)->A)) =
    ring_0(poly_ring k (:1))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `poly_ring (k:B ring) (:1)`;
                   `\p:(1->num)->A. (h:A->B) o p`] RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `poly_ring (k:B ring) (:1)`;
                   `\p:(1->num)->A. (h:A->B) o p`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; RING_SUB; RING_MUL];
    FIRST_X_ASSUM(MP_TAC o C AP_THM `\v:1. (i:num)`) THEN
    REWRITE_TAC[o_THM; COEFF; POLY_RING; poly_0; poly_const; COND_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Atiyah-Macdonald 5.14, the half needed for going down: if s is integral   *)
(* over r, every element of the extension of an ideal j of r to s is         *)
(* integral over j. The determinant trick with entries in j gives a          *)
(* characteristic polynomial whose lower coefficients lie in j               *)
(* (RING_CHARPOLY_COEFF_IDEAL); the elements of the extension act on a       *)
(* finite r-algebra spanned by finitely many elements of s.                  *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OVER_IDEAL_FINITE_MODULE = prove
 (`!r:A ring r':B ring h j x (t:K->bool) (e:K->B).
        ring_homomorphism(r,r') h /\ ring_ideal r j /\ FINITE t /\
        x IN ring_carrier r' /\
        (!i. i IN t ==> e i IN ring_carrier r') /\
        (?c. (!i. i IN t ==> c i IN ring_carrier r) /\
             ring_1 r' = ring_sum r' t (\i. ring_mul r' (h(c i)) (e i))) /\
        (!l. l IN t
             ==> ?c. (!i. i IN t ==> c i IN j) /\
                     ring_mul r' x (e l) =
                     ring_sum r' t (\i. ring_mul r' (h(c i)) (e i)))
        ==> integral_over_ideal (r,r') h j x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
   [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `m:K->K->A` THEN DISCH_THEN(LABEL_TAC "m") THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:K->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `(!y z. y IN t /\ z IN t ==> (m:K->K->A) y z IN j) /\
    (!y z. y IN t /\ z IN t ==> (m:K->K->A) y z IN ring_carrier r) /\
    (!y z. y IN t /\ z IN t ==> (h:A->B)(m y z) IN ring_carrier r') /\
    (!i. i IN t ==> h((c:K->A) i) IN ring_carrier r')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[integral_over_ideal] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_charpoly r t (m:K->K->A)` THEN
  ASM_SIMP_TAC[RING_CHARPOLY; RING_CHARPOLY_MONIC; RING_CHARPOLY_EXTEND] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_CHARPOLY_COEFF_IDEAL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:K->bool`; `m:K->K->A`]
      RING_CHARPOLY_DEG_COEFF) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `d = ring_det r' (t:K->bool)
          (\i j. ring_sub r' (if i = j then x else ring_0 r')
                             ((h:A->B)(m i j)))` THEN
  SUBGOAL_THEN `!i. i IN t ==> ring_mul r' ((e:K->B) i) d = ring_0 r'`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXPAND_TAC "d" THEN
    MATCH_MP_TAC RING_DET_DEPENDENT_COLUMNS_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_0];
      X_GEN_TAC `l:K` THEN DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sub r' (ring_sum r' t (\k:K. if k = l then ring_mul r' x (e l)
                                      else ring_0 r'))
                  (ring_sum r' t (\k. ring_mul r' ((h:A->B)((m:K->K->A) l k))
                                                  ((e:K->B) k)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_0];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `k:K = l` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL_LZERO; RING_0] THEN
      ASM_MESON_TAC[];
      REMOVE_THEN "m" (MP_TAC o SPEC `l:K`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL; RING_SUB_REFL; RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B) IN ring_carrier r'` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[RING_DET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_mul r' (d:B) (ring_1 r')` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r' ((h:A->B)((c:K->A) i)) (ring_mul r' ((e:K->B) i) d)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r d (ring_mul r a b) = ring_mul r a (ring_mul r b (d:B))`) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let INTEGRAL_OVER_IDEAL_GENERATED = prove
 (`!r s (h:A->B) j y.
        integral_extension (r,s) h /\ ring_ideal r j /\
        y IN ideal_generated s (IMAGE h j)
        ==> integral_over_ideal (r,s) h j y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_GENERATED_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `(y:B) IN ideal_generated s (IMAGE (h:A->B) j)` THEN
  REWRITE_TAC[IDEAL_GENERATED_EXPLICIT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool` (X_CHOOSE_THEN `c:B->B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `?a:B->A. !z. z IN k ==> a z IN j /\ (h:A->B)(a z) = z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    UNDISCH_TAC `k SUBSET IMAGE (h:A->B) j` THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `IMAGE (c:B->B) k`]
    FINITE_ALGEBRA_SUBRING_GENERATED_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    UNDISCH_TAC `integral_extension (r,s) (h:A->B)` THEN
    REWRITE_TAC[integral_extension] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  ABBREV_TAC
   `T0 = ring_carrier(subring_generated s
           (IMAGE (c:B->B) k UNION IMAGE (h:A->B) (ring_carrier r)))` THEN
  SUBGOAL_THEN
   `T0 subring_of (s:B ring) /\ ring_carrier(subring_generated s T0) = T0 /\
    (!z. z IN k ==> (c:B->B) z IN T0 /\ z IN T0) /\
    (!a. a IN ring_carrier r ==> (h:A->B) a IN T0) /\
    (!u v. u IN T0 /\ v IN T0 ==> ring_mul s u v IN T0) /\
    (!u. u IN T0 ==> u IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "T0" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
      DISCH_TAC THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]] THEN
    UNDISCH_TAC `T0 subring_of (s:B ring)` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "T0" THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_ALGEBRA_RING_SPAN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!u:B. u IN b ==> u IN T0` ASSUME_TAC THENL
   [UNDISCH_TAC `b SUBSET ring_carrier(subring_generated s (T0:B->bool))` THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B. w IN T0
          ==> ?d. (!u. u IN b ==> d u IN ring_carrier r) /\
                  w = ring_sum s b (\u. ring_mul s ((h:A->B)(d u)) u)`
  (LABEL_TAC "span") THENL
   [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `subring_generated s (T0:B->bool)`;
                   `b:B->bool`] RING_SPAN_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:B` o
      REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:B->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:K`] INTEGRAL_OVER_IDEAL_FINITE_MODULE) THEN
  MAP_EVERY EXISTS_TAC [`b:B->bool`; `\u:B. u`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "span" (MP_TAC o SPEC `ring_1 s:B`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. ?d. z IN k
            ==> (!u. u IN b ==> d u IN ring_carrier r) /\
                ring_mul s ((c:B->B) z) l =
                ring_sum s b (\u. ring_mul s ((h:A->B)(d u)) u)`
  MP_TAC THENL
   [X_GEN_TAC `z:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN USE_THEN "span" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `d:B->B->A` THEN DISCH_THEN(LABEL_TAC "d") THEN
  EXISTS_TAC
   `\u. ring_sum r k (\z. ring_mul r ((a:B->A) z) ((d:B->B->A) z u))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[] THEN
    USE_THEN "d" (MP_TAC o SPEC `z:B`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:B`,`:K`]
    (ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_SUM)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(l:B) IN ring_carrier s /\
    (!z:B. z IN k ==> z IN ring_carrier s /\ (c:B->B) z IN ring_carrier s) /\
    (!u:B. u IN b ==> u IN ring_carrier s) /\
    (!z u. z IN k /\ u IN b ==> (d:B->B->A) z u IN ring_carrier r) /\
    (!z. z IN k ==> (a:B->A) z IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN USE_THEN "d" (fun th -> ASM_MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z u. z IN k /\ u IN b
          ==> (h:A->B)((a:B->A) z) IN ring_carrier s /\
              h((d:B->B->A) z u) IN ring_carrier s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum s k (\z. ring_sum s b
      (\u. ring_mul s ((h:A->B)((a:B->A) z))
                      (ring_mul s (h((d:B->B->A) z u)) u)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B)((a:B->A) z) IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "d" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    SUBGOAL_THEN `(h:A->B)((a:B->A) z) = z` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r c z) l = ring_mul r z (ring_mul r c (l:B))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL; o_DEF] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Going down (Atiyah-Macdonald 5.16) for an integral extension s of an      *)
(* integrally closed domain r, s a domain. The key lemma: if h a * b is      *)
(* integral over a prime p with a not in p, the lower coefficients of the    *)
(* minimal polynomial f of b lie in p (G(t) = P(a t) vanishes at b, so f     *)
(* divides G, and MONIC_FACTOR_COEFFS_PRIME_IDEAL of ringtheory.ml applies). *)
(* Going down itself avoids localization: the extension J of p' misses the   *)
(* multiplicative set {h a * b | a not in p', b not in q}, since otherwise   *)
(* some power of b would lie in J, which is inside q, so a prime ideal       *)
(* containing J and missing that set lies in q over p'                       *)
(* (PRIME_SUPERIDEAL_EXCLUDING_EXISTS).                                      *)
(* ------------------------------------------------------------------------- *)

let MINIMAL_POLYNOMIAL_COEFFS_PRIME_IDEAL = prove
 (`!r s (h:A->B) p a b f.
        ring_homomorphism(r,s) h /\ prime_ideal r p /\
        a IN ring_carrier r /\ ~(a IN p) /\ b IN ring_carrier s /\
        integral_over_ideal (r,s) h p (ring_mul s (h a) b) /\
        f IN ring_carrier(poly_ring r (:1)) /\ monic r f /\
        (!g. g IN ring_carrier(poly_ring r (:1)) /\
             poly_extend (r,s) h (\v. b) g = ring_0 s
             ==> ring_divides (poly_ring r (:1)) f g)
        ==> !i. i < poly_deg r f ==> coeff i f IN p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_over_ideal]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `P:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(ring_pow r (a:A) n IN p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (P:(1->num)->A) IN ring_carrier r` ASSUME_TAC
  THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \m:1->num. ring_mul r ((P:(1->num)->A) m) (ring_pow r (a:A) (m one))`
  THEN
  SUBGOAL_THEN
   `!i. coeff i (G:(1->num)->A) =
        ring_mul r (coeff i (P:(1->num)->A)) (ring_pow r (a:A) i)`
  ASSUME_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[COEFF]; ALL_TAC] THEN
  SUBGOAL_THEN `(G:(1->num)->A) IN ring_carrier(poly_ring r (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_COEFF] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d | ~(coeff d (P:(1->num)->A) = ring_0 r)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(P:(1->num)->A) IN ring_carrier(poly_ring r (:1))` THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_COEFF] THEN
      SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff (poly_deg r P) (G:(1->num)->A) =
    ring_pow r (a:A) (poly_deg r (P:(1->num)->A))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `monic r (P:(1->num)->A)` THEN REWRITE_TAC[monic] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg r (G:(1->num)->A) = poly_deg r (P:(1->num)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:(1->num)->A`;
                     `poly_deg r (P:(1->num)->A)`] POLY_DEG_LE_COEFF_EQ) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `d:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_LE] THEN DISCH_TAC THEN
      SUBGOAL_THEN `coeff d (P:(1->num)->A) = ring_0 r` SUBST1_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `P:(1->num)->A`;
                       `poly_deg r (P:(1->num)->A)`] POLY_DEG_LE_COEFF_EQ) THEN
        ASM_REWRITE_TAC[RING_POLYNOMIAL; LE_REFL] THEN
        DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
        ASM_SIMP_TAC[GSYM NOT_LT];
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]];
      MATCH_MP_TAC POLY_DEG_GE_COEFF THEN
      EXISTS_TAC `poly_deg r (P:(1->num)->A)` THEN
      ASM_REWRITE_TAC[LE_REFL; RING_POLYNOMIAL] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `!n. ~(ring_pow r (a:A) n IN p)` THEN
      DISCH_THEN(MP_TAC o SPEC `poly_deg r (P:(1->num)->A)`) THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_extend (r,s) (h:A->B) (\v:1. b) G = ring_0 s`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
      is_eq(concl th) && free_in `P:(1->num)->A` (concl th) &&
      rand(concl th) = `ring_0 s:B`) th)]) THEN
    ASM_SIMP_TAC[POLY_EXTEND_UNIVARIATE; RING_MUL] THEN
    MATCH_MP_TAC(ISPEC `s:B ring` RING_SUM_EQ) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul s (ring_mul s x y) z = ring_mul s x (ring_mul s y (z:B))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `G:(1->num)->A` o check (fun th ->
    is_forall(concl th) &&
    free_in `ring_divides (poly_ring r (:1)) (f:(1->num)->A)` (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ring_divides]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o REWRITE_RULE[POLY_RING_CLAUSES] o SYM))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `f:(1->num)->A`; `u:(1->num)->A`]
    MONIC_FACTOR_COEFFS_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_POW]);;

let INTEGRAL_EXTENSION_GOING_DOWN = prove
 (`!r s (h:A->B) q p'.
        integral_extension (r,s) h /\ ring_monomorphism(r,s) h /\
        integrally_closed r /\ integral_domain s /\
        prime_ideal s q /\ prime_ideal r p' /\
        p' SUBSET {a | a IN ring_carrier r /\ h a IN q}
        ==> ?q'. prime_ideal s q' /\ q' SUBSET q /\
                 {a | a IN ring_carrier r /\ h a IN q'} = p'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN p' ==> x IN ring_carrier r) /\ ~(ring_1 r IN p') /\
    (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
           ring_mul r x y IN p' ==> x IN p' \/ y IN p') /\
    (!x:B. x IN q ==> x IN ring_carrier s) /\ ~(ring_1 s IN q) /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\
           ring_mul s x y IN q ==> x IN q \/ y IN q) /\
    ring_ideal r p' /\ ring_ideal s q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[RING_UNIT_NOT_IN_PRIME_IDEAL; RING_UNIT_1];
      ASM_SMT_TAC[prime_ideal];
      ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET];
      ASM_MESON_TAC[RING_UNIT_NOT_IN_PRIME_IDEAL; RING_UNIT_1];
      ASM_SMT_TAC[prime_ideal];
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated s (IMAGE (h:A->B) p')` THEN
  SUBGOAL_THEN
   `ring_ideal s (J:B->bool) /\ (!a. a IN p' ==> (h:A->B) a IN J) /\
    J SUBSET q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `p' SUBSET {a | a IN ring_carrier r /\ (h:A->B) a IN q}` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = {ring_mul s ((h:A->B) a) b | a,b |
         a IN ring_carrier r /\ ~(a IN p') /\
         b IN ring_carrier s /\ ~(b IN q)}` THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ ~(a IN p') /\
          b IN ring_carrier s /\ ~(b IN q)
          ==> ring_mul s ((h:A->B) a) b IN S`
  (LABEL_TAC "inS") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_multsys s (S:B->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_multsys] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[RING_MUL];
      SUBGOAL_THEN `ring_1 s = ring_mul s ((h:A->B)(ring_1 r)) (ring_1 s)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ISPECL [`r:A ring`; `s:B ring`] RING_HOMOMORPHISM_1;
                     RING_MUL_LID; RING_1];
        USE_THEN "inS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1]];
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:B` STRIP_ASSUME_TAC))
        (X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:B` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul s (ring_mul s ((h:A->B) a1) b1) (ring_mul s (h a2) b2) =
        ring_mul s (h(ring_mul r a1 a2)) (ring_mul s b1 b2)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
        MATCH_MP_TAC(RING_RULE
         `ring_mul s (ring_mul s x u) (ring_mul s y v) =
          ring_mul s (ring_mul s x y) (ring_mul s u (v:B))`) THEN
        ASM_SIMP_TAC[];
        MAP_EVERY EXISTS_TAC [`ring_mul r a1 (a2:A)`; `ring_mul s b1 (b2:B)`]
        THEN ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN DISCH_TAC THENL
         [UNDISCH_TAC
           `!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
                  ring_mul r x y IN p' ==> x IN p' \/ y IN (p':A->bool)` THEN
          DISCH_THEN(MP_TAC o SPECL [`a1:A`; `a2:A`]);
          UNDISCH_TAC
           `!x y. x IN ring_carrier s /\ y IN ring_carrier s /\
                  ring_mul s x y IN q ==> x IN q \/ y IN (q:B->bool)` THEN
          DISCH_THEN(MP_TAC o SPECL [`b1:B`; `b2:B`])] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (J:B->bool) S` ASSUME_TAC THENL
   [REWRITE_TAC[SET_RULE
     `DISJOINT (j:B->bool) s <=> !x. x IN s ==> ~(x IN j)`] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:B`] THEN STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p':A->bool`;
                   `ring_mul s ((h:A->B) a) b`]
      INTEGRAL_OVER_IDEAL_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B`]
      INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `integral_extension (r,s) (h:A->B)` THEN
      REWRITE_TAC[integral_extension] THEN ASM_SMT_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `f:(1->num)->A` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `p':A->bool`;
                   `a:A`; `b:B`; `f:(1->num)->A`]
      MINIMAL_POLYNOMIAL_COEFFS_PRIME_IDEAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `ring_pow s (b:B) (poly_deg r (f:(1->num)->A)) IN (J:B->bool)`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_pow s (b:B) (poly_deg r (f:(1->num)->A)) IN (q:B->bool)`
      MP_TAC
      THENL
       [UNDISCH_TAC `(J:B->bool) SUBSET q` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL]]] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `\v:1. (b:B)`;
                   `f:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`s:B ring`;
      `\i. ring_mul s ((h:A->B)(coeff i (f:(1->num)->A))) (ring_pow s b i)`;
      `0..poly_deg r (f:(1->num)->A)`; `poly_deg r (f:(1->num)->A)`]
     RING_SUM_DELETE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; LE_REFL] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `coeff (poly_deg r f) (f:(1->num)->A) = ring_1 r`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[monic]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISPECL [`r:A ring`; `s:B ring`] RING_HOMOMORPHISM_1;
                 RING_MUL_LID; RING_POW; RING_SUB_LZERO] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_pow s (b:B) (poly_deg r (f:(1->num)->A)) =
      ring_neg s (ring_neg s (ring_pow s b (poly_deg r f)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_NEG_NEG; RING_POW]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_DELETE; IN_NUMSEG] THEN
    STRIP_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_SIMP_TAC[RING_POW] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `S:B->bool`; `J:B->bool`]
    PRIME_SUPERIDEAL_EXCLUDING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `q':B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
  UNDISCH_TAC `DISJOINT (q':B->bool) S` THEN
  REWRITE_TAC[SET_RULE
    `DISJOINT (j:B->bool) s <=> !x. x IN s ==> ~(x IN j)`] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN S` MP_TAC THENL
     [SUBGOAL_THEN `x = ring_mul s ((h:A->B)(ring_1 r)) x` SUBST1_TAC THENL
       [ASM_SIMP_TAC[ISPECL [`r:A ring`; `s:B ring`] RING_HOMOMORPHISM_1;
                     RING_MUL_LID];
        USE_THEN "inS" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul s ((h:A->B) a) (ring_1 s) IN S` MP_TAC THENL
     [USE_THEN "inS" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
      ASM_SIMP_TAC[RING_MUL_RID] THEN ASM_SMT_TAC[]];
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(J:B->bool) SUBSET q'` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Towards traces of integral elements: over an integrally closed domain r,  *)
(* the minimal polynomial over the fraction field of an element of a field   *)
(* extension integral over r has all its coefficients in (the image of) r.   *)
(* This is Atiyah-Macdonald 5.15 in the form used with the                   *)
(* minimal_polynomial of fieldtheory.ml and algebra_trace of                 *)
(* Library/ring_det.ml.                                                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_COEFF = prove
 (`!r (l:B ring) h x i.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        integral_element (r,l)
          (h o ring_fractionate r {a:A | ring_regular r a}) x
        ==> coeff i (minimal_polynomial (fraction_ring r,l) h x) IN
            IMAGE (ring_fractionate r {a | ring_regular r a})
                  (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_fractionate r {a:A | ring_regular r a} o (q:(1->num)->A) IN
    ring_carrier(poly_ring (fraction_ring r) (:1)) /\
    poly_extend (fraction_ring r,l) (h:(A#A->bool)->B) (\v:1. x)
      (ring_fractionate r {a:A | ring_regular r a} o q) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_0 l:B`) th)]) THEN
      MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                     `h:(A#A->bool)->B`; `\v:1. (x:B)`;
                     `ring_fractionate r {a:A | ring_regular r a} o
                      (q:(1->num)->A)`] POLY_EXTEND_EVALUATE) THEN
      MP_TAC(ISPECL [`r:A ring`; `l:B ring`;
                     `(h:(A#A->bool)->B) o
                      ring_fractionate r {a:A | ring_regular r a}`;
                     `\v:1. (x:B)`; `q:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[o_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (fraction_ring r,l) (h:(A#A->bool)->B) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `ring_fractionate r {a:A | ring_regular r a} o (q:(1->num)->A)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
                   `ring_fractionate r {a:A | ring_regular r a}`;
                   `q:(1->num)->A`] POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; RING_POLYNOMIAL] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `monic r (q:(1->num)->A)` THEN
    ASM_SIMP_TAC[MONIC_POLY_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `x:B`;
                 `ring_fractionate r {a:A | ring_regular r a} o
                  (q:(1->num)->A)`] MINIMAL_POLYNOMIAL_DIVIDES) THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `x:B`] MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`minimal_polynomial (fraction_ring r,l) (h:(A#A->bool)->B) x`,
           `f0:(1->num)->(A#A->bool)`) THEN
  GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
                 `ring_fractionate r {a:A | ring_regular r a}`;
                 `f0:(1->num)->(A#A->bool)`; `q:(1->num)->A`]
    INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  UNDISCH_TAC `integrally_closed (r:A ring)` THEN
  REWRITE_TAC[integrally_closed] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Clearing denominators over the fraction field (for A-M 5.17): if x is     *)
(* algebraic over the fraction field K of r, then d x is integral over r for *)
(* some regular d in r (FRACTION_RING_INTEGRAL_MULTIPLE); bring an integral  *)
(* equation of x over K to a common denominator.                             *)
(* ------------------------------------------------------------------------- *)

let FRACTION_RING_INTEGRAL_MULTIPLE = prove
 (`!r (l:B ring) h x.
        field_extension(fraction_ring r,l) h /\
        algebraic_over (fraction_ring r,l) h x
        ==> ?d. ring_regular r d /\
                integral_element (r,l)
                  (h o ring_fractionate r {a:A | ring_regular r a})
                  (ring_mul l (h(ring_fractionate r {a | ring_regular r a} d))
                              x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `fmap = ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,l) ((h:(A#A->bool)->B) o (fmap:A->A#A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier(fraction_ring r)
         ==> (h:(A#A->bool)->B) y IN ring_carrier l) /\
    (!a. a IN ring_carrier r
         ==> (fmap:A->A#A->bool) a IN ring_carrier(fraction_ring r))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`;
      UNDISCH_TAC
       `ring_homomorphism(r,fraction_ring r) (fmap:A->A#A->bool)`] THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_element (fraction_ring r,l) (h:(A#A->bool)->B) x`
  MP_TAC THENL [ASM_SIMP_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ELEMENT_EXPLICIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `c:num->A#A->bool`
     STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `{a:A | ring_regular r a}`;
                 `IMAGE (c:num->A#A->bool) {i | i < m}`]
    RING_LOCALIZATION_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[RING_MULTSYS_REGULAR; FINITE_IMAGE; FINITE_NUMSEG_LT;
               GSYM fraction_ring; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (LABEL_TAC "a") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_regular]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < m ==> (a:num->A) i IN ring_carrier r` ASSUME_TAC
  THENL [USE_THEN "a" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `\i. ring_mul r ((a:num->A) i) (ring_pow r d (m - 1 - i))`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; o_THM] THEN
  SUBGOAL_THEN
   `!i. i < m
        ==> ring_mul l
              ((h:(A#A->bool)->B)
                 (fmap(ring_mul r ((a:num->A) i) (ring_pow r d (m - 1 - i)))))
              (ring_pow l (ring_mul l (h(fmap d)) x) i) =
            ring_mul l (ring_pow l (h(fmap d)) m)
              (ring_mul l (h((c:num->A#A->bool) i)) (ring_pow l x i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(r,l) ((h:(A#A->bool)->B) o (fmap:A->A#A->bool))`)) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
     `ring_homomorphism(r,l) ((h:(A#A->bool)->B) o (fmap:A->A#A->bool))`)) THEN
    REWRITE_TAC[o_THM] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW] THEN
    SUBGOAL_THEN
     `(h:(A#A->bool)->B)(fmap((a:num->A) i)) =
      ring_mul l (h(fmap d)) (h((c:num->A#A->bool) i))`
    SUBST1_TAC THENL
     [USE_THEN "a" (SUBST1_TAC o SYM o CONJUNCT2 o
        C MP (ASSUME `i:num < m`) o SPEC `i:num`) THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow l ((h:(A#A->bool)->B)(fmap(d:A))) m =
      ring_mul l (h(fmap d))
        (ring_mul l (ring_pow l (h(fmap d)) (m - 1 - i))
                    (ring_pow l (h(fmap d)) i))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD; GSYM(CONJUNCT2 ring_pow)] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (l:B ring) (ring_mul l (ring_mul l d c) p) (ring_mul l q y) =
      ring_mul l (ring_mul l d (ring_mul l p q)) (ring_mul l c y)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul l (ring_pow l ((h:(A#A->bool)->B)(fmap(d:A))) m)
       (ring_add l (ring_pow l x m)
          (ring_sum l {i | i < m}
             (\i. ring_mul l (h((c:num->A#A->bool) i))
                             (ring_pow l x i))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_0 l:B`)) THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[RING_POW]] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ring_pow l ((h:(A#A->bool)->B)(fmap(d:A))) m`;
    `ring_pow l (x:B) m`;
    `ring_sum l {i | i < m}
       (\i. ring_mul l ((h:(A#A->bool)->B)((c:num->A#A->bool) i))
                       (ring_pow l x i))`] RING_ADD_LDISTRIB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUM]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `\i. ring_mul l ((h:(A#A->bool)->B)((c:num->A#A->bool) i))
                    (ring_pow l x i)`;
    `ring_pow l ((h:(A#A->bool)->B)(fmap(d:A))) m`; `{i:num | i < m}`]
   RING_SUM_LMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Functional pairings of finite free algebras. For a finite free l-algebra  *)
(* t with a basis b and an l-functional lam, the pairing (x,y) |-> lam(x y)  *)
(* has the Gram determinant det(lam(b_i b_j)); the trace form, whose Gram    *)
(* determinant is the discriminant, is the main instance (the section        *)
(* above). If the Gram determinant is a unit, the pairing is perfect         *)
(* (ALGEBRA_FUNCTIONAL_PAIRING_PERFECT); and the determinant is outside a    *)
(* maximal ideal m of l when every x outside m t has some y with lam(x y)    *)
(* outside m (ALGEBRA_FUNCTIONAL_PAIRING_DET_NOT_IN_MAXIMAL).                *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_FUNCTIONAL_PAIRING_PERFECT = prove
 (`!(l:L ring) (t:T ring) ht s lam.
        integral_domain l /\ ring_homomorphism(l,t) ht /\ FINITE s /\
        module_basis l (algebra_module (l,t) ht) s /\
        module_homomorphism l (algebra_module (l,t) ht,ring_module l) lam /\
        ring_unit l (ring_det l s (\i j. lam(ring_mul t i j)))
        ==> (!x. x IN ring_carrier t /\
                 (!y. y IN ring_carrier t ==> lam(ring_mul t x y) = ring_0 l)
                 ==> x = ring_0 t) /\
            (!g. module_homomorphism l (algebra_module (l,t) ht,ring_module l) g
                 ==> ?x. x IN ring_carrier t /\
                         !y. y IN ring_carrier t ==> lam(ring_mul t x y) =
                           g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:T->bool) SUBSET ring_carrier t` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s` THEN
    REWRITE_TAC[algebra_module; module_basis] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier t
        ==> ?c. (!b. b IN s ==> c b IN ring_carrier l) /\
                x = ring_sum t s (\b. ring_mul t ((ht:L->T) (c b)) b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:T` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `algebra_module (l,t) (ht:L->T)`; `s:T->bool`;
                   `x:T`] MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l) f
        ==> (!x. x IN ring_carrier t ==> f x IN ring_carrier l) /\
            f(ring_0 t) = ring_0 l /\
            (!x y. x IN ring_carrier t /\ y IN ring_carrier t
                   ==> f(ring_add t x y) = ring_add l (f x) (f y)) /\
            (!a x. a IN ring_carrier l /\ x IN ring_carrier t
                   ==> f(ring_mul t (ht a) x) = ring_mul l a (f x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[algebra_module; ring_module; module_homomorphism;
                group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l) f
        ==> !u a z. FINITE u /\
                    (!i:T. i IN u ==> a i IN ring_carrier l /\
                                      z i IN ring_carrier t)
                    ==> f(ring_sum t u (\i. ring_mul t (ht(a i)) (z i))) =
                        ring_sum l u (\i. ring_mul l (a i) (f(z i)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:T->L`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC [`i0:T`; `u:T->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:T->L`; `z:T->T`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_SUM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:T->L`; `z:T->T`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUM] THEN
    MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_SUM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    is_binary "SUBSET" (concl th))) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a y. (!i:T. i IN s ==> a i IN ring_carrier l) /\ y IN ring_carrier t
          ==> lam(ring_mul t (ring_sum t s (\i. ring_mul t ((ht:L->T)(a i)) i))
                    y) =
              ring_sum l s (\i. ring_mul l (a i) (lam(ring_mul t i y)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul t (ring_sum t s (\i. ring_mul t ((ht:L->T)(a i)) i)) y =
      ring_sum t s (\i. ring_mul t (ht(a i)) (ring_mul t i y))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sum t s (\i. ring_mul t (ring_mul t ((ht:L->T)(a i)) i) y)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
        ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_ASSOC]];
      FIRST_X_ASSUM(MP_TAC o SPEC `lam:T->L` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && name_of t = "FINITE"))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lam:T->L` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && name_of t = "ring_add"))
      (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_var t && name_of t = "lam")) (concl th) &&
       can (find_term (fun t -> is_const t && name_of t = "ring_sum"))
         (concl th)
    then LABEL_TAC "L1" th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t && name_of t = "ring_sum"))
         (concl th) &&
       not(can (find_term (fun t -> is_const t && name_of t = "FINITE"))
         (concl th)) &&
       not(can (find_term (fun t -> is_var t && name_of t = "lam")) (concl th))
    then LABEL_TAC "CO" th else NO_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:T` THEN STRIP_TAC THEN
    USE_THEN "CO" (X_CHOOSE_THEN `a:T->L` STRIP_ASSUME_TAC o
      C MP (ASSUME `(x:T) IN ring_carrier t`) o SPEC `x:T`) THEN
    SUBGOAL_THEN `!k:T. k IN s ==> (a:T->L) k = ring_0 l` ASSUME_TAC THENL
     [X_GEN_TAC `k:T` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(a:T->L) k = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`; `s:T->bool`;
                     `\i j. (lam:T->L)(ring_mul (t:T ring) i j)`; `a:T->L`]
        RING_DET_DEPENDENT_ROWS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL] THEN
        CONJ_TAC THENL [EXISTS_TAC `k:T` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `j:T` THEN DISCH_TAC THEN
        USE_THEN "L1" (MP_TAC o SPECL [`a:T->L`; `j:T`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `x:T`)) THEN
        ASM_SIMP_TAC[];
        DISCH_TAC THEN
        UNDISCH_TAC
         `ring_unit l (ring_det l s (\i j. (lam:T->L)
                        (ring_mul (t:T ring) i j)))` THEN
        ASM_REWRITE_TAC[RING_UNIT_0] THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]];
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:T`)) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sum (t:T ring) s (\i:T. ring_0 t)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism(l,t) (ht:L->T)`); RING_MUL_LZERO];
        REWRITE_TAC[RING_SUM_0]]];
    ALL_TAC] THEN
  X_GEN_TAC `g:T->L` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:T->L` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && name_of t = "ring_add"))
      (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ABBREV_TAC `D = ring_det l s (\i j. (lam:T->L)(ring_mul (t:T ring) i j))` THEN
  SUBGOAL_THEN `!i:T. i IN s ==> (g:T->L) i IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m j:T. m IN s /\ j IN s ==> (lam:T->L)(ring_mul t m j) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:L) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:T. j IN s
          ==> ring_sum l s
                (\m. ring_mul l
                       (ring_sum l s
                          (\i. ring_mul l ((g:T->L) i)
                                 (ring_cofactor l s
                                    (\i j. (lam:T->L)(ring_mul (t:T ring) i j))
                                    m i)))
                       (lam(ring_mul t m j))) =
              ring_mul l (g j) D`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:T` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `s:T->bool`;
                   `\i j. (lam:T->L)(ring_mul (t:T ring) i j)`]
      RING_DET_ADJUGATE_COLUMNS) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum l s
        (\i. ring_sum l s
               (\m. ring_mul l (ring_mul l ((g:T->L) i)
                      (ring_cofactor l s
                         (\i j. (lam:T->L)(ring_mul (t:T ring) i j)) m i))
                    (lam(ring_mul t m j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sum l s
          (\m. ring_sum l s
                 (\i. ring_mul l (ring_mul l ((g:T->L) i)
                        (ring_cofactor l s
                           (\i j. (lam:T->L)(ring_mul (t:T ring) i j)) m i))
                      (lam(ring_mul t m j))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:T` THEN DISCH_TAC THEN
        BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
        ASM_SIMP_TAC[RING_MUL; RING_COFACTOR];
        MP_TAC(BETA_RULE(ISPECL
         [`l:L ring`;
          `\m i. ring_mul l (ring_mul l ((g:T->L) i)
                     (ring_cofactor l s
                        (\i j. (lam:T->L)(ring_mul (t:T ring) i j)) m i))
                   (lam(ring_mul t m (j:T)))`;
          `s:T->bool`; `s:T->bool`] RING_SUM_SWAP)) THEN
        ASM_SIMP_TAC[RING_MUL; RING_COFACTOR] THEN
        DISCH_THEN ACCEPT_TAC];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sum l s (\i. if i = j then ring_mul l ((g:T->L) i) D
                                    else ring_0 l)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:T` THEN DISCH_TAC THEN
        BETA_TAC THEN
        MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC
         `ring_mul l ((g:T->L) i)
            (ring_sum l s
               (\m. ring_mul l
                      (ring_cofactor l s
                         (\i j. (lam:T->L)(ring_mul (t:T ring) i j)) m i)
                      (lam(ring_mul t m j))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC EQ_TRANS THEN
          EXISTS_TAC
           `ring_sum l s
              (\m. ring_mul l ((g:T->L) i)
                     (ring_mul l
                        (ring_cofactor l s
                           (\i j. (lam:T->L)(ring_mul (t:T ring) i j)) m i)
                        (lam(ring_mul t m j))))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:T` THEN DISCH_TAC THEN
            BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_COFACTOR];
            MATCH_MP_TAC RING_SUM_LMUL THEN
            ASM_SIMP_TAC[RING_MUL; RING_COFACTOR]];
          FIRST_X_ASSUM(MP_TAC o SPECL [`i:T`; `j:T`] o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                                     name_of t = "ring_cofactor"))
              (concl th))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]];
        REWRITE_TAC[RING_SUM_DELTA_GEN] THEN ASM_SIMP_TAC[RING_MUL]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = \m:T. ring_mul l (ring_inv l D)
                (ring_sum l s
                   (\i. ring_mul l ((g:T->L) i)
                          (ring_cofactor l s
                             (\i j. (lam:T->L)(ring_mul (t:T ring) i j))
                             m i)))` THEN
  SUBGOAL_THEN `!m:T. m IN s ==> (a:T->L) m IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUM];
    ALL_TAC] THEN
  EXISTS_TAC `ring_sum t s (\m. ring_mul t ((ht:L->T)((a:T->L) m)) m)` THEN
  REWRITE_TAC[RING_SUM] THEN
  SUBGOAL_THEN
   `!j:T. j IN s
          ==> lam(ring_mul t (ring_sum t s (\m. ring_mul t ((ht:L->T)(a m)) m))
                    j) = (g:T->L) j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:T` THEN DISCH_TAC THEN
    USE_THEN "L1" (MP_TAC o SPECL [`a:T->L`; `j:T`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_mul l (ring_inv l D)
        (ring_sum l s
           (\m. ring_mul l
                  (ring_sum l s
                     (\i. ring_mul l ((g:T->L) i)
                            (ring_cofactor l s
                               (\i j. (lam:T->L)(ring_mul (t:T ring) i j))
                               m i)))
                  (lam(ring_mul t m j))))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "a" THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sum l s
          (\m. ring_mul l (ring_inv l D)
                 (ring_mul l
                    (ring_sum l s
                       (\i. ring_mul l ((g:T->L) i)
                              (ring_cofactor l s
                                 (\i j. (lam:T->L)(ring_mul (t:T ring) i j))
                                 m i)))
                    (lam(ring_mul t m j))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `m:T` THEN DISCH_TAC THEN
        BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
        ASM_SIMP_TAC[RING_INV; RING_SUM];
        MATCH_MP_TAC RING_SUM_LMUL THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUM]];
      FIRST_X_ASSUM(MP_TAC o SPEC `j:T` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 name_of t = "ring_cofactor")) (concl th) &&
        can (find_term (fun t -> is_var t && name_of t = "D")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV] THEN
      ASM_SIMP_TAC[RING_MUL_SYM; RING_INV] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RINV;
                   RING_MUL_RID] THEN
      ASM_SIMP_TAC[RING_MUL_LINV; RING_MUL_RID]];
    ALL_TAC] THEN
  X_GEN_TAC `y:T` THEN DISCH_TAC THEN
  USE_THEN "CO" (X_CHOOSE_THEN `d:T->L` STRIP_ASSUME_TAC o
    C MP (ASSUME `(y:T) IN ring_carrier t`) o SPEC `y:T`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:T`)) THEN
  ABBREV_TAC `x = ring_sum t s (\m. ring_mul t ((ht:L->T)((a:T->L) m)) m)` THEN
  SUBGOAL_THEN `(x:T) IN ring_carrier t` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul t x (ring_sum t s (\j. ring_mul t ((ht:L->T)((d:T->L) j)) j)) =
    ring_sum t s (\j. ring_mul t (ht(d j)) (ring_mul t x j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum t s
       (\j. ring_mul t x (ring_mul t ((ht:L->T)((d:T->L) j)) j))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:T` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lam:T->L` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && name_of t = "FINITE"))
      (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
          [`s:T->bool`; `d:T->L`; `\j:T. ring_mul t x j`]) THEN
  ANTS_TAC THENL
    [ASM_SIMP_TAC[RING_MUL]; BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `g:T->L` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && name_of t = "FINITE"))
      (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:T->bool`; `d:T->L`; `\j:T. j`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:T` THEN DISCH_TAC THEN
  BETA_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let ALGEBRA_FUNCTIONAL_PAIRING_DET_NOT_IN_MAXIMAL = prove
 (`!(l:L ring) (t:T ring) ht s lam m.
        maximal_ideal l m /\ ring_homomorphism(l,t) ht /\ FINITE s /\
        module_basis l (algebra_module (l,t) ht) s /\
        module_homomorphism l (algebra_module (l,t) ht,ring_module l) lam /\
        (!c. (!b. b IN s ==> c b IN ring_carrier l) /\
             (?b. b IN s /\ ~(c b IN m))
             ==> ?y. y IN ring_carrier t /\
                     ~(lam(ring_mul t
                             (ring_sum t s (\b. ring_mul t (ht(c b)) b)) y)
                       IN m))
        ==> ~(ring_det l s (\i j. lam(ring_mul t i j)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:T->bool) SUBSET ring_carrier t` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis l (algebra_module (l,t) (ht:L->T)) s` THEN
    REWRITE_TAC[algebra_module; module_basis] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET o CONJUNCT1) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier t
        ==> ?c. (!b. b IN s ==> c b IN ring_carrier l) /\
                x = ring_sum t s (\b. ring_mul t ((ht:L->T) (c b)) b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:T` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `algebra_module (l,t) (ht:L->T)`; `s:T->bool`;
                   `x:T`] MODULE_BASIS_COORDINATES) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l) f
        ==> (!x. x IN ring_carrier t ==> f x IN ring_carrier l) /\
            f(ring_0 t) = ring_0 l /\
            (!x y. x IN ring_carrier t /\ y IN ring_carrier t
                   ==> f(ring_add t x y) = ring_add l (f x) (f y)) /\
            (!a x. a IN ring_carrier l /\ x IN ring_carrier t
                   ==> f(ring_mul t (ht a) x) = ring_mul l a (f x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[algebra_module; ring_module; module_homomorphism;
                group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. module_homomorphism l (algebra_module (l,t) (ht:L->T),ring_module l) f
        ==> !u a z. FINITE u /\
                    (!i:T. i IN u ==> a i IN ring_carrier l /\
                                      z i IN ring_carrier t)
                    ==> f(ring_sum t u (\i. ring_mul t (ht(a i)) (z i))) =
                        ring_sum l u (\i. ring_mul l (a i) (f(z i)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:T->L`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC [`i0:T`; `u:T->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:T->L`; `z:T->T`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_SUM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:T->L`; `z:T->T`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUM] THEN
    MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_SUM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    is_binary "SUBSET" (concl th))) THEN
  MP_TAC(ISPECL [`l:L ring`; `t:T ring`; `ht:L->T`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a y. (!i:T. i IN s ==> a i IN ring_carrier l) /\ y IN ring_carrier t
          ==> lam(ring_mul t (ring_sum t s (\i. ring_mul t ((ht:L->T)(a i)) i))
                    y) =
              ring_sum l s (\i. ring_mul l (a i) (lam(ring_mul t i y)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul t (ring_sum t s (\i. ring_mul t ((ht:L->T)(a i)) i)) y =
      ring_sum t s (\i. ring_mul t (ht(a i)) (ring_mul t i y))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sum t s (\i. ring_mul t (ring_mul t ((ht:L->T)(a i)) i) y)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
        ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_ASSOC]];
      FIRST_X_ASSUM(MP_TAC o SPEC `lam:T->L` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t && name_of t = "FINITE"))
          (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lam:T->L` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && name_of t = "ring_add"))
      (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_var t && name_of t = "lam")) (concl th) &&
       can (find_term (fun t -> is_const t && name_of t = "ring_sum"))
         (concl th) &&
       not(can (find_term (fun t -> is_var t && name_of t = "m")) (concl th))
    then LABEL_TAC "L1" th else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term (fun t -> is_const t && name_of t = "ring_sum"))
         (concl th) &&
       not(can (find_term (fun t -> is_const t && name_of t = "FINITE"))
         (concl th)) &&
       not(can (find_term (fun t -> is_var t && name_of t = "lam")) (concl th))
    then LABEL_TAC "CO" th else NO_TAC) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring l (m:L->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,quotient_ring l m) (ring_coset l (m:L->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:L. x IN ring_carrier l
          ==> (ring_coset l m x = ring_0(quotient_ring l m) <=> x IN m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:L. x IN ring_carrier l
          ==> ring_coset l m x IN ring_carrier(quotient_ring l (m:L->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `quotient_ring l (m:L->bool)`;
                   `ring_coset l (m:L->bool)`]
                     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m' j:T. m' IN s /\ j IN s ==> (lam:T->L)(ring_mul t m' j) IN
     ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det (quotient_ring l m) s
      (\i j. ring_coset l (m:L->bool) ((lam:T->L)(ring_mul (t:T ring) i j))) =
    ring_0 (quotient_ring l m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `quotient_ring l (m:L->bool)`;
                   `ring_coset l (m:L->bool)`; `s:T->bool`;
                   `\i j. (lam:T->L)(ring_mul (t:T ring) i j)`]
      RING_DET_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_DET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring l (m:L->bool)`; `s:T->bool`;
                 `\i j. ring_coset l (m:L->bool)
                          ((lam:T->L)(ring_mul (t:T ring) i j))`]
    RING_DET_EQ_0_ROWS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:T->L->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!b:T. ?x:L. b IN s ==> x IN ring_carrier l /\ ring_coset l m x = c b`
  MP_TAC THENL
   [X_GEN_TAC `b:T` THEN ASM_CASES_TAC `(b:T) IN s` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:T` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && name_of t = "quotient_ring"))
        (concl th) &&
      not(can (find_term (fun t -> is_const t && name_of t = "ring_sum"))
        (concl th)) &&
      can (find_term (fun t -> is_var t && name_of t = "c")) (concl th))) THEN
    ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:T->L` (LABEL_TAC "A"))] THEN
  SUBGOAL_THEN `!b:T. b IN s ==> (a:T->L) b IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "A" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:T->L` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_var t && name_of t = "m")) (concl th) &&
    can (find_term (fun t -> is_var t && name_of t = "lam")) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `i:T` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "A" (STRIP_ASSUME_TAC o C MP (ASSUME `(i:T) IN s`) o
      SPEC `i:T`) THEN
    UNDISCH_TAC `~((c:T->L->bool) i = ring_0 (quotient_ring l m))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `(c:T->L->bool) i`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:T` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> is_var t && name_of t = "y")) (concl th))) THEN
  REWRITE_TAC[] THEN
  USE_THEN "CO" (X_CHOOSE_THEN `d:T->L` STRIP_ASSUME_TAC o
    C MP (ASSUME `(y:T) IN ring_carrier t`) o SPEC `y:T`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:T`)) THEN
  ABBREV_TAC `x = ring_sum t s (\b. ring_mul t ((ht:L->T)((a:T->L) b)) b)` THEN
  SUBGOAL_THEN `(x:T) IN ring_carrier t` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:T. i IN s ==> (lam:T->L)(ring_mul t x i) IN ring_carrier l`
  ASSUME_TAC THENL
   [X_GEN_TAC `i':T` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul t x (i':T) IN ring_carrier t` MP_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul t x (ring_sum t s (\j. ring_mul t ((ht:L->T)((d:T->L) j)) j)) =
    ring_sum t s (\j. ring_mul t (ht(d j)) (ring_mul t x j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum t s
       (\j. ring_mul t x (ring_mul t ((ht:L->T)((d:T->L) j)) j))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:T` THEN DISCH_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `lam:T->L` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && name_of t = "FINITE"))
      (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
          [`s:T->bool`; `d:T->L`; `\j:T. ring_mul (t:T ring) x j`]) THEN
  ANTS_TAC THENL
    [ASM_SIMP_TAC[RING_MUL]; BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `!j:T. j IN s ==> (lam:T->L)(ring_mul t x j) IN m`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:T` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `(lam:T->L)(ring_mul t x j)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && name_of t = "ring_coset"))
          (concl th) &&
        not(can (find_term (fun t -> is_var t && name_of t = "lam"))
          (concl th)) &&
        can (find_term (fun t -> is_const t && name_of t = "ring_0"))
          (concl th) &&
        not(can (find_term (fun t -> is_var t && name_of t = "c"))
          (concl th)))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    EXPAND_TAC "x" THEN
    USE_THEN "L1" (MP_TAC o SPECL [`a:T->L`; `j:T`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\i:T. ring_mul l ((a:T->L) i) ((lam:T->L)(ring_mul t i j))`;
      `s:T->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
       `ring_homomorphism(l,quotient_ring l m)
         (ring_coset l (m:L->bool))`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:T` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_var t && name_of t = "c")) (concl th) &&
      can (find_term (fun t -> is_const t && name_of t = "ring_sum"))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i':T` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `quotient_ring l (m:L->bool)`;
                   `ring_coset l (m:L->bool)`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "A" (MP_TAC o SPEC `i':T`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:T` THEN DISCH_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[]);;
