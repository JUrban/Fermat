(* ========================================================================= *)
(* Galois descent of divisors under a constant field extension, with no new  *)
(* constant. For k perfect, k' an algebraically closed algebraic extension   *)
(* of k, l' = k'(l) with l and k' linearly disjoint, and G a group of        *)
(* semilinear automorphisms of l' fixing j(l) whose fixed field in k' is k,  *)
(* a G-invariant divisor of l' is the pullback of exactly one divisor of l.  *)
(*                                                                           *)
(* Route: G is transitive on the places of l' over a place v of l            *)
(* (CURVE_BASE_CHANGE_GALOIS_FIBRE_TRANSITIVE). Take t in v whose residue    *)
(* generates k(v) over k (curveconstgenus.ml's                               *)
(* CURVE_RESIDUE_FIELD_PRIMITIVE, k perfect); at a place w over v the value  *)
(* of j y is a polynomial over k evaluated at the value e_w of j t, and the  *)
(* values e_w are roots of the same polynomials over k. The orbit polynomial *)
(* of e_w under the base automorphisms of G has its coefficients in k        *)
(* (FIXED_FIELD_CONJUGATE_IN_ORBIT, through Library/galois.ml's              *)
(* RING_PRODUCT_X_MINUS_A_IN_FIXED_FIELD), so some g in G moves e_w1 to      *)
(* e_w2, and the uniqueness gives g w1 = w2. So d is constant on each fibre  *)
(* (CURVE_DIVISOR_IMAGE_APPLY); d0 takes that value at v, and                *)
(* CURVE_CONSTANT_EXTENSION_PULLBACK_AT (e = 1) gives the pullback of d0 and *)
(* its uniqueness, every fibre being nonempty                                *)
(* (CURVE_CONSTANT_EXTENSION_PLACE_OVER). No finite Galois subextension of   *)
(* k' is needed.                                                             *)
(*                                                                           *)
(* Every hypothesis of the main statement is used (the linear disjointness   *)
(* through CURVE_BASE_CHANGE_LINEARLY_DISJOINT_CONSTANTS).                   *)
(*                                                                           *)
(* The stabilizer theorem CURVE_DESCENT_PLACE_STABILIZER_FINITE: in the      *)
(* setting of CURVE_BASE_CHANGE_GALOIS_FIBRE_TRANSITIVE with Gal(k'/k)       *)
(* acting on l' by gal, every place p of l' has a subfield L of k', finite   *)
(* over i(k), whose fixer in Gal(k'/k) fixes p. Route: the comap v of p is a *)
(* place of l (l' is algebraic over j(l) since k' is algebraic over k: a     *)
(* local lemma); t in v has a residue generating k(v)                        *)
(* (CURVE_RESIDUE_FIELD_PRIMITIVE), e is the value of j t at p and L =       *)
(* i(k)(e), finite as e is algebraic over i(k); an s fixing e gives j t the  *)
(* value e at the place gal s . p over v as well, and the uniqueness half of *)
(* the transitivity proof gives gal s . p = p. It adds needs curvegalois.ml  *)
(* (galois_group of Library/galois.ml), no new file in the closure.          *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

needs "FLT/curveconstfibre.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curvegalois.ml";;

(* ------------------------------------------------------------------------- *)
(* Conjugates under a group of automorphisms with fixed field k              *)
(* ------------------------------------------------------------------------- *)

(* If the automorphisms in P fix i(k), their fixed field is i(k) and a is    *)
(* algebraic, then every b that is a root of each polynomial over k with     *)
(* root a is f(a) for some f in P: the orbit of a is finite (roots of the    *)
(* minimal polynomial), its polynomial has coefficients in i(k)              *)
(* (RING_PRODUCT_X_MINUS_A_IN_FIXED_FIELD) and b is a root of it             *)
let FIXED_FIELD_CONJUGATE_IN_ORBIT = prove
 (`!k k' (i:A->C) P a b.
        field_extension (k,k') i /\
        P subgroup_of symmetric_group(ring_carrier k') /\
        (!f. f IN P ==> ring_automorphism k' f) /\
        (!f c. f IN P /\ c IN ring_carrier k ==> f(i c) = i c) /\
        fixed_field k' P SUBSET IMAGE i (ring_carrier k) /\
        a IN ring_carrier k' /\ algebraic_over (k,k') i a /\
        b IN ring_carrier k' /\
        (!p. p IN ring_carrier(poly_ring k (:1)) /\
             poly_extend (k,k') i (\u:1. a) p = ring_0 k'
             ==> poly_extend (k,k') i (\u:1. b) p = ring_0 k')
        ==> ?f. f IN P /\ f a = b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "H" o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:(1->num)->A`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "fix" o REWRITE_RULE[IMP_IMP] o
    check (fun th -> is_forall(concl th) &&
                     length(fst(strip_forall(concl th))) = 2)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "field_extension")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[subgroup_of; SYMMETRIC_GROUP; SUBSET; IN_ELIM_THM] o
    check (fun th -> is_binary "subgroup_of" (concl th))) THEN
  ABBREV_TAC `t = {(f:C->C) a | f IN P}` THEN
  SUBGOAL_THEN `(t:C->bool) SUBSET ring_carrier k'` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:C) IN t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `I:C->C` THEN ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:C->C. f IN P ==> IMAGE f t = t` ASSUME_TAC THENL
   [X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:C` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:C` (CONJUNCTS_THEN2 SUBST1_TAC
        (X_CHOOSE_THEN `g:C->C` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `(f:C->C) o (g:C->C)` THEN ASM_SIMP_TAC[o_THM];
      DISCH_THEN(X_CHOOSE_THEN `g:C->C` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `inverse (f:C->C) (y:C)` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[PERMUTES_INVERSES];
        EXISTS_TAC `inverse (f:C->C) o (g:C->C)` THEN
        ASM_SIMP_TAC[o_THM]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `minimal_polynomial (k,k') (i:A->C) a IN ring_carrier(poly_ring k (:1)) /\
    ~(minimal_polynomial (k,k') (i:A->C) a = poly_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER; MINIMAL_POLYNOMIAL_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i:A->C) o minimal_polynomial (k,k') i a IN
    ring_carrier(poly_ring k' (:1)) /\
    ~((i:A->C) o minimal_polynomial (k,k') i a = poly_0 k')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`;
                     `minimal_polynomial (k,k') (i:A->C) a`]
        POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(t:C->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{y | y IN ring_carrier k' /\
                     poly_eval k' ((i:A->C) o minimal_polynomial(k,k') i a) y =
                     ring_0 k'}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `(i:A->C) o minimal_polynomial(k,k') i a`]
        POLY_ROOT_BOUND) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POLY_RING_CLAUSES];
      ALL_TAC] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`i:A->C`; `f:C->C`; `k:A ring`; `k':C ring`; `k':C ring`;
                   `a:C`] MINIMAL_POLYNOMIAL_VANISHES_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `(x:(1->num)->C) = y
      ==> poly_eval k' x (z:C) = ring_0 k'
          ==> poly_eval k' y z = ring_0 k'`) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `m:1->num` THEN
    USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `minimal_polynomial (k,k') (i:A->C) a IN
      ring_carrier(poly_ring k (:1))` THEN
    SIMP_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `P:(C->C)->bool`; `t:C->bool`]
    RING_PRODUCT_X_MINUS_A_IN_FIXED_FIELD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `t:C->bool`] RING_PRODUCT_X_MINUS_A) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  ABBREV_TAC `Q = ring_product (poly_ring k' (:1)) t
     (\z. poly_sub k' (poly_var k' one) (poly_const (k':C ring) z))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `(:1)`; `Q:(1->num)->C`]
    POLY_RING_MONOMORPHIC_PREIMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "H" (MP_TAC o SPEC `q:(1->num)->A`) THEN
  ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; GSYM poly_eval] THEN
  UNDISCH_TAC
   `{x | x IN ring_carrier k' /\ poly_eval k' Q x = ring_0 k'} =
    (t:C->bool)` THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `b:C` th) THEN MP_TAC(SPEC `a:C` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at a rational place of l' of a polynomial over k               *)
(* ------------------------------------------------------------------------- *)

(* At a rational place w of l' over k', evaluation commutes with             *)
(* substitution into a polynomial over k acting through h' o i               *)
let CURVE_EVAL_POLY_EXTEND_ALONG = prove
 (`!k k' l' (i:A->C) (h':C->D) w z p.
        ring_homomorphism (k,k') i /\ field_extension (k',l') h' /\
        curve_place (k',l') h' w /\ curve_place_degree (k',l') h' w = 1 /\
        z IN w /\ p IN ring_carrier(poly_ring k (:1))
        ==> poly_extend (k,l') (h' o i) (\u:1. z) p IN w /\
            curve_eval (k',l') h' w (poly_extend (k,l') (h' o i) (\u:1. z) p) =
            poly_extend (k,k') i (\u:1. curve_eval (k',l') h' w z) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (i:A->C) c IN ring_carrier k'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l' w) = (w:D->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,subring_generated l' w) ((h':C->D) o (i:A->C))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; SUBSET;
                    FORALL_IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `w:D->bool`;
                 `(h':C->D) o (i:A->C)`; `(:1)`; `(\u:1. z):1->D`;
                 `p:(1->num)->A`] POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subring_generated l' (w:D->bool)`;
                   `(h':C->D) o (i:A->C)`; `p:(1->num)->A`;
                   `(\u:1. z):1->D`] POLY_EXTEND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subring_generated l' (w:D->bool)`;
                 `k':C ring`; `(h':C->D) o (i:A->C)`; `(:1)`;
                 `(\u:1. z):1->D`; `curve_eval (k',l') (h':C->D) w`;
                 `p:(1->num)->A`] POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CURVE_EVAL_RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
  ASM_SIMP_TAC[o_THM; CURVE_EVAL_IN_CARRIER; CURVE_EVAL_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Maximal ideals and values over a fibre                                    *)
(* ------------------------------------------------------------------------- *)

(* at a rational place, x - h'(a) is in the maximal ideal iff x has value a  *)
let CURVE_EVAL_DEGREE_ONE_IDEAL_SUB = prove
 (`!k' l' (h':C->D) w x a.
        field_extension (k',l') h' /\ curve_place (k',l') h' w /\
        curve_place_degree (k',l') h' w = 1 /\ x IN w /\ a IN ring_carrier k'
        ==> (ring_sub l' x (h' a) IN
             {z | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))} <=>
             curve_eval (k',l') h' w x = a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `{z:D | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))}`;
                 `x:D`; `a:C`] CURVE_EVAL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(ISPECL [`l':D ring`; `w:D->bool`]
    VALUATION_SUBRING_IDEAL_SUB_SYM) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM SET_TAC[];
    MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `k':C ring` THEN
    ASM_REWRITE_TAC[]]);;

(* at a rational place, elements congruent modulo the maximal ideal have the *)
(* same value                                                                *)
let CURVE_EVAL_DEGREE_ONE_CONG = prove
 (`!k' l' (h':C->D) w x y.
        field_extension (k',l') h' /\ curve_place (k',l') h' w /\
        curve_place_degree (k',l') h' w = 1 /\ x IN w /\ y IN w /\
        ring_sub l' x y IN
        {z | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))}
        ==> curve_eval (k',l') h' w x = curve_eval (k',l') h' w y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `{z:D | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))}`;
                 `x:D`; `curve_eval (k',l') (h':C->D) w y`] CURVE_EVAL_EQ) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `{z:D | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))}`;
                 `y:D`; `curve_eval (k',l') (h':C->D) w y`] CURVE_EVAL_EQ) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN DISCH_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`l':D ring`; `w:D->bool`;
                 `{z:D | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))}`;
                 `(h':C->D)(curve_eval (k',l') h' w y)`; `x:D`; `y:D`]
    VALUATION_SUBRING_IDEAL_SUB_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `k':C ring` THEN
      ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      ASM SET_TAC[];
      ASM SET_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]);;

(* For a place w of l' over k' of degree 1 lying over v, t in v and          *)
(* polynomials gf y with y - gf y(t) in m_v: j y has value 0 at w iff y is   *)
(* in m_v, j(p(t)) has value p(e) with e the value of j t, and so j y has    *)
(* value (gf y)(e)                                                           *)
let CURVE_BASE_CHANGE_FIBRE_EVAL_POLY = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v w t gf.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        curve_place (k',l') h' w /\ curve_place_degree (k',l') h' w = 1 /\
        {y | y IN ring_carrier l /\ j y IN w} = v /\ t IN v /\
        (!y. y IN v
             ==> gf y IN ring_carrier(poly_ring k (:1)) /\
                 ring_sub l y (poly_extend (k,l) h (\u:1. t) (gf y)) IN
                 {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))})
        ==> (!y. y IN v
                 ==> (curve_eval (k',l') h' w (j y) = ring_0 k' <=>
                      y IN {z | z IN v /\
                                (z = ring_0 l \/ ~(ring_inv l z IN v))})) /\
            (!p. p IN ring_carrier(poly_ring k (:1))
                 ==> poly_extend (k,l) h (\u:1. t) p IN v /\
                     curve_eval (k',l') h' w
                      (j(poly_extend (k,l) h (\u:1. t) p)) =
                     poly_extend (k,k') i
                      (\u:1. curve_eval (k',l') h' w (j t)) p) /\
            (!y. y IN v
                 ==> curve_eval (k',l') h' w (j y) =
                     poly_extend (k,k') i
                      (\u:1. curve_eval (k',l') h' w (j t)) (gf y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "gf" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `gf:B->(1->num)->A`)) (concl th))) THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (k',l') (h':C->D) /\
    ring_monomorphism (l,l') (j:B->D) /\ ring_homomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k',l') (h':C->D) w`)) THEN
  SUBGOAL_THEN
   `(!y. y IN v ==> y IN ring_carrier l /\ (j:B->D) y IN w) /\
    (!y. y IN ring_carrier l /\ (j:B->D) y IN w ==> y IN v)`
  (CONJUNCTS_THEN2 (LABEL_TAC "vimp") (LABEL_TAC "vin")) THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) o check
     (fun th -> is_eq(concl th) && rhs(concl th) = `v:B->bool`));
    ALL_TAC] THEN
  USE_THEN "vimp" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN v`))) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l
        ==> ((j:B->D) y IN
             {z | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))} <=>
             y IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))})`
  (LABEL_TAC "id") THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC CURVE_PLACE_LIES_OVER_IDEAL THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [USE_THEN "vin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "vimp" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(z:B) IN v`)])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> (j:B->D)(poly_extend (k,l) (h:A->B) (\u:1. t) p) =
            poly_extend (k,l') ((h':C->D) o (i:A->C)) (\u:1. j t) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `(:1)`;
                   `(\u:1. t):1->B`; `j:B->D`; `p:(1->num)->A`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[o_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> poly_extend (k,l) h (\u:1. t) p IN v /\
            curve_eval (k',l') h' w
             ((j:B->D)(poly_extend (k,l) (h:A->B) (\u:1. t) p)) =
            poly_extend (k,k') (i:A->C)
             (\u:1. curve_eval (k',l') (h':C->D) w (j t)) p`
  (LABEL_TAC "pol") THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `i:A->C`;
                   `h':C->D`; `w:D->bool`; `(j:B->D) t`; `p:(1->num)->A`]
      CURVE_EVAL_POLY_EXTEND_ALONG) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN USE_THEN "vin" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN v
        ==> (curve_eval (k',l') (h':C->D) w ((j:B->D) y) = ring_0 k' <=>
             y IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "vimp" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:B) IN v`))) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `(j:B->D) y`; `ring_0 k':C`]
                       CURVE_EVAL_DEGREE_ONE_IDEAL_SUB) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> concl th = `ring_homomorphism (k',l') (h':C->D)`)) THEN
    SUBGOAL_THEN `(j:B->D) y IN ring_carrier l'` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  USE_THEN "gf" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:B) IN v`))) THEN
  USE_THEN "pol" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(gf:B->(1->num)->A) y IN ring_carrier(poly_ring k (:1))`))) THEN
  ABBREV_TAC `z = poly_extend (k,l) (h:A->B) (\u:1. t) (gf (y:B))` THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CURVE_EVAL_DEGREE_ONE_CONG THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "vimp" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:B) IN v`))) THEN
  USE_THEN "vimp" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(z:B) IN v`))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_sub l (y:B) z IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:B`; `z:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "id" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `ring_sub l y (z:B) IN ring_carrier l`)]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The base automorphisms of a group of semilinear automorphisms             *)
(* ------------------------------------------------------------------------- *)

(* the second components of a subgroup of semilinear automorphisms form a    *)
(* group of permutations of the base                                         *)
let CURVE_SEMILINEAR_SND_SUBGROUP = prove
 (`!k l (h:A->B) G.
        G subgroup_of curve_semilinear_group (k,l) h
        ==> IMAGE SND G subgroup_of symmetric_group(ring_carrier k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; SYMMETRIC_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; CURVE_SEMILINEAR_GROUP] THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

(* the base automorphism of g fixes i(k) when g fixes j(l) and j h = h' i    *)
let CURVE_SEMILINEAR_SND_FIX_BASE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) G g c.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        G subgroup_of curve_semilinear_group (k',l') h' /\
        (!g x. g IN G /\ x IN ring_carrier l ==> FST g (j x) = j x) /\
        g IN G /\ c IN ring_carrier k
        ==> SND g (i c) = i c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:(D->D)#(C->C)) IN group_carrier(curve_semilinear_group (k',l') h')`
  MP_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i:A->C) c IN ring_carrier k' /\ (h:A->B) c IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SND (g:(D->D)#(C->C)) ((i:A->C) c) IN ring_carrier k'`
  ASSUME_TAC THENL [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism] o
    MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM o check (fun th ->
      concl th = `field_extension (k',l') (h':C->D)`)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FST (g:(D->D)#(C->C)) ((h':C->D)((i:A->C) c)) = h'(SND g (i c))`
  (SUBST1_TAC o SYM) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(h':C->D)((i:A->C) c) = (j:B->D)((h:A->B) c)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* G is transitive on the places of l' over a place of l                     *)
(* ------------------------------------------------------------------------- *)

(* With constants k for l: for places w1, w2 of l' over the same v, take t   *)
(* in v whose residue generates k(v) (k perfect); the values a1, a2 of j t   *)
(* at w1 and w2 are roots of the same polynomials over k, so some g in G has *)
(* SND g a1 = a2 (FIXED_FIELD_CONJUGATE_IN_ORBIT); then g w1 and w2 give     *)
(* every j y (y in v) the same value, and the uniqueness gives g w1 = w2     *)
let CURVE_BASE_CHANGE_GALOIS_FIBRE_TRANSITIVE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) G w1 w2.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraically_closed_field k' /\
        algebraic_extension (k,k') i /\ algebraic_extension (l,l') j /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        G subgroup_of curve_semilinear_group (k',l') h' /\
        (!g x. g IN G /\ x IN ring_carrier l ==> FST g (j x) = j x) /\
        (!a. a IN ring_carrier k' /\ (!g. g IN G ==> SND g a = a)
             ==> a IN IMAGE i (ring_carrier k)) /\
        curve_place (k',l') h' w1 /\ curve_place (k',l') h' w2 /\
        {y | y IN ring_carrier l /\ j y IN w2} =
        {y | y IN ring_carrier l /\ j y IN w1}
        ==> ?g. g IN G /\ IMAGE (FST g) w1 = w2`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "gk" o check (fun th ->
    is_forall(concl th) && type_of(fst(dest_forall(concl th))) = `:C`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "g0" o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:(D->D)#(C->C)`)) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\ ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (k',l') (h':C->D) /\
    ring_monomorphism (l,l') (j:B->D) /\ ring_homomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->D) y IN w1}` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                   `w1:D->bool`] CURVE_PLACE_RESTRICT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACE THEN
    MAP_EVERY EXISTS_TAC [`k':C ring`; `h':C->D`; `i:A->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_BASE_CHANGE_FIBRE_CARD_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "uniq" o ONCE_REWRITE_RULE[GSYM I_THM]))) THEN
  SUBGOAL_THEN `~(curve_place_degree (k,l) (h:A->B) v = 0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(dest_const(rator(lhs(concl th)))) = "CARD")) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `w1:D->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_RESIDUE_FIELD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B->(1->num)->A` (LABEL_TAC "gf") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w
        ==> curve_place_degree (k',l') h' w = 1`
  (LABEL_TAC "deg1") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o MATCH_MP CURVE_OVER_IMP o
      check (fun th -> concl th = `curve_over (k',l') (h':C->D)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (h':C->D) w /\
        {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v
        ==> (!y. y IN v
                 ==> (curve_eval (k',l') h' w (j y) = ring_0 k' <=>
                      y IN {z | z IN v /\
                                (z = ring_0 l \/ ~(ring_inv l z IN v))})) /\
            (!p. p IN ring_carrier(poly_ring k (:1))
                 ==> poly_extend (k,l) (h:A->B) (\u:1. t) p IN v /\
                     curve_eval (k',l') h' w
                      (j(poly_extend (k,l) h (\u:1. t) p)) =
                     poly_extend (k,k') (i:A->C)
                      (\u:1. curve_eval (k',l') h' w (j t)) p) /\
            (!y. y IN v
                 ==> curve_eval (k',l') h' w (j y) =
                     poly_extend (k,k') i
                      (\u:1. curve_eval (k',l') h' w (j t))
                      ((gf:B->(1->num)->A) y))`
  (LABEL_TAC "fe") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CURVE_BASE_CHANGE_FIBRE_EVAL_POLY
       THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`;
                 `IMAGE SND (G:(D->D)#(C->C)->bool)`;
                 `curve_eval (k',l') (h':C->D) w1 ((j:B->D) t)`;
                 `curve_eval (k',l') (h':C->D) w2 ((j:B->D) t)`]
    FIXED_FIELD_CONJUGATE_IN_ORBIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                     `G:(D->D)#(C->C)->bool`]
        CURVE_SEMILINEAR_SND_SUBGROUP) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:(D->D)#(C->C)` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(g:(D->D)#(C->C)) IN group_carrier(curve_semilinear_group (k',l') h')`
      MP_TAC THENL
       [ASM_SMT_TAC[subgroup_of; SUBSET];
        SIMP_TAC[IN_CURVE_SEMILINEAR_GROUP]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:(D->D)#(C->C)` THEN DISCH_TAC THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
        `h':C->D`; `i:A->C`; `j:B->D`; `G:(D->D)#(C->C)->bool`]
       CURVE_SEMILINEAR_SND_FIX_BASE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_FIXED_FIELD; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:C` THEN STRIP_TAC THEN USE_THEN "gk" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `algebraic_extension (k,k') (i:A->C)` THEN
      REWRITE_TAC[algebraic_extension] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `curve_place (k',l') (h':C->D) w1 /\
        {y | y IN ring_carrier l /\ (j:B->D) y IN w1} = v`
      (fun th -> USE_THEN "fe" (CONJUNCTS_THEN2 (LABEL_TAC "z1")
         (CONJUNCTS_THEN2 (LABEL_TAC "p1") (K ALL_TAC)) o
         C MATCH_MP th)) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_place (k',l') (h':C->D) w2 /\
        {y | y IN ring_carrier l /\ (j:B->D) y IN w2} = v`
      (fun th -> USE_THEN "fe" (CONJUNCTS_THEN2 (LABEL_TAC "z2")
         (CONJUNCTS_THEN2 (LABEL_TAC "p2") (K ALL_TAC)) o
         C MATCH_MP th)) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "p1" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))`))) THEN
      USE_THEN "p2" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(p:(1->num)->A) IN ring_carrier(poly_ring k (:1))`))) THEN
      ABBREV_TAC `y = poly_extend (k,l) (h:A->B) (\u:1. t) p` THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        rator(lhs(concl th)) = `curve_eval (k',l') (h':C->D) w2`)) THEN
      USE_THEN "z2" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(y:B) IN v`)]) THEN
      USE_THEN "z1" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(y:B) IN v`))]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(D->D)#(C->C)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:(D->D)#(C->C)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(g:(D->D)#(C->C)) IN group_carrier(curve_semilinear_group (k',l') h')`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> is_binary "subgroup_of" (concl th))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l /\ (j:B->D) t IN w1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(t:B) IN {y | y IN ring_carrier l /\ (j:B->D) y IN w1}`
    MP_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k',l') (h':C->D) (IMAGE (FST(g:(D->D)#(C->C))) w1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
    EXISTS_TAC `SND(g:(D->D)#(C->C))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier l /\
         (j:B->D) y IN IMAGE (FST(g:(D->D)#(C->C))) w1} = v`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `{y | y IN ring_carrier l /\ (j:B->D) y IN w1}` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                         `FST(g:(D->D)#(C->C))`; `w1:D->bool`]
      CURVE_PLACE_RESTRICT_GALOIS) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
      concl th = `curve_place (k',l') (h':C->D) w1`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FST (g:(D->D)#(C->C)) ((j:B->D) t) = j t` ASSUME_TAC THENL
   [USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k',l') (h':C->D) (IMAGE (FST(g:(D->D)#(C->C))) w1)
     ((j:B->D) t) =
    curve_eval (k',l') h' w2 (j t)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `SND(g:(D->D)#(C->C))`)) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                   `FST(g:(D->D)#(C->C))`; `SND(g:(D->D)#(C->C))`;
                   `w1:D->bool`; `(j:B->D) t`] CURVE_EVAL_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "deg1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o CONJUNCT1 o
        CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o MATCH_MP CURVE_PLACE_IMP o
        check (fun th -> concl th = `curve_place (k',l') (h':C->D) w1`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "uniq" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`f:B`; `a:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `(f:B) IN {y | y IN ring_carrier l /\
                  (j:B->D) y IN IMAGE (FST(g:(D->D)#(C->C))) w1} /\
    f IN {y | y IN ring_carrier l /\ j y IN w2}`
  MP_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k',l') (h':C->D) (IMAGE (FST(g:(D->D)#(C->C))) w1)
     ((j:B->D) f) =
    curve_eval (k',l') h' w2 (j f)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `curve_place (k',l') (h':C->D) (IMAGE (FST(g:(D->D)#(C->C))) w1) /\
      {y | y IN ring_carrier l /\ (j:B->D) y IN IMAGE (FST g) w1} = v`
    (fun th -> USE_THEN "fe" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
                              C MATCH_MP th)) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(f:B) IN v`)]) THEN
    SUBGOAL_THEN
     `curve_place (k',l') (h':C->D) w2 /\
      {y | y IN ring_carrier l /\ (j:B->D) y IN w2} = v`
    (fun th -> USE_THEN "fe" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
                              C MATCH_MP th)) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(f:B) IN v`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place_degree (k',l') (h':C->D)
      (IMAGE (FST(g:(D->D)#(C->C))) w1) = 1 /\
    curve_place_degree (k',l') h' w2 = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "deg1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w2:D->bool`;
                 `(j:B->D) f`; `a:C`] CURVE_EVAL_DEGREE_ONE_IDEAL_SUB) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                 `IMAGE (FST(g:(D->D)#(C->C))) w1`; `(j:B->D) f`; `a:C`]
    CURVE_EVAL_DEGREE_ONE_IDEAL_SUB) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Galois-invariant divisors are pullbacks                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_DIVISOR_GALOIS_DESCENT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) G d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraically_closed_field k' /\
        algebraic_extension (k,k') i /\ algebraic_extension (l,l') j /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        (!n (b:num->B) (c:num->C).
           (!m. m < n ==> b m IN ring_carrier l /\ c m IN ring_carrier k') /\
           (!c0. (!m. m < n ==> c0 m IN ring_carrier k) /\
                 ring_sum l {m | m < n} (\m. ring_mul l (h(c0 m)) (b m)) =
                 ring_0 l
                 ==> !m. m < n ==> c0 m = ring_0 k) /\
           ring_sum l' {m | m < n} (\m. ring_mul l' (h'(c m)) (j(b m))) =
           ring_0 l'
           ==> !m. m < n ==> c m = ring_0 k') /\
        G subgroup_of curve_semilinear_group (k',l') h' /\
        (!g x. g IN G /\ x IN ring_carrier l ==> FST g (j x) = j x) /\
        (!a. a IN ring_carrier k' /\ (!g. g IN G ==> SND g a = a)
             ==> a IN IMAGE i (ring_carrier k)) /\
        d IN group_carrier(free_abelian_group
                           {w | curve_place (k',l') h' w}) /\
        (!g. g IN G ==> frag_extend (frag_of o IMAGE (FST g)) d = d)
        ==> ?!d0. d0 IN group_carrier
                         (free_abelian_group {v | curve_place (k,l) h v}) /\
                  curve_divisor_pullback (k,l,l') h j d0 = d`,
REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "ld" o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:num`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "dinv" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "frag_extend"))
        (concl th))) THEN
SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\ ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (k',l') (h':C->D) /\
    ring_monomorphism (l,l') (j:B->D) /\ ring_homomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
SUBGOAL_THEN `curve_lspace (k,l) (h:A->B) frag_0 = IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
      CURVE_BASE_CHANGE_LINEARLY_DISJOINT_CONSTANTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN `separable_extension (k,k') (i:A->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k',l') (h':C->D)` ASSUME_TAC
  THENL [ASM_SMT_TAC[CURVE_OVER_IMP]; ALL_TAC] THEN
SUBGOAL_THEN
   `subring_generated l'
     (IMAGE (j:B->D) (ring_carrier l) UNION
      IMAGE (h':C->D) (ring_carrier k')) =
    l'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l':D ring`;
                   `IMAGE (j:B->D) (ring_carrier l) UNION
                    IMAGE (h':C->D) (ring_carrier k')`]
      SUBRING_EQ_SUBFIELD_GENERATED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`]
        FIELD_ALGEBRAIC_EXTENSION) THEN
      ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
      DISCH_TAC THEN
      UNDISCH_TAC `algebraic_extension (l,l') (j:B->D)` THEN
      REWRITE_TAC[algebraic_extension] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `k':C ring` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[UNION_COMM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!y. algebraic_over (k,l) (h:A->B) y ==> y IN IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`]
      CURVE_CONSTANTS_BASE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!v. curve_place (k,l) (h:A->B) v
        ==> ?w. curve_place (k',l') (h':C->D) w /\
                {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v`
  MP_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `l:B ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `I:B->B`; `j:B->D`; `v:B->bool`]
      CURVE_CONSTANT_EXTENSION_PLACE_OVER) THEN
    ASM_REWRITE_TAC[I_THM; I_O_ID; FIELD_EXTENSION_REFL];
    DISCH_THEN(X_CHOOSE_THEN `lw:(B->bool)->(D->bool)` (LABEL_TAC "lw") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
SUBGOAL_THEN
   `!d0 w. curve_place (k',l') (h':C->D) w
           ==> dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d0)
                 w =
               dest_frag d0 {y | y IN ring_carrier l /\ j y IN w}`
  (LABEL_TAC "pb") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PULLBACK_AT THEN
    MAP_EVERY EXISTS_TAC [`k':C ring`; `h':C->D`; `i:A->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!d0. curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d0 IN
         group_carrier
          (free_abelian_group {w | curve_place (k',l') (h':C->D) w})`
  (LABEL_TAC "pbmem") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `{w | curve_place (k',l') (h':C->D) w} =
      {w | curve_place (k,l') ((j:B->D) o (h:A->B)) w}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:D->bool` THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACES_SAME THEN
      EXISTS_TAC `i:A->C` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                     `d0:(B->bool)frag`] CURVE_CONSTANT_EXTENSION_PULLBACK)
                         THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!w1 w2. curve_place (k',l') (h':C->D) w1 /\ curve_place (k',l') h' w2 /\
            {y | y IN ring_carrier l /\ (j:B->D) y IN w2} =
            {y | y IN ring_carrier l /\ j y IN w1}
            ==> dest_frag (d:(D->bool)frag) w2 = dest_frag d w1`
  (LABEL_TAC "const") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `G:(D->D)#(C->C)->bool`; `w1:D->bool`; `w2:D->bool`]
      CURVE_BASE_CHANGE_GALOIS_FIBRE_TRANSITIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:(D->D)#(C->C)`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    SUBGOAL_THEN `ring_automorphism l' (FST(g:(D->D)#(C->C)))` ASSUME_TAC
    THENL
     [SUBGOAL_THEN
       `(g:(D->D)#(C->C)) IN
        group_carrier(curve_semilinear_group (k',l') h')`
      MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of] o
          check (fun th -> is_binary "subgroup_of" (concl th))) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[IN_CURVE_SEMILINEAR_GROUP]];
      ALL_TAC] THEN
    USE_THEN "dinv" (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
      [GSYM(MATCH_MP th (ASSUME `(g:(D->D)#(C->C)) IN G`))]) THEN
    MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      CURVE_DIVISOR_IMAGE_APPLY) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
ABBREV_TAC
   `d0 = mk_frag (\v. if curve_place (k,l) (h:A->B) v
                      then dest_frag (d:(D->bool)frag)
                            ((lw:(B->bool)->(D->bool)) v)
                      else &0)` THEN
  SUBGOAL_THEN
   `dest_frag (d0:(B->bool)frag) =
    (\v. if curve_place (k,l) (h:A->B) v
         then dest_frag (d:(D->bool)frag) ((lw:(B->bool)->(D->bool)) v)
         else &0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\w. {y | y IN ring_carrier l /\ (j:B->D) y IN w})
            (frag_support (d:(D->bool)frag))` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE; frag_support] THEN
    X_GEN_TAC `v:B->bool` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN EXISTS_TAC `(lw:(B->bool)->(D->bool)) v` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "lw" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `curve_place (k,l) (h:A->B) v`)]);
    ALL_TAC] THEN
SUBGOAL_THEN
   `(d0:(B->bool)frag) IN
    group_carrier(free_abelian_group {v | curve_place (k,l) (h:A->B) v})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    X_GEN_TAC `v:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      CURVE_DIVISOR_EQ) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    USE_THEN "pb" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `curve_place (k',l') (h':C->D) w`)]) THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) {y | y IN ring_carrier l /\ (j:B->D) y IN w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                     `w:D->bool`] CURVE_PLACE_RESTRICT) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_PLACE THEN
      MAP_EVERY EXISTS_TAC [`k':C ring`; `h':C->D`; `i:A->C`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "lw" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `curve_place (k,l) (h:A->B)
                {y | y IN ring_carrier l /\ (j:B->D) y IN w}`))) THEN
    USE_THEN "const" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`d1:(B->bool)frag`; `d2:(B->bool)frag`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_DIVISOR_EQ) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    USE_THEN "lw" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `curve_place (k,l) (h:A->B) v`))) THEN
    REMOVE_THEN "pb" (fun th ->
      MP_TAC(MATCH_MP (SPEC `d1:(B->bool)frag` th)
        (ASSUME `curve_place (k',l') (h':C->D)
                  ((lw:(B->bool)->(D->bool)) v)`)) THEN
      MP_TAC(MATCH_MP (SPEC `d2:(B->bool)frag` th)
        (ASSUME `curve_place (k',l') (h':C->D)
                  ((lw:(B->bool)->(D->bool)) v)`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;
