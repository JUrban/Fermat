(* ========================================================================= *)
(* Abel's theorem and the period lattice of a compact complex curve, from    *)
(* the inverse of the Abel-Jacobi map.                                       *)
(*                                                                           *)
(* Let b 0, .., b (n - 1) be a basis of the regular differentials of the     *)
(* curve (so n is the genus), and let Psi be a homomorphism from C^n (the    *)
(* product group of n copies of the additive group of the complex numbers)   *)
(* to the group of divisor classes of degree 0 that sends a difference of    *)
(* primitives of the b i, read in a small chart ball at any place, to the    *)
(* class of the difference of the two points (CURVE_ABEL_INVERSE gives such  *)
(* a Psi for n > 0). Then:                                                   *)
(*                                                                           *)
(*   CURVE_ABEL_INVERSE_NEIGHBOURHOOD: the same on an open set of the curve: *)
(*     every place has a neighbourhood W such that Psi of the difference of  *)
(*     given primitives at two points of W is the class of the difference of *)
(*     the points.                                                           *)
(*   CURVE_ABEL_INVERSE_ONTO: Psi is onto. (The relation "the class of       *)
(*     v - v' is a value of Psi" is an equivalence relation on the places    *)
(*     with open classes, the curve is connected, and the classes of the     *)
(*     differences of two places generate the group.)                        *)
(*   CURVE_ABEL_INVERSE_PATH_INTEGRAL: Psi of the vector of the integrals of *)
(*     the b i along a path is the class of the end point minus the start    *)
(*     point. (The same argument on the unit interval; no subdivision of     *)
(*     the path.)                                                            *)
(*   CURVE_ABEL_INVERSE_PERIODS: Psi is trivial on the period lattice.       *)
(*                                                                           *)
(* and for the curve itself:                                                 *)
(*                                                                           *)
(*   CURVE_ABEL_INVERSE_KERNEL: for n > 0 there is such a Psi that is an     *)
(*     epimorphism with the period lattice as its kernel, one to one near    *)
(*     0, with the Abel-Jacobi map as its inverse modulo the lattice.        *)
(*   CURVE_PERIOD_LATTICE_DISCRETE: the period lattice has no element other  *)
(*     than 0 with all coordinates of norm below some r0 > 0.                *)
(*   CURVE_ABEL_JACOBI_DIV_LATTICE_IMP_PRINCIPAL: the converse of Abel's     *)
(*     theorem: a divisor of degree 0 whose Abel-Jacobi image lies in the    *)
(*     period lattice is principal.                                          *)
(*   CURVE_ABEL_THEOREM: with the direct part, a divisor of degree 0 is      *)
(*     principal exactly when its Abel-Jacobi image lies in the lattice.     *)
(*   CURVE_PIC0_ISOMORPHIC_PERIOD_LATTICE_QUOTIENT: the group of divisor     *)
(*     classes of degree 0 is isomorphic to C^n modulo the period lattice.   *)
(*   CURVE_PERIOD_LATTICE_REAL_BASIS: the period lattice has 2 n elements    *)
(*     that are a real basis of C^n and whose integer combinations are the   *)
(*     lattice (a discrete subgroup that spans C^n over the reals).          *)
(*                                                                           *)
(* For n = 0 the group of classes is trivial (CURVE_PRINCIPAL_OF_GENUS_ZERO) *)
(* and C^0 is a point.                                                       *)
(*                                                                           *)
(* The first section holds general lemmas: an equivalence relation with open *)
(* classes on a connected space has one class                                *)
(* (CONNECTED_SPACE_EQUIVALENCE_RELATION,                                    *)
(* REAL_INTERVAL_EQUIVALENCE_RELATION); finitely many primitives along a     *)
(* path have common local data (CURVE_PRIMITIVE_ALONG_FINITE_FAMILY);        *)
(* classes of differences of places multiply                                 *)
(* (CURVE_PIC0_PLACE_DIFFERENCE_MUL, CURVE_PIC0_CLASS_ZERO); two lemmas on   *)
(* the group C^k (COMPLEX_PRODUCT_HOMOMORPHISM_RESTRICTION_ADD,              *)
(* COMPLEX_PRODUCT_SUBGROUP_DIFFERENCE).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

let curveabelperiods_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curveabeladditive.ml";;
type_invention_error := false;;
needs "FLT/curvepic0.ml";;
type_invention_error := false;;
needs "ANT/discrete_subgroups.ml";;
needs "Multivariate/metric_lemmas.ml";;

let curveabelperiods_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)


(* ------------------------------------------------------------------------- *)
(* An equivalence relation with open classes on a connected space has one    *)
(* class; the same on a closed real interval.                                *)
(* ------------------------------------------------------------------------- *)

let CONNECTED_SPACE_EQUIVALENCE_RELATION = prove
 (`!(top:A topology) (R:A->A->bool).
        connected_space top /\
        (!x y. R x y ==> R y x) /\
        (!x y z. R x y /\ R y z ==> R x z) /\
        (!a. a IN topspace top
             ==> ?t. open_in top t /\ a IN t /\ !x. x IN t ==> R a x)
        ==> !a b. a IN topspace top /\ b IN topspace top ==> R a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONNECTED_SPACE_CLOPEN_IN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "con") (CONJUNCTS_THEN2
   (LABEL_TAC "sym") (CONJUNCTS_THEN2 (LABEL_TAC "tra") (LABEL_TAC "loc"))))
  THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b0:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(R:A->A->bool) a a` ASSUME_TAC THENL
   [USE_THEN "loc" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(a:A) IN topspace top`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "con" (MP_TAC o SPEC
   `{b:A | b IN topspace top /\ (R:A->A->bool) a b}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[closed_in; SUBSET_RESTRICT] THEN CONJ_TAC THEN
    ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM;
                TAUT `p /\ ~(p /\ q) <=> p /\ ~q`] THEN
    X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    USE_THEN "loc" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(b:A) IN topspace top`))) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "nb"))) THEN
    ASM_REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(c:A) IN topspace top` ASSUME_TAC THENL
      [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
       REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
       FIRST_ASSUM ACCEPT_TAC;
       ASM_REWRITE_TAC[]]) THEN
    USE_THEN "nb" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(c:A) IN t`))) THENL
     [USE_THEN "tra" MATCH_MP_TAC THEN EXISTS_TAC `b:A` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~((R:A->A->bool) a b)` THEN
      REWRITE_TAC[] THEN USE_THEN "tra" MATCH_MP_TAC THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THENL
   [DISCH_THEN(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `b0:A`) THEN ASM_REWRITE_TAC[]]);;

let REAL_INTERVAL_EQUIVALENCE_RELATION = prove
 (`!(R:real->real->bool) a b.
        (!s t. R s t ==> R t s) /\
        (!s t u. R s t /\ R t u ==> R s u) /\
        (!s. s IN real_interval[a,b]
             ==> ?d. &0 < d /\
                     !t. t IN real_interval[a,b] /\ abs(t - s) < d
                         ==> R s t)
        ==> !s t. s IN real_interval[a,b] /\ t IN real_interval[a,b]
                  ==> R s t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sym") (CONJUNCTS_THEN2
   (LABEL_TAC "tra") (LABEL_TAC "loc"))) THEN
  MP_TAC(ISPECL
   [`subtopology euclideanreal (real_interval[a,b])`; `R:real->real->bool`]
   CONNECTED_SPACE_EQUIVALENCE_RELATION) THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REWRITE_RULE[connected_in]
    CONNECTED_IN_EUCLIDEANREAL_INTERVAL] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sym" ACCEPT_TAC; USE_THEN "tra" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  USE_THEN "loc" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `s IN real_interval[a,b]`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "nb"))) THEN
  EXISTS_TAC `real_interval(s - d,s + d) INTER real_interval[a,b]` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `real_interval(s - d,s + d)` THEN
    REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL];
    REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    UNDISCH_TAC `&0 < (d:real)` THEN REAL_ARITH_TAC;
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    USE_THEN "nb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `t IN real_interval(s - d,s + d)` THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Finitely many primitives along one path have, at every point of the path, *)
(* local primitives on one chart ball that give them on one interval.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_PRIMITIVE_ALONG_FINITE_FAMILY = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (s:K->bool)
    (om:K->(B->B)->bool) (gam:real->B->bool) (pr:K->real->complex) t0.
        FINITE s /\
        (!j. j IN s
             ==> curve_primitive_along l h (tp,src,cmap,cinv) (om j) gam
                  (pr j)) /\
        t0 IN real_interval[&0,&1]
        ==> ?prim e d.
              &0 < e /\ &0 < d /\
              (!j z. j IN s /\ norm(z - cmap (gam t0) (gam t0)) < e
                     ==> (prim j has_complex_derivative
                          curve_read_differential l h (tp,src,cmap,cinv)
                            (gam t0) (om j) z) (at z)) /\
              (!j t. j IN s /\ t IN real_interval[&0,&1] /\ abs(t - t0) < d
                     ==> pr j t = prim j (cmap (gam t0) (gam t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_primitive_along] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))
  THEN
  DISCH_THEN(MP_TAC o GEN `j:K` o DISCH `(j:K) IN s` o SPEC `t0:real` o
             UNDISCH o SPEC `j:K`) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(REWRITE_CONV[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])) THEN
  DISCH_THEN(X_CHOOSE_THEN `prim:K->complex->complex`
   (X_CHOOSE_THEN `e:K->real` (X_CHOOSE_THEN `d:K->real`
     (LABEL_TAC "fam")))) THEN
  SUBGOAL_THEN
   `(!j:K. j IN s ==> &0 < (e:K->real) j) /\
    (!j:K. j IN s ==> &0 < (d:K->real) j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    USE_THEN "fam" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(j:K) IN s`)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`e:K->real`; `s:K->bool`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  MP_TAC(ISPECL [`d:K->real`; `s:K->bool`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "dlb"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "elb"))) THEN
  MAP_EVERY EXISTS_TAC [`prim:K->complex->complex`; `e0:real`; `d0:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:K`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "fam" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(j:K) IN s`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `e0:real` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "elb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`j:K`; `t:real`] THEN STRIP_TAC THEN
    USE_THEN "fam" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(j:K) IN s`))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `d0:real` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "dlb" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* In the group of divisor classes of degree 0 of a complex curve the class  *)
(* of u - w is the product of the classes of u - v and v - w, and the class  *)
(* of the zero divisor is the neutral element.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_PLACE_DIFFERENCE_MUL = prove
 (`!(l:B ring) (h:complex->B) u v w.
        field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
        curve_place (complex_ring,l) h u /\
        curve_place (complex_ring,l) h v /\
        curve_place (complex_ring,l) h w
        ==> group_mul (curve_pic0 (complex_ring,l) h)
             (right_coset
               (free_abelian_group {w | curve_place (complex_ring,l) h w})
               (curve_principal_divisors (complex_ring,l) h INTER
                {d | curve_divisor_degree (complex_ring,l) h d = &0})
               (frag_sub (frag_of u) (frag_of v)))
             (right_coset
               (free_abelian_group {w | curve_place (complex_ring,l) h w})
               (curve_principal_divisors (complex_ring,l) h INTER
                {d | curve_divisor_degree (complex_ring,l) h d = &0})
               (frag_sub (frag_of v) (frag_of w))) =
            right_coset
             (free_abelian_group {w | curve_place (complex_ring,l) h w})
             (curve_principal_divisors (complex_ring,l) h INTER
              {d | curve_divisor_degree (complex_ring,l) h d = &0})
             (frag_sub (frag_of u) (frag_of w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (complex_ring,l) (h:complex->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `u:B->bool`; `v:B->bool`]
    CURVE_DIVISOR_POINT_DIFFERENCE_COMPLEX) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `v:B->bool`; `w:B->bool`]
    CURVE_DIVISOR_POINT_DIFFERENCE_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `l:B ring`; `h:complex->B`;
    `frag_sub (frag_of (u:B->bool)) (frag_of v)`;
    `frag_sub (frag_of (v:B->bool)) (frag_of w)`] CURVE_PIC0_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  AP_TERM_TAC THEN CONV_TAC FRAG_MODULE);;

let CURVE_PIC0_CLASS_ZERO = prove
 (`!k l (h:A->B).
        field l
        ==> right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {d | curve_divisor_degree (k,l) h d = &0})
             frag_0 =
            group_id (curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `frag_0:(B->bool)frag`]
    CURVE_PIC0_EQ_ID) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
              EMPTY_SUBSET] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism on the product of copies of the additive group of the      *)
(* complex numbers, at a sum of two restrictions.                            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_PRODUCT_HOMOMORPHISM_RESTRICTION_ADD = prove
 (`!(k:K->bool) (G':A group) (f:(K->complex)->A) a c.
        group_homomorphism
         (product_group k (\i. ring_additive_group complex_ring),G') f
        ==> f (RESTRICTION k (\i. a i + c i)) =
            group_mul G' (f (RESTRICTION k a)) (f (RESTRICTION k c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`RESTRICTION (k:K->bool) (a:K->complex)`;
    `RESTRICTION (k:K->bool) (c:K->complex)`] o
   MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[COMPLEX_PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION]);;


(* ------------------------------------------------------------------------- *)
(* A subgroup of the product of copies of the additive group of the complex  *)
(* numbers that holds a and the difference a - u holds u.                    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_PRODUCT_SUBGROUP_DIFFERENCE = prove
 (`!(k:K->bool) L (a:K->complex) u.
        L subgroup_of product_group k (\i. ring_additive_group complex_ring) /\
        a IN L /\
        u IN group_carrier
              (product_group k (\i. ring_additive_group complex_ring)) /\
        RESTRICTION k (\i. a i - u i) IN L
        ==> u IN L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`product_group (k:K->bool) (\i. ring_additive_group complex_ring)`;
    `L:(K->complex)->bool`; `a:K->complex`;
    `RESTRICTION (k:K->bool) (\i. (a:K->complex) i - u i)`]
   IN_SUBGROUP_DIV) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  UNDISCH_TAC
   `(u:K->complex) IN
    group_carrier(product_group k (\i. ring_additive_group complex_ring))`
  THEN
  REWRITE_TAC[group_div; COMPLEX_PRODUCT_GROUP; IN_EXTENSIONAL; FUN_EQ_THM;
              RESTRICTION] THEN
  DISCH_TAC THEN X_GEN_TAC `i:K` THEN
  ASM_CASES_TAC `(i:K) IN k` THEN ASM_SIMP_TAC[] THEN
  CONV_TAC COMPLEX_RING);;


(* ========================================================================= *)
(* A homomorphism from C^n to the divisor classes of degree 0 that sends     *)
(* local integrals to classes of differences of points.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The local property on an open set of the curve: every place Q1 with       *)
(* primitives Phi1 of the b i on a chart ball at Q1 has a neighbourhood W    *)
(* such that Psi of the difference of the Phi1 at two points of W is the     *)
(* class of the difference of the points.                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE_NEIGHBOURHOOD = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (Psi:(num->complex)->(B->bool)frag->bool)
    (Q1:B->bool) e (Phi1:num->complex->complex).
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        (!Q0. curve_place (complex_ring,l) h Q0
              ==> ?rho0.
                    &0 < rho0 /\
                    ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
                    (!y. y IN ball(cmap Q0 Q0,rho0)
                         ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                             cinv Q0 y IN src Q0 /\
                             cmap Q0 (cinv Q0 y) = y) /\
                    !rho (Phi0:num->complex->complex) q q'.
                       &0 < rho /\ rho <= rho0 /\
                       (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho)
                              ==> (Phi0 i has_complex_derivative
                                   curve_read_differential l h
                                     (tp,src,cmap,cinv) Q0 (b i) y)
                                  (at y)) /\
                       q IN ball(cmap Q0 Q0,rho) /\
                       q' IN ball(cmap Q0 Q0,rho)
                       ==> Psi (RESTRICTION {i | i < n}
                                 (\i. Phi0 i q - Phi0 i q')) =
                           right_coset
                            (free_abelian_group
                              {w | curve_place (complex_ring,l) h w})
                            (curve_principal_divisors (complex_ring,l) h INTER
                             {d | curve_divisor_degree (complex_ring,l) h d =
                                  &0})
                            (frag_sub (frag_of (cinv Q0 q))
                                      (frag_of (cinv Q0 q')))) /\
        curve_place (complex_ring,l) h Q1 /\ &0 < e /\
        (!i y. i < n /\ y IN ball(cmap Q1 Q1,e)
               ==> (Phi1 i has_complex_derivative
                    curve_read_differential l h (tp,src,cmap,cinv) Q1 (b i) y)
                   (at y))
        ==> ?W. open_in tp W /\ Q1 IN W /\
                !v v'. v IN W /\ v' IN W
                       ==> Psi (RESTRICTION {i | i < n}
                                 (\i. Phi1 i (cmap Q1 v) -
                                      Phi1 i (cmap Q1 v'))) =
                           right_coset
                            (free_abelian_group
                              {w | curve_place (complex_ring,l) h w})
                            (curve_principal_divisors (complex_ring,l) h INTER
                             {d | curve_divisor_degree (complex_ring,l) h d =
                                  &0})
                            (frag_sub (frag_of v) (frag_of v'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch") (CONJUNCTS_THEN2
   (LABEL_TAC "loc") (CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
     (LABEL_TAC "e0") (LABEL_TAC "pf"))))) THEN
  REMOVE_THEN "loc" (MP_TAC o SPEC `Q1:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho0:real` (CONJUNCTS_THEN2 (LABEL_TAC "r0")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "psi"))))) THEN
  USE_THEN "ch" (fun th ->
    let th1,th2 = CONJ_PAIR(GEN_REWRITE_RULE I [curve_complex_charts] th) in
    LABEL_TAC "top" th1 THEN LABEL_TAC "cs" th2) THEN
  SUBGOAL_THEN `(Q1:B->bool) IN topspace tp` (LABEL_TAC "qt") THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `Q1:B->bool`]
   CURVE_COMPLEX_CHARTS_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qs") (CONJUNCTS_THEN2 (K ALL_TAC)
   (LABEL_TAC "ci"))) THEN
  SUBGOAL_THEN
   `&0 < min (rho0:real) e /\ min rho0 e <= rho0 /\ min rho0 e <= e`
  MP_TAC THENL
   [USE_THEN "r0" MP_TAC THEN USE_THEN "e0" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `rho = min (rho0:real) e` THEN STRIP_TAC THEN
  EXISTS_TAC
   `{y | y IN (src:(B->bool)->(B->bool)->bool) Q1 /\
         (cmap:(B->bool)->(B->bool)->complex) Q1 y IN
         ball(cmap Q1 Q1,rho)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_CHARTED_SPACE_OPEN_PREIMAGE THEN
    EXISTS_TAC `cinv:(B->bool)->complex->(B->bool)` THEN
    ASM_REWRITE_TAC[OPEN_BALL; IN_ELIM_THM];
    ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `v':B->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REMOVE_THEN "psi" (MP_TAC o SPECL
   [`rho:real`; `Phi1:num->complex->complex`;
    `(cmap:(B->bool)->(B->bool)->complex) Q1 v`;
    `(cmap:(B->bool)->(B->bool)->complex) Q1 v'`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN
    STRIP_TAC THEN USE_THEN "pf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `y IN ball((cmap:(B->bool)->(B->bool)->complex) Q1 Q1,rho)` THEN
    REWRITE_TAC[IN_BALL] THEN UNDISCH_TAC `rho <= (e:real)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Psi is onto. The relation "the classes of v - v' and of v' - v are values *)
(* of Psi" on the places is symmetric and transitive (the values of Psi are  *)
(* a subgroup), and every place has a neighbourhood of related places (a     *)
(* chart ball with primitives); the curve is connected, so any two places    *)
(* are related, and the classes of the differences of two places generate    *)
(* the group of classes of degree 0.                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE_ONTO = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (Psi:(num->complex)->(B->bool)frag->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i. i < n
             ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             b i = SND(kahler_module (complex_ring,l) h) f
                                    (kahler_d (complex_ring,l) h
                                      (curve_uniformizer l w))) /\
        group_homomorphism
         (product_group {i | i < n} (\i. ring_additive_group complex_ring),
          curve_pic0 (complex_ring,l) h) Psi /\
        (!Q0. curve_place (complex_ring,l) h Q0
              ==> ?rho0.
                    &0 < rho0 /\
                    ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
                    (!y. y IN ball(cmap Q0 Q0,rho0)
                         ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                             cinv Q0 y IN src Q0 /\
                             cmap Q0 (cinv Q0 y) = y) /\
                    !rho (Phi0:num->complex->complex) q q'.
                       &0 < rho /\ rho <= rho0 /\
                       (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho)
                              ==> (Phi0 i has_complex_derivative
                                   curve_read_differential l h
                                     (tp,src,cmap,cinv) Q0 (b i) y)
                                  (at y)) /\
                       q IN ball(cmap Q0 Q0,rho) /\
                       q' IN ball(cmap Q0 Q0,rho)
                       ==> Psi (RESTRICTION {i | i < n}
                                 (\i. Phi0 i q - Phi0 i q')) =
                           right_coset
                            (free_abelian_group
                              {w | curve_place (complex_ring,l) h w})
                            (curve_principal_divisors (complex_ring,l) h INTER
                             {d | curve_divisor_degree (complex_ring,l) h d =
                                  &0})
                            (frag_sub (frag_of (cinv Q0 q))
                                      (frag_of (cinv Q0 q'))))
        ==> group_epimorphism
             (product_group {i | i < n} (\i. ring_additive_group complex_ring),
              curve_pic0 (complex_ring,l) h) Psi`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co ch man cpt hau con mer reg hom loc" THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:B->bool. v IN topspace tp <=>
                curve_place (complex_ring,l) (h:complex->B) v`
  (LABEL_TAC "pt") THENL
   [USE_THEN "ch" (fun th -> REWRITE_TAC[IN_ELIM_THM;
      CONJUNCT1(GEN_REWRITE_RULE I [curve_complex_charts] th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (Psi:(num->complex)->(B->bool)frag->bool)
          (group_carrier
            (product_group {i:num | i < n}
              (\i. ring_additive_group complex_ring)))
    subgroup_of curve_pic0 (complex_ring,l) (h:complex->B)`
  (LABEL_TAC "sg") THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `product_group {i:num | i < n}
        (\i. ring_additive_group complex_ring)` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tp:(B->bool)topology`;
    `\(v:B->bool) (v':B->bool).
        curve_place (complex_ring,l) (h:complex->B) v /\
        curve_place (complex_ring,l) h v' /\
        right_coset
         (free_abelian_group {w | curve_place (complex_ring,l) h w})
         (curve_principal_divisors (complex_ring,l) h INTER
          {d | curve_divisor_degree (complex_ring,l) h d = &0})
         (frag_sub (frag_of v) (frag_of v')) IN
        IMAGE (Psi:(num->complex)->(B->bool)frag->bool)
              (group_carrier
                (product_group {i:num | i < n}
                  (\i. ring_additive_group complex_ring))) /\
        right_coset
         (free_abelian_group {w | curve_place (complex_ring,l) h w})
         (curve_principal_divisors (complex_ring,l) h INTER
          {d | curve_divisor_degree (complex_ring,l) h d = &0})
         (frag_sub (frag_of v') (frag_of v)) IN
        IMAGE Psi
              (group_carrier
                (product_group {i:num | i < n}
                  (\i. ring_additive_group complex_ring)))`]
   CONNECTED_SPACE_EQUIVALENCE_RELATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`v1:B->bool`; `v2:B->bool`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`v1:B->bool`; `v2:B->bool`; `v3:B->bool`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`l:B ring`; `h:complex->B`; `v1:B->bool`; `v2:B->bool`;
          `v3:B->bool`] CURVE_PIC0_PLACE_DIFFERENCE_MUL);
        MP_TAC(ISPECL
         [`l:B ring`; `h:complex->B`; `v3:B->bool`; `v2:B->bool`;
          `v1:B->bool`] CURVE_PIC0_PLACE_DIFFERENCE_MUL)] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN

    X_GEN_TAC `v0:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `v0:B->bool`; `topspace(tp:(B->bool)topology)`]
     CURVE_CHART_GOOD_BALL) THEN
    ASM_REWRITE_TAC[OPEN_IN_TOPSPACE] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:real`
     (X_CHOOSE_THEN `Phi1:num->complex->complex` (fun th ->
        ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))))) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `Psi:(num->complex)->(B->bool)frag->bool`; `v0:B->bool`; `rho:real`;
      `Phi1:num->complex->complex`] CURVE_ABEL_INVERSE_NEIGHBOURHOOD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `W:(B->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w")))) THEN
    EXISTS_TAC `W:(B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (complex_ring,l) (h:complex->B) v`
    ASSUME_TAC THENL
     [USE_THEN "pt" (fun th -> REWRITE_TAC[GSYM th]) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [USE_THEN "w" (fun th -> MP_TAC(MATCH_MP th
        (CONJ (ASSUME `(v0:B->bool) IN W`) (ASSUME `(v:B->bool) IN W`))));
      USE_THEN "w" (fun th -> MP_TAC(MATCH_MP th
        (CONJ (ASSUME `(v:B->bool) IN W`) (ASSUME `(v0:B->bool) IN W`))))]
    THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[COMPLEX_PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL];
    DISCH_THEN(LABEL_TAC "pd")] THEN
  REWRITE_TAC[group_epimorphism] THEN CONJ_TAC THENL
   [USE_THEN "hom" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [USE_THEN "hom" MP_TAC THEN SIMP_TAC[group_homomorphism]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `c:(B->bool)frag->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
    CURVE_PLACE_EXISTS_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `v0:B->bool`) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `l:B ring`; `h:complex->B`; `v0:B->bool`;
    `c:(B->bool)frag->bool`] CURVE_PIC0_GENERATED_PLACE_DIFFERENCES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> c IN s ==> c IN t`) THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `v:B->bool` THEN
  DISCH_TAC THEN
  REMOVE_THEN "pd" (MP_TAC o SPECL [`v:B->bool`; `v0:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Psi of the vector of the integrals of the b i along a path is the class   *)
(* of the end point minus the start point. With primitives pr i of the b i   *)
(* along the path, the relation "Psi of pr t - pr s is the class of          *)
(* gp t - gp s, and the same for s and t exchanged" on the unit interval is  *)
(* symmetric and transitive, and every point of the interval has a           *)
(* neighbourhood of related points: the local primitives of the definition   *)
(* of a primitive along a path, on one chart ball for all i.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE_PATH_INTEGRAL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (Psi:(num->complex)->(B->bool)frag->bool)
    (gp:real->B->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        hausdorff_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i. i < n
             ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             b i = SND(kahler_module (complex_ring,l) h) f
                                    (kahler_d (complex_ring,l) h
                                      (curve_uniformizer l w))) /\
        group_homomorphism
         (product_group {i | i < n} (\i. ring_additive_group complex_ring),
          curve_pic0 (complex_ring,l) h) Psi /\
        (!Q0. curve_place (complex_ring,l) h Q0
              ==> ?rho0.
                    &0 < rho0 /\
                    ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
                    (!y. y IN ball(cmap Q0 Q0,rho0)
                         ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                             cinv Q0 y IN src Q0 /\
                             cmap Q0 (cinv Q0 y) = y) /\
                    !rho (Phi0:num->complex->complex) q q'.
                       &0 < rho /\ rho <= rho0 /\
                       (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho)
                              ==> (Phi0 i has_complex_derivative
                                   curve_read_differential l h
                                     (tp,src,cmap,cinv) Q0 (b i) y)
                                  (at y)) /\
                       q IN ball(cmap Q0 Q0,rho) /\
                       q' IN ball(cmap Q0 Q0,rho)
                       ==> Psi (RESTRICTION {i | i < n}
                                 (\i. Phi0 i q - Phi0 i q')) =
                           right_coset
                            (free_abelian_group
                              {w | curve_place (complex_ring,l) h w})
                            (curve_principal_divisors (complex_ring,l) h INTER
                             {d | curve_divisor_degree (complex_ring,l) h d =
                                  &0})
                            (frag_sub (frag_of (cinv Q0 q))
                                      (frag_of (cinv Q0 q')))) /\
        path_in tp gp
        ==> Psi (RESTRICTION {i | i < n}
                  (\i. curve_path_integral l h (tp,src,cmap,cinv) (b i) gp)) =
            right_coset
             (free_abelian_group {w | curve_place (complex_ring,l) h w})
             (curve_principal_divisors (complex_ring,l) h INTER
              {d | curve_divisor_degree (complex_ring,l) h d = &0})
             (frag_sub (frag_of (gp(&1))) (frag_of (gp(&0))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co ch man hau mer reg hom loc pa" THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`; `gp:real->B->bool`]
    PATH_IN_LOCALLY_IN_OPEN) THEN
  ANTS_TAC THENL [USE_THEN "pa" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gt") (LABEL_TAC "go")) THEN
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,&1]
        ==> curve_place (complex_ring,l) (h:complex->B) (gp t)`
  (LABEL_TAC "gpl") THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    USE_THEN "gt" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `t IN real_interval[&0,&1]`))) THEN
    USE_THEN "ch" (fun th -> REWRITE_TAC[IN_ELIM_THM;
      CONJUNCT1(GEN_REWRITE_RULE I [curve_complex_charts] th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pr:num->real->complex.
        (!i. i < n
             ==> curve_primitive_along (l:B ring) (h:complex->B)
                  (tp,src,cmap,cinv) ((b:num->(B->B)->bool) i)
                  (gp:real->B->bool) (pr i)) /\
        (!i. i < n
             ==> curve_path_integral l h (tp,src,cmap,cinv) (b i) gp =
                 pr i (&1) - pr i (&0))`
  (X_CHOOSE_THEN `pr:num->real->complex` (CONJUNCTS_THEN2
    (LABEL_TAC "pp") (LABEL_TAC "pi"))) THENL
   [SUBGOAL_THEN
     `!i. i < n
          ==> ?pr. curve_primitive_along (l:B ring) (h:complex->B)
                    (tp,src,cmap,cinv) ((b:num->(B->B)->bool) i)
                    (gp:real->B->bool) pr`
    (LABEL_TAC "ex") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
        `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`;
        `(b:num->(B->B)->bool) i`; `gp:real->B->bool`]
       CURVE_PRIMITIVE_ALONG_REGULAR) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [USE_THEN "reg" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `i < n`)]);
        SIMP_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `\i. @pr. curve_primitive_along (l:B ring) (h:complex->B)
                (tp,src,cmap,cinv) ((b:num->(B->B)->bool) i)
                (gp:real->B->bool) pr` THEN
    REWRITE_TAC[curve_path_integral] THEN CONJ_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ex" (fun th -> MP_TAC(MATCH_MP th (ASSUME `i < n`))) THENL
     [DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN

  SUBGOAL_THEN
   `!s t u. s IN real_interval[&0,&1] /\ t IN real_interval[&0,&1] /\
            u IN real_interval[&0,&1] /\
            (Psi:(num->complex)->(B->bool)frag->bool)
              (RESTRICTION {i | i < n}
                (\i. (pr:num->real->complex) i t - pr i s)) =
            right_coset
             (free_abelian_group
               {w | curve_place (complex_ring,l) (h:complex->B) w})
             (curve_principal_divisors (complex_ring,l) h INTER
              {d | curve_divisor_degree (complex_ring,l) h d = &0})
             (frag_sub (frag_of ((gp:real->B->bool) t)) (frag_of (gp s))) /\
            Psi (RESTRICTION {i | i < n} (\i. pr i u - pr i t)) =
            right_coset
             (free_abelian_group {w | curve_place (complex_ring,l) h w})
             (curve_principal_divisors (complex_ring,l) h INTER
              {d | curve_divisor_degree (complex_ring,l) h d = &0})
             (frag_sub (frag_of (gp u)) (frag_of (gp t)))
            ==> Psi (RESTRICTION {i | i < n} (\i. pr i u - pr i s)) =
                right_coset
                 (free_abelian_group {w | curve_place (complex_ring,l) h w})
                 (curve_principal_divisors (complex_ring,l) h INTER
                  {d | curve_divisor_degree (complex_ring,l) h d = &0})
                 (frag_sub (frag_of (gp u)) (frag_of (gp s)))`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_mul (curve_pic0 (complex_ring,l) (h:complex->B))
        ((Psi:(num->complex)->(B->bool)frag->bool)
           (RESTRICTION {i | i < n}
             (\i. (pr:num->real->complex) i u - pr i t)))
        (Psi (RESTRICTION {i | i < n} (\i. pr i t - pr i s)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`{i:num | i < n}`; `curve_pic0 (complex_ring,l) (h:complex->B)`;
        `Psi:(num->complex)->(B->bool)frag->bool`;
        `\i:num. (pr:num->real->complex) i u - pr i t`;
        `\i:num. (pr:num->real->complex) i t - pr i s`]
       COMPLEX_PRODUCT_HOMOMORPHISM_RESTRICTION_ADD) THEN
      ANTS_TAC THENL [USE_THEN "hom" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CURVE_PIC0_PLACE_DIFFERENCE_MUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN

  MP_TAC(ISPECL
   [`\s t. s IN real_interval[&0,&1] /\ t IN real_interval[&0,&1] /\
           (Psi:(num->complex)->(B->bool)frag->bool)
             (RESTRICTION {i | i < n}
               (\i. (pr:num->real->complex) i t - pr i s)) =
           right_coset
            (free_abelian_group
              {w | curve_place (complex_ring,l) (h:complex->B) w})
            (curve_principal_divisors (complex_ring,l) h INTER
             {d | curve_divisor_degree (complex_ring,l) h d = &0})
            (frag_sub (frag_of ((gp:real->B->bool) t)) (frag_of (gp s))) /\
           Psi (RESTRICTION {i | i < n} (\i. pr i s - pr i t)) =
           right_coset
            (free_abelian_group {w | curve_place (complex_ring,l) h w})
            (curve_principal_divisors (complex_ring,l) h INTER
             {d | curve_divisor_degree (complex_ring,l) h d = &0})
            (frag_sub (frag_of (gp s)) (frag_of (gp t)))`;
    `&0:real`; `&1:real`] REAL_INTERVAL_EQUIVALENCE_RELATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:real`; `t:real`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:real`; `t:real`; `u:real`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "tr" (MATCH_MP_TAC o SPECL [`s:real`; `t:real`; `u:real`]);
        USE_THEN "tr" (MATCH_MP_TAC o SPECL [`u:real`; `t:real`; `s:real`])]
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t0:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (complex_ring,l) (h:complex->B) ((gp:real->B->bool) t0)`
    ASSUME_TAC THENL
     [USE_THEN "gpl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `{i:num | i < n}`;
      `b:num->(B->B)->bool`; `gp:real->B->bool`; `pr:num->real->complex`;
      `t0:real`] CURVE_PRIMITIVE_ALONG_FINITE_FAMILY) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `prim:num->complex->complex`
     (X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `d1:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "pf") (LABEL_TAC "pe"))))))) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `Psi:(num->complex)->(B->bool)frag->bool`; `(gp:real->B->bool) t0`;
      `e:real`; `prim:num->complex->complex`]
     CURVE_ABEL_INVERSE_NEIGHBOURHOOD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
      USE_THEN "pf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `y IN ball((cmap:(B->bool)->(B->bool)->complex)
                    ((gp:real->B->bool) t0) (gp t0),e)` THEN
      REWRITE_TAC[IN_BALL; dist] THEN MESON_TAC[NORM_SUB];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `W:(B->bool)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w")))) THEN
    USE_THEN "go" (fun th -> MP_TAC(MATCH_MP th
     (CONJ (ASSUME `open_in tp (W:(B->bool)->bool)`)
       (CONJ (ASSUME `t0 IN real_interval[&0,&1]`)
             (ASSUME `(gp:real->B->bool) t0 IN W`))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "gw"))) THEN

    EXISTS_TAC `min (d1:real) d2` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(gp:real->B->bool) t IN W` ASSUME_TAC THENL
     [USE_THEN "gw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> (pr:num->real->complex) i t =
              prim i ((cmap:(B->bool)->(B->bool)->complex)
                        ((gp:real->B->bool) t0) (gp t)) /\
              pr i t0 = prim i (cmap (gp t0) (gp t0))`
    (LABEL_TAC "pv") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      USE_THEN "pe" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < (d1:real)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "w" (fun th -> MP_TAC(MATCH_MP th
        (CONJ (ASSUME `(gp:real->B->bool) t IN W`)
              (ASSUME `(gp:real->B->bool) t0 IN W`))));
      USE_THEN "w" (fun th -> MP_TAC(MATCH_MP th
        (CONJ (ASSUME `(gp:real->B->bool) t0 IN W`)
              (ASSUME `(gp:real->B->bool) t IN W`))))] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "pv" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `i < n`)]);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`&0:real`; `&1:real`]) THEN
  REWRITE_TAC[IN_REAL_INTERVAL; REAL_LE_REFL; REAL_POS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "pi" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `i < n`)]));;


(* ------------------------------------------------------------------------- *)
(* Psi is trivial on the period lattice: its kernel is a subgroup that holds *)
(* the period vector of every loop, since the end point of a loop is its     *)
(* start point.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE_PERIODS = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (Psi:(num->complex)->(B->bool)frag->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        hausdorff_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i. i < n
             ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             b i = SND(kahler_module (complex_ring,l) h) f
                                    (kahler_d (complex_ring,l) h
                                      (curve_uniformizer l w))) /\
        group_homomorphism
         (product_group {i | i < n} (\i. ring_additive_group complex_ring),
          curve_pic0 (complex_ring,l) h) Psi /\
        (!Q0. curve_place (complex_ring,l) h Q0
              ==> ?rho0.
                    &0 < rho0 /\
                    ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
                    (!y. y IN ball(cmap Q0 Q0,rho0)
                         ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                             cinv Q0 y IN src Q0 /\
                             cmap Q0 (cinv Q0 y) = y) /\
                    !rho (Phi0:num->complex->complex) q q'.
                       &0 < rho /\ rho <= rho0 /\
                       (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho)
                              ==> (Phi0 i has_complex_derivative
                                   curve_read_differential l h
                                     (tp,src,cmap,cinv) Q0 (b i) y)
                                  (at y)) /\
                       q IN ball(cmap Q0 Q0,rho) /\
                       q' IN ball(cmap Q0 Q0,rho)
                       ==> Psi (RESTRICTION {i | i < n}
                                 (\i. Phi0 i q - Phi0 i q')) =
                           right_coset
                            (free_abelian_group
                              {w | curve_place (complex_ring,l) h w})
                            (curve_principal_divisors (complex_ring,l) h INTER
                             {d | curve_divisor_degree (complex_ring,l) h d =
                                  &0})
                            (frag_sub (frag_of (cinv Q0 q))
                                      (frag_of (cinv Q0 q'))))
        ==> !u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b
                ==> Psi u = group_id (curve_pic0 (complex_ring,l) h)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co ch man hau mer reg hom loc" THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_period_lattice (l:B ring) (h:complex->B) (tp,src,cmap,cinv) n b
    SUBSET
    group_kernel
     (product_group {i | i < n} (\i. ring_additive_group complex_ring),
      curve_pic0 (complex_ring,l) h)
     (Psi:(num->complex)->(B->bool)frag->bool)`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN MESON_TAC[]] THEN
  REWRITE_TAC[curve_period_lattice] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN USE_THEN "hom" ACCEPT_TAC] THEN
  REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `u:num->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B->bool` (X_CHOOSE_THEN `gp:real->B->bool`
   STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `Psi:(num->complex)->(B->bool)frag->bool`; `gp:real->B->bool`]
   CURVE_ABEL_INVERSE_PATH_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub (c:A frag) c = frag_0`] THEN
  MATCH_MP_TAC CURVE_PIC0_CLASS_ZERO THEN USE_THEN "fl" ACCEPT_TAC);;


(* ========================================================================= *)
(* The inverse of the Abel-Jacobi map: an epimorphism with the period        *)
(* lattice as its kernel.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For n > 0 the homomorphism Psi of CURVE_ABEL_INVERSE is onto and its      *)
(* kernel is the period lattice: Psi is trivial on the lattice, and if Psi u *)
(* is the neutral class, the class of the zero divisor, then u differs from  *)
(* the Abel-Jacobi image 0 of the zero divisor by an element of the lattice. *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE_KERNEL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        ~(n = 0)
        ==> ?(Psi:(num->complex)->(B->bool)frag->bool) (r0:real).
              &0 < r0 /\
              group_epimorphism
               (product_group {i | i < n}
                 (\i. ring_additive_group complex_ring),
                curve_pic0 (complex_ring,l) h) Psi /\
              group_kernel
               (product_group {i | i < n}
                 (\i. ring_additive_group complex_ring),
                curve_pic0 (complex_ring,l) h) Psi =
              curve_period_lattice l h (tp,src,cmap,cinv) n b /\
              (!Q0. curve_place (complex_ring,l) h Q0
                    ==> ?rho0.
                          &0 < rho0 /\
                          ball(cmap Q0 Q0,rho0) SUBSET
                          IMAGE (cmap Q0) (src Q0) /\
                          (!y. y IN ball(cmap Q0 Q0,rho0)
                               ==> curve_place (complex_ring,l) h
                                     (cinv Q0 y) /\
                                   cinv Q0 y IN src Q0 /\
                                   cmap Q0 (cinv Q0 y) = y) /\
                          !rho (Phi0:num->complex->complex) q q'.
                             &0 < rho /\ rho <= rho0 /\
                             (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho)
                                    ==> (Phi0 i has_complex_derivative
                                         curve_read_differential l h
                                           (tp,src,cmap,cinv) Q0 (b i) y)
                                        (at y)) /\
                             q IN ball(cmap Q0 Q0,rho) /\
                             q' IN ball(cmap Q0 Q0,rho)
                             ==> Psi (RESTRICTION {i | i < n}
                                       (\i. Phi0 i q - Phi0 i q')) =
                                 right_coset
                                  (free_abelian_group
                                    {w | curve_place (complex_ring,l) h w})
                                  (curve_principal_divisors
                                    (complex_ring,l) h INTER
                                   {d | curve_divisor_degree
                                         (complex_ring,l) h d = &0})
                                  (frag_sub (frag_of (cinv Q0 q))
                                            (frag_of (cinv Q0 q')))) /\
              (!u. u IN group_carrier
                         (product_group {i | i < n}
                           (\i. ring_additive_group complex_ring)) /\
                   (!i. i < n ==> norm(u i) < r0) /\
                   Psi u = group_id (curve_pic0 (complex_ring,l) h)
                   ==> u = RESTRICTION {i | i < n} (\i. Cx(&0))) /\
              (!p0 u d. curve_place (complex_ring,l) h p0 /\
                        u IN group_carrier
                              (product_group {i | i < n}
                                (\i. ring_additive_group complex_ring)) /\
                        d IN group_carrier
                              (free_abelian_group
                                {w | curve_place (complex_ring,l) h w}) /\
                        curve_divisor_degree (complex_ring,l) h d = &0 /\
                        Psi u =
                        right_coset
                         (free_abelian_group
                           {w | curve_place (complex_ring,l) h w})
                         (curve_principal_divisors (complex_ring,l) h INTER
                          {d | curve_divisor_degree (complex_ring,l) h d = &0})
                         (d)
                        ==> RESTRICTION {i | i < n}
                             (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                                    n b p0 d i - u i) IN
                            curve_period_lattice l h (tp,src,cmap,cinv) n b)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas n0" THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`]
   CURVE_ABEL_INVERSE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Psi:(num->complex)->(B->bool)frag->bool`
   (X_CHOOSE_THEN `r0:real` (CONJUNCTS_THEN2 (LABEL_TAC "r0")
     (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "loc")
       (CONJUNCTS_THEN2 (LABEL_TAC "inj0") (LABEL_TAC "sec"))))))) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `n:num`; `b:num->(B->B)->bool`]
   CURVE_REGULAR_DIFFERENTIALS_BASIS_REGULAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "reg")] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `Psi:(num->complex)->(B->bool)frag->bool`] CURVE_ABEL_INVERSE_ONTO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "epi")] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `Psi:(num->complex)->(B->bool)frag->bool`] CURVE_ABEL_INVERSE_PERIODS)
  THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "per")] THEN

  MAP_EVERY EXISTS_TAC
   [`Psi:(num->complex)->(B->bool)frag->bool`; `r0:real`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN CONJ_TAC THEN
  X_GEN_TAC `u:num->complex` THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
      CURVE_PLACE_EXISTS_FUNCTION_FIELD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_TAC `p0:B->bool`)] THEN
    REMOVE_THEN "sec" (MP_TAC o SPECL
     [`p0:B->bool`; `u:num->complex`; `frag_0:(B->bool)frag`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN CONJ_TAC THENL
       [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                    EMPTY_SUBSET];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_PIC0_CLASS_ZERO THEN
        USE_THEN "fl" ACCEPT_TAC];
      REWRITE_TAC[CURVE_ABEL_JACOBI_DIV_0] THEN DISCH_TAC] THEN
    MATCH_MP_TAC COMPLEX_PRODUCT_SUBGROUP_DIFFERENCE THEN
    MAP_EVERY EXISTS_TAC
     [`{i:num | i < n}`; `RESTRICTION {i:num | i < n} (\i. Cx(&0))`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `curve_period_lattice (l:B ring) (h:complex->B) (tp,src,cmap,cinv) n b
      subgroup_of
      product_group {i | i < n} (\i. ring_additive_group complex_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[COMPLEX_PRODUCT_GROUP];
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP
       (REWRITE_RULE[SUBSET] CURVE_PERIOD_LATTICE_SUBSET)) THEN
      REWRITE_TAC[];
      USE_THEN "per" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;


(* ========================================================================= *)
(* The period lattice and Abel's theorem.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The period lattice is discrete: for n > 0 it is the kernel of Psi, and    *)
(* Psi is one to one near 0; for n = 0 the group C^0 is a point.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_PERIOD_LATTICE_DISCRETE = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n})
        ==> ?r0. &0 < r0 /\
                 !u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b /\
                     (!i. i < n ==> norm(u i) < r0)
                     ==> u = RESTRICTION {i | i < n} (\i. Cx(&0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `&1:real` THEN
    REWRITE_TAC[REAL_LT_01] THEN X_GEN_TAC `u:num->complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (REWRITE_RULE[SUBSET] CURVE_PERIOD_LATTICE_SUBSET) o CONJUNCT1) THEN
    ASM_REWRITE_TAC[COMPLEX_PRODUCT_GROUP; IN_EXTENSIONAL; FUN_EQ_THM;
                    RESTRICTION; IN_ELIM_THM; LT];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`]
   CURVE_ABEL_INVERSE_KERNEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Psi:(num->complex)->(B->bool)frag->bool`
   (X_CHOOSE_THEN `r0:real` (fun th ->
      let ths = CONJUNCTS th in
      ASSUME_TAC(el 0 ths) THEN LABEL_TAC "ker" (el 2 ths) THEN
      LABEL_TAC "inj0" (el 4 ths)))) THEN
  EXISTS_TAC `r0:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:num->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  USE_THEN "ker" (fun th ->
    REWRITE_TAC[GSYM th; group_kernel; IN_ELIM_THM]) THEN
  STRIP_TAC THEN USE_THEN "inj0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The converse of Abel's theorem: a divisor d of degree 0 whose             *)
(* Abel-Jacobi image lies in the period lattice is principal. For n > 0 the  *)
(* class of d is Psi u for some u; u differs from the Abel-Jacobi image of d *)
(* by an element of the lattice, so u is in the lattice, the kernel of Psi.  *)
(* For n = 0 every divisor of degree 0 is principal.                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_JACOBI_DIV_LATTICE_IMP_PRINCIPAL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_place (complex_ring,l) h p0 /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (complex_ring,l) h w}) /\
        curve_divisor_degree (complex_ring,l) h d = &0 /\
        curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 d IN
        curve_period_lattice l h (tp,src,cmap,cinv) n b
        ==> d IN curve_principal_divisors (complex_ring,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (complex_ring,l) (h:complex->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [MATCH_MP_TAC CURVE_PRINCIPAL_OF_GENUS_ZERO THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `n:num`; `b:num->(B->B)->bool`]
     CURVE_GENUS_REGULAR_DIFFERENTIALS_BASIS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`]
   CURVE_ABEL_INVERSE_KERNEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Psi:(num->complex)->(B->bool)frag->bool`
   (X_CHOOSE_THEN `r0:real` (fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "epi" (el 1 ths) THEN LABEL_TAC "ker" (el 2 ths) THEN
      LABEL_TAC "sec" (el 5 ths)))) THEN
  SUBGOAL_THEN
   `?u. u IN group_carrier
              (product_group {i | i < n}
                (\i. ring_additive_group complex_ring)) /\
        (Psi:(num->complex)->(B->bool)frag->bool) u =
        right_coset
         (free_abelian_group
           {w | curve_place (complex_ring,l) (h:complex->B) w})
         (curve_principal_divisors (complex_ring,l) h INTER
          {d | curve_divisor_degree (complex_ring,l) h d = &0})
         (d)`
  (X_CHOOSE_THEN `u:num->complex` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `l:B ring`; `h:complex->B`; `d:(B->bool)frag`]
     CURVE_PIC0_CLASS_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "epi" (fun th -> REWRITE_TAC
     [GSYM(CONJUNCT2(REWRITE_RULE[group_epimorphism] th))]) THEN
    REWRITE_TAC[IN_IMAGE] THEN SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "sec" (MP_TAC o SPECL
   [`p0:B->bool`; `u:num->complex`; `d:(B->bool)frag`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`;
    `curve_period_lattice (l:B ring) (h:complex->B) (tp,src,cmap,cinv) n b`;
    `curve_abel_jacobi_div (l:B ring) (h:complex->B) (tp,src,cmap,cinv)
       n b p0 d`;
    `u:num->complex`] COMPLEX_PRODUCT_SUBGROUP_DIFFERENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  USE_THEN "ker" (fun th ->
    REWRITE_TAC[GSYM th; group_kernel; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `l:B ring`; `h:complex->B`; `d:(B->bool)frag`]
   CURVE_PIC0_EQ_ID) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The group of divisor classes of degree 0 is isomorphic to C^n modulo the  *)
(* period lattice: for n > 0 by the epimorphism Psi with the lattice as its  *)
(* kernel; for n = 0 both groups are trivial.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_ISOMORPHIC_PERIOD_LATTICE_QUOTIENT = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n})
        ==> curve_pic0 (complex_ring,l) h isomorphic_group
            quotient_group
             (product_group {i | i < n} (\i. ring_additive_group complex_ring))
             (curve_period_lattice l h (tp,src,cmap,cinv) n b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  ASM_CASES_TAC `n = 0` THENL
   [MATCH_MP_TAC ISOMORPHIC_TRIVIAL_GROUPS THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `curve_period_lattice (l:B ring) (h:complex->B) (tp,src,cmap,cinv)
          n b =
        group_carrier
         (product_group {i | i < n} (\i. ring_additive_group complex_ring))`
      SUBST1_TAC THENL
       [ALL_TAC; REWRITE_TAC[TRIVIAL_QUOTIENT_GROUP_SELF]] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[CURVE_PERIOD_LATTICE_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `u:num->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `u = group_id
             (product_group {i | i < n}
               (\i. ring_additive_group complex_ring))`
      SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_PRODUCT_GROUP; IN_EXTENSIONAL; FUN_EQ_THM;
                        RESTRICTION; IN_ELIM_THM; LT];
        MATCH_MP_TAC IN_SUBGROUP_ID THEN
        REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED]];
      MATCH_MP_TAC CURVE_PIC0_TRIVIAL_GENUS_ZERO THEN
      MP_TAC(ISPECL
       [`l:B ring`; `h:complex->B`; `x:B`; `n:num`; `b:num->(B->B)->bool`]
       CURVE_GENUS_REGULAR_DIFFERENTIALS_BASIS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
      MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`]
   CURVE_ABEL_INVERSE_KERNEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Psi:(num->complex)->(B->bool)frag->bool`
   (X_CHOOSE_THEN `r0:real` (fun th ->
      let ths = CONJUNCTS th in
      MP_TAC(MATCH_MP FIRST_GROUP_EPIMORPHISM_THEOREM (el 1 ths)) THEN
      REWRITE_TAC[el 2 ths]))));;


(* ------------------------------------------------------------------------- *)
(* A lattice basis: 2 n elements of the period lattice that are a real       *)
(* basis of C^n and whose integer combinations are the lattice. The lattice  *)
(* is a subgroup of C^n that is discrete (CURVE_PERIOD_LATTICE_DISCRETE)     *)
(* and spans C^n over the reals (CURVE_PERIOD_LATTICE_REAL_SPAN), and such a *)
(* subgroup has an integer basis of 2 n vectors that is a real basis         *)
(* (COMPLEX_PRODUCT_DISCRETE_SUBGROUP_INTEGER_BASIS).                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_PERIOD_LATTICE_REAL_BASIS = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
   (b:num->(B->B)->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n})
        ==> ?lb:num->num->complex.
              (!u:num->complex.
                  ?r:num->real.
                      !i. i < n
                          ==> u i = vsum {k | k < 2 * n}
                                     (\k. Cx(r k) * lb k i)) /\
              (!r:num->real.
                  (!i. i < n
                       ==> vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i) =
                           Cx(&0))
                  ==> !k. k < 2 * n ==> r k = &0) /\
              (!u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b <=>
                   ?m:num->int.
                       u = RESTRICTION {i | i < n}
                            (\i. vsum {k | k < 2 * n}
                                  (\k. Cx(real_of_int(m k)) * lb k i)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_PRODUCT_DISCRETE_SUBGROUP_INTEGER_BASIS THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED];
    MATCH_MP_TAC CURVE_PERIOD_LATTICE_REAL_SPAN THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PERIOD_LATTICE_DISCRETE THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[]]);;


the_interface := curveabelperiods_saved_interface;;
type_invention_error := curveabelperiods_saved_tie;;
