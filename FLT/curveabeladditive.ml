(* ========================================================================= *)
(* The inverse of the Abel-Jacobi map of a compact complex curve as a        *)
(* homomorphism from C^n to the group of divisor classes of degree 0.        *)
(*                                                                           *)
(* Let (P,s,Phi) be a polydisc of the curve (curve_abel_polydisc): n places  *)
(* P j with disjoint chart discs of radius s such that the sums of local     *)
(* integrals G z = (sum over j of Phi j i (z j)) are one to one and open on  *)
(* the product of the chart balls. Write B z for the divisor of the n points *)
(* cinv (P j) (z j), c for the centres and c' for the points c j + s / 2.    *)
(*                                                                           *)
(*   CURVE_ABEL_POLYDISC_CENTRE_STEP: one point of a divisor B p with G p    *)
(*     near G c' may be traded against a point near a centre: B p + [q] is   *)
(*     linearly equivalent to B p' + [P m] when G p' is G p plus the         *)
(*     integral from the centre of the m-th chart to q (the lemma of one     *)
(*     point at the centre c' with the chart ball at P m itself).            *)
(*   CURVE_ABEL_POLYDISC_SHIFT: n such steps: B p + B y is linearly          *)
(*     equivalent to B p' + B c when G p' - G p = G y - G c, for G p near    *)
(*     G c' and y near c.                                                    *)
(*   CURVE_ABEL_POLYDISC_ADDITIVE: the group law near the centre:            *)
(*     B y12 + B c is linearly equivalent to B y1 + B y2 when                *)
(*     G y12 - G c = (G y1 - G c) + (G y2 - G c) and these are small.        *)
(*   CURVE_ABEL_POLYDISC_OUTER_POINT: a place Q0 off the closed discs of     *)
(*     radius rho around a point a of the polydisc has a chart ball with     *)
(*     primitives Phi1 such that B a + [cinv Q0 q] is linearly equivalent to *)
(*     B p + [cinv Q0 q'] when G p = G a + (Phi1 q - Phi1 q').               *)
(*   CURVE_ABEL_POLYDISC_POINT_CLASS: every place Q0 has a chart ball with   *)
(*     primitives Phi1 such that (B y - B c) - ([cinv Q0 q] - [cinv Q0 q'])  *)
(*     is principal when G y = G c + (Phi1 q - Phi1 q').                     *)
(*   CURVE_ABEL_INVERSE_LOCAL: the inverse near 0: psi u = the class of      *)
(*     B y - B c with G y = G c + u. It is additive near 0, takes the        *)
(*     neutral class only at u = 0 (there is no pencil inside the polydisc)  *)
(*     and sends a difference of primitives in a small chart ball at any     *)
(*     place to the class of the difference of the two points.               *)
(*   CURVE_ABEL_INVERSE_SECTION: for a homomorphism Psi with the last        *)
(*     property the Abel-Jacobi image of a divisor of the class Psi u is u   *)
(*     modulo the period lattice.                                            *)
(*   CURVE_ABEL_INVERSE: there is a homomorphism Psi from C^n to the group   *)
(*     of divisor classes of degree 0 that sends a difference of primitives  *)
(*     in a small chart ball at any place to the class of the difference of  *)
(*     the two points, that is one to one near 0, and such that the          *)
(*     Abel-Jacobi image of a divisor of the class Psi u is u modulo the     *)
(*     period lattice: the extension of psi to C^n by                        *)
(*     COMPLEX_PRODUCT_LOCAL_HOMOMORPHISM_EXTENSION.                         *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* ========================================================================= *)

let curveabeladditive_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curveabelinverse.ml";;
type_invention_error := false;;
needs "FLT/complexlattice.ml";;

let curveabeladditive_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Finitely many functions with a complex derivative at given points are     *)
(* continuous there with one modulus; two primitives of one function on a    *)
(* ball have the same differences.                                           *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_FINITE_FAMILY_CONTINUOUS = prove
 (`!(J:A->bool) (f:A->complex->complex) f' (a:A->complex) e.
        FINITE J /\ &0 < e /\
        (!j. j IN J ==> (f j has_complex_derivative f' j) (at (a j)))
        ==> ?d. &0 < d /\
                !j y. j IN J /\ norm(y - a j) < d
                      ==> norm(f j y - f j (a j)) < e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:A. j IN J
          ==> ?d. &0 < d /\
                  !y. dist(y,(a:A->complex) j) < d
                      ==> dist((f:A->complex->complex) j y,f j (a j)) < e`
  MP_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT) THEN
    REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `rad:A->real` THEN DISCH_THEN(LABEL_TAC "rad") THEN
  MP_TAC(ISPECL [`rad:A->real`; `J:A->bool`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    USE_THEN "rad" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(j:A) IN J`)]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb"))) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[GSYM dist] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `y:complex`] THEN STRIP_TAC THEN
  USE_THEN "rad" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
    (ASSUME `(j:A) IN J`)))) THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "lb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let HAS_COMPLEX_DERIVATIVE_BALL_PRIMITIVE_DIFFERENCE = prove
 (`!(f:complex->complex) g f' a r x y.
        (!z. z IN ball(a,r) ==> (f has_complex_derivative f' z) (at z)) /\
        (!z. z IN ball(a,r) ==> (g has_complex_derivative f' z) (at z)) /\
        x IN ball(a,r) /\ y IN ball(a,r)
        ==> f x - f y = g x - g y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. (f:complex->complex) z - g z`;
                 `ball(a:complex,r)`]
    HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  REWRITE_TAC[OPEN_BALL; CONNECTED_BALL] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Cx(&0) = (f':complex->complex) z - f' z` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN REWRITE_TAC[ETA_AX] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c:complex` (fun th ->
      MP_TAC(SPEC `x:complex` th) THEN MP_TAC(SPEC `y:complex` th))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums in a free Abelian group: sums of differences, sums and        *)
(* differences of elements of the group, and the coefficients of a sum of    *)
(* distinct generators.                                                      *)
(* ------------------------------------------------------------------------- *)

let ITERATE_FRAG_SUB = prove
 (`!(f:K->A frag) g s.
        FINITE s
        ==> iterate frag_add s (\j. frag_sub (f j) (g j)) =
            frag_sub (iterate frag_add s f) (iterate frag_add s g)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; NEUTRAL_FRAG_ADD] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC FRAG_MODULE);;

let FREE_ABELIAN_GROUP_ADD_SUB = prove
 (`!(s:A->bool) d e.
        d IN group_carrier(free_abelian_group s) /\
        e IN group_carrier(free_abelian_group s)
        ==> frag_add d e IN group_carrier(free_abelian_group s) /\
            frag_sub d e IN group_carrier(free_abelian_group s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`free_abelian_group (s:A->bool)`; `d:A frag`; `e:A frag`]
    GROUP_MUL) THEN
  MP_TAC(ISPECL [`free_abelian_group (s:A->bool)`; `d:A frag`; `e:A frag`]
    GROUP_DIV) THEN
  ASM_REWRITE_TAC[group_div; CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP);
                  FRAG_MODULE
                   `frag_add (x:A frag) (frag_neg y) = frag_sub x y`] THEN
  SIMP_TAC[]);;

let DEST_FRAG_ITERATE_OF_INJ = prove
 (`!(v:K->A) s w.
        FINITE s /\ (!j k. j IN s /\ k IN s /\ v j = v k ==> j = k)
        ==> dest_frag (iterate frag_add s (\j. frag_of (v j))) w =
            if ?j. j IN s /\ w = v j then &1 else &0`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DEST_FRAG_SUM; DEST_FRAG_OF] THEN
  MATCH_MP_TAC ISUM_INDICATOR_INJ THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The divisor of finitely many places of a complex curve: it is a divisor,  *)
(* and its degree is the number of the places.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_OF_PLACES_COMPLEX = prove
 (`!(l:B ring) (h:complex->B) (v:K->B->bool) s.
        field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
        FINITE s /\ (!j. j IN s ==> curve_place (complex_ring,l) h (v j))
        ==> iterate frag_add s (\j. frag_of (v j)) IN
            group_carrier
             (free_abelian_group {w | curve_place (complex_ring,l) h w}) /\
            curve_divisor_degree (complex_ring,l) h
             (iterate frag_add s (\j. frag_of (v j))) = &(CARD s)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC FREE_ABELIAN_GROUP_ITERATE THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN
    REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_ITERATE] THEN
    TRANS_TAC EQ_TRANS `isum (s:K->bool) (\j. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF; INT_OF_NUM_EQ] THEN
      MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[ISUM_CONST; INT_MUL_RID]]]);;

(* ------------------------------------------------------------------------- *)
(* The image of a compact set of a chart of a Hausdorff charted space under  *)
(* the inverse of the chart is closed.                                       *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_CHARTED_SPACE_CLOSED_IMAGE = prove
 (`!(tp:A topology) src cmap cinv v (c:complex->bool).
        complex_charted_space (tp,src,cmap,cinv) /\ hausdorff_space tp /\
        v IN topspace tp /\ compact c /\ c SUBSET IMAGE (cmap v) (src v)
        ==> closed_in tp (IMAGE (cinv v) c)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `continuous_map
     (subtopology euclidean (IMAGE ((cmap:A->A->complex) v) (src v)),
      subtopology tp ((src:A->A->bool) v)) ((cinv:A->complex->A) v)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `complex_charted_space (tp:A topology,src,cmap,cinv)` THEN
    REWRITE_TAC[complex_charted_space; partial_homeomorphism;
                homeomorphic_maps] THEN
    DISCH_THEN(MP_TAC o SPEC `v:A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subtopology euclidean (IMAGE ((cmap:A->A->complex) v) (src v))`;
    `subtopology tp ((src:A->A->bool) v)`; `(cinv:A->complex->A) v`;
    `c:complex->bool`] IMAGE_COMPACT_IN) THEN
  ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEAN] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two divisors of degree 0 have the same class in the group of divisor      *)
(* classes of degree 0 if and only if their difference is principal.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_CLASS_EQ = prove
 (`!k l (h:A->B) d e.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0 /\
        curve_divisor_degree (k,l) h e = &0
        ==> (right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d =
             right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) e <=>
             frag_sub d e IN curve_principal_divisors (k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `e:(B->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM;
              FRAG_MODULE
               `frag_add (x:C frag) (frag_neg y) = frag_sub x y`] THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_REFL]);;

let CURVE_PIC0_CLASS_IN_CARRIER = prove
 (`!k l (h:A->B) d.
        field l /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d = &0
        ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d IN
            group_carrier(curve_pic0 (k,l) h)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `d:(B->bool)frag` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The difference of two places of a complex curve is a divisor of degree 0. *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_POINT_DIFFERENCE_COMPLEX = prove
 (`!(l:B ring) (h:complex->B) v w.
        field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
        curve_place (complex_ring,l) h v /\ curve_place (complex_ring,l) h w
        ==> frag_sub (frag_of v) (frag_of w) IN
            group_carrier
             (free_abelian_group {w | curve_place (complex_ring,l) h w}) /\
            curve_divisor_degree (complex_ring,l) h
             (frag_sub (frag_of v) (frag_of w)) = &0`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`{w | curve_place (complex_ring,l) (h:complex->B) w}`;
      `frag_of (v:B->bool)`; `frag_of (w:B->bool)`]
     FREE_ABELIAN_GROUP_ADD_SUB) THEN
    ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
    ASM_SIMP_TAC[CURVE_PLACE_DEGREE_COMPLEX] THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* The group law near the centre of a polydisc.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The lemma of one point at the centre c' = (c j + s / 2) of the polydisc,  *)
(* with the chart ball at P m itself in the place of the ball of the further *)
(* point: the balls of radius s / 4 around c' j and around the centre c j of *)
(* the chart at P j are disjoint. So for G p within r of G c' and q within   *)
(* rho of c m the divisors B p + [cinv (P m) q] and B p' + [P m] are         *)
(* linearly equivalent, where G p' is G p plus the integral from c m to q.   *)
(* The number ep bounds the integrals in the balls of radius rho, and n of   *)
(* them stay below r / 2.                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_CENTRE_STEP = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi.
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
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi)
        ==> ?r rho ep.
              &0 < r /\ &0 < rho /\ rho <= s /\ &0 < ep /\
              &n * ep < r / &2 /\
              (!w. (!i. i < n
                        ==> norm(w i -
                                 vsum {j | j < n}
                                      (\j. Phi j i (cmap (P j) (P j) +
                                                    Cx(s / &2)))) <
                            &2 * r)
                   ==> ?p. (!j. j < n ==> p j IN ball(cmap (P j) (P j),s)) /\
                           (!i. i < n
                                ==> vsum {j | j < n} (\j. Phi j i (p j)) =
                                    w i)) /\
              (!j i y. j < n /\ i < n /\ norm(y - cmap (P j) (P j)) < rho
                       ==> norm(Phi j i y - Phi j i (cmap (P j) (P j))) <
                           ep) /\
              (!m w q p p'.
                   m < n /\
                   (!i. i < n
                        ==> norm(w i -
                                 vsum {j | j < n}
                                      (\j. Phi j i (cmap (P j) (P j) +
                                                    Cx(s / &2)))) < r) /\
                   norm(q - cmap (P m) (P m)) < rho /\
                   (!j. j < n
                        ==> p j IN ball(cmap (P j) (P j),s) /\
                            p' j IN ball(cmap (P j) (P j),s)) /\
                   (!i. i < n
                        ==> vsum {j | j < n} (\j. Phi j i (p j)) = w i) /\
                   (!i. i < n
                        ==> vsum {j | j < n} (\j. Phi j i (p' j)) =
                            w i + (Phi m i q - Phi m i (cmap (P m) (P m))))
                   ==> frag_sub
                        (frag_add (iterate frag_add {j | j < n}
                                     (\j. frag_of (cinv (P j) (p j))))
                                  (frag_of (cinv (P m) q)))
                        (frag_add (iterate frag_add {j | j < n}
                                     (\j. frag_of (cinv (P j) (p' j))))
                                  (frag_of (P m))) IN
                       curve_principal_divisors (complex_ring,l) h)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas pd" THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  SUBGOAL_THEN `norm(Cx(s / &2)) = s / &2` (LABEL_TAC "ns") THENL
   [REWRITE_TAC[COMPLEX_NORM_CX] THEN USE_THEN "s0" MP_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:num. j < n
            ==> (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                  (P j) + Cx(s / &2) IN ball(cmap (P j) (P j),s)`
  (LABEL_TAC "z0b") THENL
   [GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[IN_BALL] THEN
    USE_THEN "ns" MP_TAC THEN USE_THEN "s0" MP_TAC THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:num y. y IN ball((cmap:(B->bool)->(B->bool)->complex)
                         ((P:num->B->bool) j) (P j) + Cx(s / &2),s / &4)
              ==> y IN ball(cmap (P j) (P j),s)`
  (LABEL_TAC "zb") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_BALL] THEN
    USE_THEN "ns" MP_TAC THEN USE_THEN "s0" MP_TAC THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  USE_THEN "d7" (MP_TAC o BETA_RULE o SPECL
   [`\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
               (P j) + Cx(s / &2)`;
    `(s:real) / &4`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "z0b" ACCEPT_TAC;
      USE_THEN "s0" MP_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dz:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "dz0") (LABEL_TAC "sz"))) THEN
  ABBREV_TAC `ep = ((dz:real) / &2) / (&2 * &n + &2)` THEN
  SUBGOAL_THEN
   `&0 < (ep:real) /\ ep * (&2 * &n + &2) = (dz:real) / &2 /\
    &0 <= &n * ep`
  (CONJUNCTS_THEN2 (LABEL_TAC "ep0") (CONJUNCTS_THEN2 (LABEL_TAC "epD")
    (LABEL_TAC "nep"))) THENL
   [SUBGOAL_THEN `&0 < &2 * &n + &2` ASSUME_TAC THENL
     [MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (ep:real)` ASSUME_TAC THENL
     [EXPAND_TAC "ep" THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REWRITE_TAC[REAL_HALF];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "ep" THEN MATCH_MP_TAC REAL_DIV_RMUL THEN
      UNDISCH_TAC `&0 < &2 * &n + &2` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{j:num | j < n} CROSS {i:num | i < n}`;
    `\p:num#num. (Phi:num->num->complex->complex) (FST p) (SND p)`;
    `\p:num#num.
        curve_read_differential (l:B ring) (h:complex->B)
          (tp,src,cmap,cinv) ((P:num->B->bool) (FST p))
          ((b:num->(B->B)->bool) (SND p)) (cmap (P (FST p)) (P (FST p)))`;
    `\p:num#num. (cmap:(B->bool)->(B->bool)->complex)
                   ((P:num->B->bool) (FST p)) (P (FST p))`;
    `ep:real`]
    HAS_COMPLEX_DERIVATIVE_FINITE_FAMILY_CONTINUOUS) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
    CONJ_TAC THENL [USE_THEN "ep0" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "d5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "d10") (LABEL_TAC "cont"))) THEN
  MAP_EVERY EXISTS_TAC
   [`(dz:real) / &2`; `min (d1:real) (s / &4)`; `ep:real`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_HALF];
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN USE_THEN "s0" MP_TAC THEN
    REAL_ARITH_TAC;
    USE_THEN "s0" MP_TAC THEN REAL_ARITH_TAC;
    USE_THEN "ep0" ACCEPT_TAC;
    USE_THEN "epD" MP_TAC THEN USE_THEN "ep0" MP_TAC THEN REAL_ARITH_TAC;
    X_GEN_TAC `w:num->complex` THEN REWRITE_TAC[REAL_HALF] THEN
    DISCH_TAC THEN USE_THEN "sz" (MP_TAC o SPEC `w:num->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pj") ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pj" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]);
    MAP_EVERY X_GEN_TAC [`j:num`; `i:num`; `y:complex`] THEN
    REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
    USE_THEN "cont" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `w:num->complex`; `q:complex`; `p:num->complex`;
    `p':num->complex`] THEN
  INTRO_TAC "mn wn qn pin gp gq" THEN
  USE_THEN "d2" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(m:num) < n`))) THEN
  SUBGOAL_THEN
   `!y. y IN ball((cmap:(B->bool)->(B->bool)->complex)
                    ((P:num->B->bool) m) (P m),min (d1:real) (s / &4))
        ==> y IN ball(cmap (P m) (P m),s) /\
            norm(y - cmap (P m) (P m)) < d1 /\
            dist(cmap (P m) (P m),y) < s / &4`
  (LABEL_TAC "bm") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
    USE_THEN "s0" MP_TAC THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) m)
      ((cmap:(B->bool)->(B->bool)->complex) (P m) (P m)) = P m`
  (LABEL_TAC "cen") THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `(P:num->B->bool) m`]
      CURVE_COMPLEX_CHARTS_CENTRE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
    `\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
               (P j) + Cx(s / &2)`;
    `(s:real) / &4`; `(dz:real) / &2`; `(P:num->B->bool) m`;
    `min (d1:real) (s / &4)`; `(Phi:num->num->complex->complex) m`;
    `w:num->complex`; `q:complex`;
    `(cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) m) (P m)`;
    `p:num->complex`; `p':num->complex`]
    CURVE_ABEL_POLYDISC_ONE_POINT)) THEN
  USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL [USE_THEN "s0" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_HALF]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:complex` THEN USE_THEN "zb" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num->complex` THEN REWRITE_TAC[REAL_HALF] THEN
    DISCH_TAC THEN USE_THEN "sz" (MP_TAC o SPEC `u:num->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:num->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yj") ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "yj" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
      (ASSUME `(j:num) < n`)))) THEN
    REWRITE_TAC[IN_BALL] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN USE_THEN "s0" MP_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ball((cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) m) (P m),
           s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_BALL THEN USE_THEN "s0" MP_TAC THEN
      REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    USE_THEN "d3" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "bm" (MP_TAC o SPEC `y:complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
    USE_THEN "d5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bm" (MP_TAC o SPEC `y:complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ep:real` THEN
    CONJ_TAC THENL
     [USE_THEN "cont" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "bm" (MP_TAC o SPEC `y:complex`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
      USE_THEN "nep" MP_TAC THEN USE_THEN "epD" MP_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `y:complex`; `y':complex`] THEN
    REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN INTRO_TAC "jn yb yc1 yc2" THEN
    DISCH_THEN(LABEL_TAC "eq") THEN
    USE_THEN "d4" (MP_TAC o REWRITE_RULE[IN_BALL] o SPECL
     [`j:num`; `m:num`; `y:complex`; `y':complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["yb"; "yc2"; "ns"; "s0"] THEN
      CONV_TAC NORM_ARITH;
      DISCH_THEN SUBST_ALL_TAC] THEN
    USE_THEN "d3" (MP_TAC o REWRITE_RULE[IN_BALL] o SPECL
     [`m:num`; `y:complex`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["yb"; "ns"; "s0"] THEN
       CONV_TAC NORM_ARITH;
       DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)]) THEN
    USE_THEN "d3" (MP_TAC o REWRITE_RULE[IN_BALL] o SPECL
     [`m:num`; `y':complex`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["yc2"; "s0"] THEN
       REAL_ARITH_TAC;
       DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)]) THEN
    DISCH_THEN(fun e1 -> DISCH_THEN(fun e2 -> USE_THEN "eq" (fun eq ->
      SUBST_ALL_TAC(TRANS (SYM e2)
        (TRANS (AP_TERM (rator(lhs(concl e2))) eq) e1))))) THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["yb"; "yc2"; "ns"; "s0"] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "wn" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_BALL] THEN USE_THEN "qn" MP_TAC THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[CENTRE_IN_BALL; REAL_LT_MIN] THEN
    USE_THEN "s0" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "pin" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "gp" ACCEPT_TAC; USE_THEN "gq" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The shift from the centre c' to the centre c: if G p is within r of G c'  *)
(* and y is the point of the polydisc with G y = G c + u', u' small, then    *)
(* B p + B y is linearly equivalent to B p' + B c, where G p' = G p + u'.    *)
(* The j-th point of y is traded against P j for j = 0, .., n - 1 in turn,   *)
(* by the step at the centre c': after m steps the sums are                  *)
(* G p + (sum over j < m of the integrals from c j to y j), within r of      *)
(* G c', and the divisor is B p + (sum over j < m of [y j] - [P j]) up to    *)
(* linear equivalence.                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_SHIFT = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi.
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
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi)
        ==> ?r. &0 < r /\
                (!u. (!i. i < n ==> norm(u i) < &2 * r)
                     ==> ?y. (!j. j < n
                                  ==> y j IN ball(cmap (P j) (P j),s)) /\
                             (!i. i < n
                                  ==> vsum {j | j < n} (\j. Phi j i (y j)) =
                                      vsum {j | j < n}
                                           (\j. Phi j i (cmap (P j) (P j))) +
                                      u i)) /\
                (!u. (!i. i < n ==> norm(u i) < &2 * r)
                     ==> ?p. (!j. j < n
                                  ==> p j IN ball(cmap (P j) (P j),s)) /\
                             (!i. i < n
                                  ==> vsum {j | j < n} (\j. Phi j i (p j)) =
                                      vsum {j | j < n}
                                           (\j. Phi j i (cmap (P j) (P j) +
                                                         Cx(s / &2))) +
                                      u i)) /\
                (!u u' y p p'.
                     (!i. i < n ==> norm(u i) < r /\ norm(u' i) < r) /\
                     (!j. j < n
                          ==> y j IN ball(cmap (P j) (P j),s) /\
                              p j IN ball(cmap (P j) (P j),s) /\
                              p' j IN ball(cmap (P j) (P j),s)) /\
                     (!i. i < n
                          ==> vsum {j | j < n} (\j. Phi j i (y j)) =
                              vsum {j | j < n}
                                   (\j. Phi j i (cmap (P j) (P j))) + u' i) /\
                     (!i. i < n
                          ==> vsum {j | j < n} (\j. Phi j i (p j)) =
                              vsum {j | j < n}
                                   (\j. Phi j i (cmap (P j) (P j) +
                                                 Cx(s / &2))) + u i) /\
                     (!i. i < n
                          ==> vsum {j | j < n} (\j. Phi j i (p' j)) =
                              vsum {j | j < n}
                                   (\j. Phi j i (cmap (P j) (P j) +
                                                 Cx(s / &2))) +
                              (u i + u' i))
                     ==> frag_sub
                          (frag_add
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (cinv (P j) (p j))))
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (cinv (P j) (y j)))))
                          (frag_add
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (cinv (P j) (p' j))))
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (P j)))) IN
                         curve_principal_divisors (complex_ring,l) h)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas pd" THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`]
    CURVE_ABEL_POLYDISC_CENTRE_STEP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` (X_CHOOSE_THEN `rho:real`
   (X_CHOOSE_THEN `ep:real` (fun th ->
     MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
      (zip ["r10"; "rho0"; "rhos"; "ep0"; "nep"; "sz"; "cont"; "stp"]
           (CONJUNCTS th)))))) THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  (ANTS_TAC THENL
    [USE_THEN "fl" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sg")]) THEN
  USE_THEN "d7" (MP_TAC o BETA_RULE o SPECL
   [`\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
               (P j)`;
    `rho:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dc:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "dc0") (LABEL_TAC "sc"))) THEN
  EXISTS_TAC `min ((r1:real) / &2) (dc / &2)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF];
    X_GEN_TAC `u:num->complex` THEN DISCH_THEN(LABEL_TAC "un") THEN
    USE_THEN "sc" (MP_TAC o SPEC
     `\i:num. vsum {j | j < n}
               (\j. (Phi:num->num->complex->complex) j i
                      ((cmap:(B->bool)->(B->bool)->complex)
                         ((P:num->B->bool) j) (P j))) +
              (u:num->complex) i`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:num->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zj") ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "zj" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]);
    X_GEN_TAC `u:num->complex` THEN DISCH_THEN(LABEL_TAC "un") THEN
    USE_THEN "sz" (MP_TAC o SPEC
     `\i:num. vsum {j | j < n}
               (\j. (Phi:num->num->complex->complex) j i
                      ((cmap:(B->bool)->(B->bool)->complex)
                         ((P:num->B->bool) j) (P j) + Cx(s / &2))) +
              (u:num->complex) i`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    USE_THEN "r10" MP_TAC THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`u:num->complex`; `u':num->complex`; `y:num->complex`;
    `p:num->complex`; `p':num->complex`] THEN
  INTRO_TAC "un mem gy gp gq" THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> norm((y:num->complex) j -
                 (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                   (P j)) < rho`
  (LABEL_TAC "yn") THENL
   [USE_THEN "sc" (MP_TAC o SPEC
     `\i:num. vsum {j | j < n}
               (\j. (Phi:num->num->complex->complex) j i
                      ((y:num->complex) j))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "gy" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]) THEN
      USE_THEN "un" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
        (ASSUME `(i:num) < n`)))) THEN
      USE_THEN "dc0" MP_TAC THEN CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "zj") (LABEL_TAC "zg"))) THEN
    USE_THEN "d6" (MP_TAC o SPECL [`z:num->complex`; `y:num->complex`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        USE_THEN "zj" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(j:num) < n`)]) THEN
        USE_THEN "mem" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(j:num) < n`)]);
        USE_THEN "zg" ACCEPT_TAC];
      DISCH_THEN(LABEL_TAC "zy")] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "zy" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(j:num) < n`))]) THEN
    USE_THEN "zj" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m i. m <= n /\ i < n
          ==> norm(vsum {j | j < m}
                    (\j. (Phi:num->num->complex->complex) j i
                           ((y:num->complex) j) -
                         Phi j i ((cmap:(B->bool)->(B->bool)->complex)
                                    ((P:num->B->bool) j) (P j)))) <
              r1 / &2`
  (LABEL_TAC "sb") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&n * (ep:real)` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "nep" ACCEPT_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(CARD {j:num | j < m}) * (ep:real)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_BOUND THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `(j:num) < n` ASSUME_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `m:num` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN USE_THEN "cont" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "yn" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CARD_NUMSEG_LT] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_OF_NUM_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m <= n
        ==> !q. (!j. j < n
                     ==> q j IN ball((cmap:(B->bool)->(B->bool)->complex)
                                       ((P:num->B->bool) j) (P j),s)) /\
                (!i. i < n
                     ==> vsum {j | j < n}
                           (\j. (Phi:num->num->complex->complex) j i (q j)) =
                         vsum {j | j < n}
                           (\j. Phi j i (cmap (P j) (P j) + Cx(s / &2))) +
                         (u:num->complex) i +
                         vsum {j | j < m}
                           (\j. Phi j i ((y:num->complex) j) -
                                Phi j i (cmap (P j) (P j))))
                ==> frag_sub
                     (frag_add
                       (iterate frag_add {j | j < n}
                          (\j. frag_of ((cinv:(B->bool)->complex->(B->bool))
                                          (P j) ((p:num->complex) j))))
                       (iterate frag_add {j | j < m}
                          (\j. frag_sub (frag_of (cinv (P j) (y j)))
                                        (frag_of (P j)))))
                     (iterate frag_add {j | j < n}
                        (\j. frag_of (cinv (P j) (q j)))) IN
                    curve_principal_divisors (complex_ring,l) (h:complex->B)`
  (LABEL_TAC "ind") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LE_0; CONJUNCT1 NUMSEG_CLAUSES_LT; VSUM_CLAUSES;
                  MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
                  NEUTRAL_FRAG_ADD; COMPLEX_VEC_0; COMPLEX_ADD_RID;
                  FRAG_MODULE
                   `frag_sub (frag_add (a:A frag) frag_0) c =
                    frag_sub a c`] THEN
      X_GEN_TAC `q:num->complex` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qin") (LABEL_TAC "qg")) THEN
      USE_THEN "d6" (MP_TAC o SPECL [`q:num->complex`; `p:num->complex`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
         [USE_THEN "qin" (fun th -> REWRITE_TAC[MATCH_MP th
            (ASSUME `(j:num) < n`)]) THEN
          USE_THEN "mem" (fun th -> REWRITE_TAC[MATCH_MP th
            (ASSUME `(j:num) < n`)]);
          USE_THEN "qg" (fun th -> REWRITE_TAC[MATCH_MP th
            (ASSUME `(j:num) < n`)]) THEN
          USE_THEN "gp" (fun th -> REWRITE_TAC[MATCH_MP th
            (ASSUME `(j:num) < n`)])];
        DISCH_THEN(LABEL_TAC "qp")] THEN
      SUBGOAL_THEN
       `iterate frag_add {j | j < n}
          (\j. frag_of ((cinv:(B->bool)->complex->(B->bool))
                          ((P:num->B->bool) j) ((q:num->complex) j))) =
        iterate frag_add {j | j < n}
          (\j. frag_of (cinv (P j) ((p:num->complex) j)))`
      (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        USE_THEN "qp" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(j:num) < n`)]);
        ALL_TAC] THEN
      REWRITE_TAC[FRAG_MODULE `frag_sub (a:A frag) a = frag_0`] THEN
      USE_THEN "sg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP];
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "ih") THEN DISCH_TAC THEN
    SUBGOAL_THEN `m < n /\ m <= n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `SUC m <= n` THEN ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "ih" (fun th ->
      LABEL_TAC "ih" (MATCH_MP th (ASSUME `m <= (n:num)`))) THEN
    REWRITE_TAC[MATCH_MP ITERATE_CLAUSES_NUMSEG_LT MONOIDAL_FRAG_ADD] THEN
    SIMP_TAC[NUMSEG_CLAUSES_LT; VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
             LT_REFL] THEN
    X_GEN_TAC `pb:num->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bin") (LABEL_TAC "bg")) THEN
    USE_THEN "sz" (MP_TAC o SPEC
     `\i:num. vsum {j | j < n}
               (\j. (Phi:num->num->complex->complex) j i
                      ((cmap:(B->bool)->(B->bool)->complex)
                         ((P:num->B->bool) j) (P j) + Cx(s / &2))) +
              (u:num->complex) i +
              vsum {j | j < m}
               (\j. Phi j i ((y:num->complex) j) -
                    Phi j i (cmap (P j) (P j)))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "sb" (MP_TAC o SPECL [`m:num`; `i:num`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      USE_THEN "un" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th
        (ASSUME `(i:num) < n`)))) THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `pa:num->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "ag"))) THEN
    USE_THEN "ih" (MP_TAC o SPEC `pa:num->complex`) THEN
    (ANTS_TAC THENL
      [CONJ_TAC THENL [USE_THEN "ain" ACCEPT_TAC; USE_THEN "ag" ACCEPT_TAC];
       DISCH_THEN(LABEL_TAC "e1")]) THEN
    USE_THEN "stp" (MP_TAC o SPECL
     [`m:num`;
      `\i:num. vsum {j | j < n}
                (\j. (Phi:num->num->complex->complex) j i
                       ((cmap:(B->bool)->(B->bool)->complex)
                          ((P:num->B->bool) j) (P j) + Cx(s / &2))) +
               (u:num->complex) i +
               vsum {j | j < m}
                (\j. Phi j i ((y:num->complex) j) -
                     Phi j i (cmap (P j) (P j)))`;
      `(y:num->complex) m`; `pa:num->complex`; `pb:num->complex`]) THEN
    REWRITE_TAC[] THEN
    (ANTS_TAC THENL
      [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       CONJ_TAC THENL
        [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         USE_THEN "sb" (MP_TAC o SPECL [`m:num`; `i:num`]) THEN
         (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
         USE_THEN "un" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th
           (ASSUME `(i:num) < n`)))) THEN
         CONV_TAC NORM_ARITH;
         ALL_TAC] THEN
       CONJ_TAC THENL
        [USE_THEN "yn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       CONJ_TAC THENL
        [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
         USE_THEN "ain" (fun th -> REWRITE_TAC[MATCH_MP th
           (ASSUME `(j:num) < n`)]) THEN
         USE_THEN "bin" (fun th -> REWRITE_TAC[MATCH_MP th
           (ASSUME `(j:num) < n`)]);
         ALL_TAC] THEN
       CONJ_TAC THENL [USE_THEN "ag" ACCEPT_TAC; ALL_TAC] THEN
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       USE_THEN "bg" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(i:num) < n`)]) THEN
       CONV_TAC COMPLEX_RING;
       DISCH_THEN(LABEL_TAC "e2")]) THEN
    USE_THEN "sg" (fun sg -> USE_THEN "e1" (fun e1 -> USE_THEN "e2" (fun e2 ->
      MP_TAC(MATCH_MP IN_SUBGROUP_MUL (CONJ sg (CONJ e1 e2)))))) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  USE_THEN "ind" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `p':num->complex`) THEN
  SIMP_TAC[VSUM_SUB; ITERATE_FRAG_SUB; FINITE_NUMSEG_LT] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
     [USE_THEN "mem" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]);
      USE_THEN "gq" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]) THEN
      USE_THEN "gy" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* The group law near the centre of the polydisc: B y12 + B c is linearly    *)
(* equivalent to B y1 + B y2 when G y1 = G c + u1, G y2 = G c + u2 and       *)
(* G y12 = G c + (u1 + u2) with u1, u2 small. With the points p1, p12 over   *)
(* G c' + u1 and G c' + (u1 + u2) the shift gives B c' + B y1 ~ B p1 + B c,  *)
(* B c' + B y12 ~ B p12 + B c and B p1 + B y2 ~ B p12 + B c.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_ADDITIVE = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi.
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
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi)
        ==> ?r. &0 < r /\
                (!u. (!i. i < n ==> norm(u i) < &2 * r)
                     ==> ?y. (!j. j < n
                                  ==> y j IN ball(cmap (P j) (P j),s)) /\
                             (!i. i < n
                                  ==> vsum {j | j < n} (\j. Phi j i (y j)) =
                                      vsum {j | j < n}
                                           (\j. Phi j i (cmap (P j) (P j))) +
                                      u i)) /\
                (!u1 u2 y1 y2 y12.
                     (!i. i < n ==> norm(u1 i) < r /\ norm(u2 i) < r) /\
                     (!j. j < n
                          ==> y1 j IN ball(cmap (P j) (P j),s) /\
                              y2 j IN ball(cmap (P j) (P j),s) /\
                              y12 j IN ball(cmap (P j) (P j),s)) /\
                     (!i. i < n
                          ==> vsum {j | j < n} (\j. Phi j i (y1 j)) =
                              vsum {j | j < n}
                                   (\j. Phi j i (cmap (P j) (P j))) + u1 i) /\
                     (!i. i < n
                          ==> vsum {j | j < n} (\j. Phi j i (y2 j)) =
                              vsum {j | j < n}
                                   (\j. Phi j i (cmap (P j) (P j))) + u2 i) /\
                     (!i. i < n
                          ==> vsum {j | j < n} (\j. Phi j i (y12 j)) =
                              vsum {j | j < n}
                                   (\j. Phi j i (cmap (P j) (P j))) +
                              (u1 i + u2 i))
                     ==> frag_sub
                          (frag_add
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (cinv (P j) (y12 j))))
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (P j))))
                          (frag_add
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (cinv (P j) (y1 j))))
                            (iterate frag_add {j | j < n}
                               (\j. frag_of (cinv (P j) (y2 j))))) IN
                         curve_principal_divisors (complex_ring,l) h)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas pd" THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`]
    CURVE_ABEL_POLYDISC_SHIFT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` (CONJUNCTS_THEN2 (LABEL_TAC "r10")
   (CONJUNCTS_THEN2 (LABEL_TAC "ec") (CONJUNCTS_THEN2 (LABEL_TAC "ez")
     (LABEL_TAC "sh"))))) THEN
  USE_THEN "pd" (LABEL_TAC "s0" o CONJUNCT1 o
    REWRITE_RULE[curve_abel_polydisc]) THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  (ANTS_TAC THENL
    [USE_THEN "fl" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sg")]) THEN
  EXISTS_TAC `(r1:real) / &2` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_HALF];
    X_GEN_TAC `u:num->complex` THEN REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(LABEL_TAC "un") THEN USE_THEN "ec" MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    USE_THEN "r10" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`u1:num->complex`; `u2:num->complex`; `y1:num->complex`;
    `y2:num->complex`; `y12:num->complex`] THEN
  INTRO_TAC "un mem g1 g2 g12" THEN
  SUBGOAL_THEN
   `!j:num. j < n
            ==> (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                  (P j) + Cx(s / &2) IN ball(cmap (P j) (P j),s)`
  (LABEL_TAC "z0b") THENL
   [GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[IN_BALL] THEN
    MP_TAC(SPEC `(s:real) / &2` COMPLEX_NORM_CX) THEN
    USE_THEN "s0" MP_TAC THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  USE_THEN "ez" (MP_TAC o SPEC `u1:num->complex`) THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
     USE_THEN "r10" MP_TAC THEN CONV_TAC NORM_ARITH;
     ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:num->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "p1in") (LABEL_TAC "p1g"))) THEN
  USE_THEN "ez" (MP_TAC o SPEC `\i:num. (u1:num->complex) i + u2 i`) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     USE_THEN "un" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
     USE_THEN "r10" MP_TAC THEN CONV_TAC NORM_ARITH;
     ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `p12:num->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "p12in") (LABEL_TAC "p12g"))) THEN
  MAP_EVERY (fun (lab,tms) ->
    USE_THEN "sh" (MP_TAC o SPECL tms) THEN
    REWRITE_TAC[COMPLEX_NORM_0; COMPLEX_ADD_RID; COMPLEX_ADD_LID] THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       MAP_EVERY (fun l -> USE_THEN l (fun th ->
         REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < n`)]))
        ["mem"; "z0b"; "p1in"; "p12in"; "g1"; "g2"; "g12"; "p1g"; "p12g"] THEN
       USE_THEN "un" (fun th ->
         MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
       USE_THEN "r10" MP_TAC THEN CONV_TAC NORM_ARITH;
       DISCH_THEN(LABEL_TAC lab)]))
   ["e1",
    [`\i:num. Cx(&0)`; `u1:num->complex`; `y1:num->complex`;
     `\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                (P j) + Cx(s / &2)`;
     `p1:num->complex`];
    "e2",
    [`\i:num. Cx(&0)`; `\i:num. (u1:num->complex) i + u2 i`;
     `y12:num->complex`;
     `\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                (P j) + Cx(s / &2)`;
     `p12:num->complex`];
    "e3",
    [`u1:num->complex`; `u2:num->complex`; `y2:num->complex`;
     `p1:num->complex`; `p12:num->complex`]] THEN
  USE_THEN "sg" (fun sg -> USE_THEN "e1" (fun e1 -> USE_THEN "e2" (fun e2 ->
    USE_THEN "e3" (fun e3 ->
      MP_TAC(MATCH_MP IN_SUBGROUP_MUL (CONJ sg (CONJ e2
        (MATCH_MP IN_SUBGROUP_INV (CONJ sg
          (MATCH_MP IN_SUBGROUP_MUL (CONJ sg (CONJ e1 e3)))))))))))) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* ========================================================================= *)
(* The classes of the differences of two points of a small chart ball.       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place Q0 that lies on none of the closed discs of radius rho around the *)
(* points of a point a of the polydisc. These discs are compact, so closed,  *)
(* and Q0 has a chart ball outside them, with primitives Phi1 that vary by   *)
(* less than e on it, such that the lemma of one point applies at the centre *)
(* a: B a + [cinv Q0 q] is linearly equivalent to B p + [cinv Q0 q'] when    *)
(* G p = G a + (Phi1 q - Phi1 q').                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_OUTER_POINT = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi (a:num->complex) rho (Q0:B->bool) e.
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
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi) /\
        &0 < rho /\ &0 < e /\
        (!j. j < n ==> cball(a j,rho) SUBSET ball(cmap (P j) (P j),s)) /\
        curve_place (complex_ring,l) h Q0 /\
        (!j y. j < n /\ y IN cball(a j,rho) ==> ~(cinv (P j) y = Q0))
        ==> ?rho0 (Phi1:num->complex->complex).
              &0 < rho0 /\
              ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
              (!y. y IN ball(cmap Q0 Q0,rho0)
                   ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                       cinv Q0 y IN src Q0 /\ cmap Q0 (cinv Q0 y) = y) /\
              (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho0)
                     ==> (Phi1 i has_complex_derivative
                          curve_read_differential l h (tp,src,cmap,cinv) Q0
                            (b i) y) (at y)) /\
              (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho0)
                     ==> norm(Phi1 i y - Phi1 i (cmap Q0 Q0)) < e) /\
              (!q q' p.
                   q IN ball(cmap Q0 Q0,rho0) /\
                   q' IN ball(cmap Q0 Q0,rho0) /\
                   (!j. j < n ==> p j IN ball(cmap (P j) (P j),s)) /\
                   (!i. i < n
                        ==> vsum {j | j < n} (\j. Phi j i (p j)) =
                            vsum {j | j < n} (\j. Phi j i (a j)) +
                            (Phi1 i q - Phi1 i q'))
                   ==> frag_sub
                        (frag_add (iterate frag_add {j | j < n}
                                     (\j. frag_of (cinv (P j) (a j))))
                                  (frag_of (cinv Q0 q)))
                        (frag_add (iterate frag_add {j | j < n}
                                     (\j. frag_of (cinv (P j) (p j))))
                                  (frag_of (cinv Q0 q'))) IN
                       curve_principal_divisors (complex_ring,l) h)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fe tr fin co can ch man cpt hau con mer inj bas pd " ^
             "rp ep cb pq out") THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `n:num`;
                 `b:num->(B->B)->bool`]
    CURVE_REGULAR_DIFFERENTIALS_BASIS_REGULAR) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "reg")]) THEN
  USE_THEN "ch" (fun th ->
    let th' = GEN_REWRITE_RULE I [curve_complex_charts] th in
    LABEL_TAC "tps" (CONJUNCT1 th') THEN LABEL_TAC "chs" (CONJUNCT2 th')) THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> (a:num->complex) j IN
            ball((cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                   (P j),s)`
  (LABEL_TAC "ain") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "cb" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(j:num) < n`))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CENTRE_IN_CBALL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> closed_in (tp:(B->bool)topology)
             (IMAGE ((cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j))
                    (cball((a:num->complex) j,rho)))`
  (LABEL_TAC "clo") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC COMPLEX_CHARTED_SPACE_CLOSED_IMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`] THEN
    ASM_REWRITE_TAC[COMPACT_CBALL; IN_ELIM_THM] THEN
    USE_THEN "d2" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(j:num) < n`))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ball((cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j) (P j),
           s)` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "cb" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `ds = UNIONS (IMAGE (\j. IMAGE ((cinv:(B->bool)->complex->(B->bool))
                                     ((P:num->B->bool) j))
                                  (cball((a:num->complex) j,rho)))
                       {j | j < n})` THEN
  SUBGOAL_THEN `closed_in (tp:(B->bool)topology) ds` (LABEL_TAC "dcl") THENL
   [EXPAND_TAC "ds" THEN MATCH_MP_TAC CLOSED_IN_UNIONS THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    USE_THEN "clo" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->bool.
        w IN ds <=>
        ?j y. j < n /\ y IN cball((a:num->complex) j,rho) /\
              w = (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j) y`
  (LABEL_TAC "dsm") THENL
   [EXPAND_TAC "ds" THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `Q0:B->bool`; `topspace (tp:(B->bool)topology) DIFF ds`]
    CURVE_CHART_GOOD_BALL) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 9 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL [USE_THEN "reg" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_DIFF THEN ASM_REWRITE_TAC[OPEN_IN_TOPSPACE];
      ALL_TAC] THEN
    REWRITE_TAC[IN_DIFF] THEN CONJ_TAC THENL
     [USE_THEN "tps" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      USE_THEN "pq" ACCEPT_TAC;
      USE_THEN "dsm" (fun th -> REWRITE_TAC[th; NOT_EXISTS_THM]) THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `y:complex`] THEN STRIP_TAC THEN
      USE_THEN "out" (fun th -> MP_TAC(MATCH_MP th (CONJ
        (ASSUME `(j:num) < n`)
        (ASSUME `(y:complex) IN cball((a:num->complex) j,rho)`)))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rhoA:real`
   (X_CHOOSE_THEN `PhiA:num->complex->complex` (fun th ->
     MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
      (zip ["rA0"; "gpl"; "gsub"; "good"; "inW"; "prA"] (CONJUNCTS th))))) THEN
  USE_THEN "d7" (MP_TAC o SPECL [`a:num->complex`; `rho:real`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "ain" ACCEPT_TAC; USE_THEN "rp" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dA:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "dA0") (LABEL_TAC "sA"))) THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`; `PhiA:num->complex->complex`;
    `\i:num. curve_read_differential (l:B ring) (h:complex->B)
               (tp,src,cmap,cinv) (Q0:B->bool) ((b:num->(B->B)->bool) i)
               (cmap Q0 Q0)`;
    `\i:num. (cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0`;
    `min (e:real) ((dA / &2) / &2)`]
    HAS_COMPLEX_DERIVATIVE_FINITE_FAMILY_CONTINUOUS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "prA" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dB:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "dB0") (LABEL_TAC "cnt"))) THEN
  SUBGOAL_THEN
   `!y. y IN ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
                  min (rhoA:real) dB)
        ==> y IN ball(cmap Q0 Q0,rhoA) /\ norm(y - cmap Q0 Q0) < dB`
  (LABEL_TAC "bq") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
         min (rhoA:real) dB) SUBSET IMAGE (cmap Q0) (src Q0)`
  (LABEL_TAC "bsub") THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,rhoA)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
      USE_THEN "gsub" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`min (rhoA:real) dB`; `PhiA:num->complex->complex`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN];
    USE_THEN "bsub" ACCEPT_TAC;
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    USE_THEN "bq" (fun bq -> USE_THEN "good" (fun gd ->
      MP_TAC(MATCH_MP gd (CONJUNCT1(MATCH_MP bq (ASSUME
       `(y:complex) IN
        ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
             min (rhoA:real) dB)`)))))) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
    USE_THEN "prA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bq" (fun bq -> REWRITE_TAC[MATCH_MP bq (ASSUME
     `(y:complex) IN
      ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
           min (rhoA:real) dB)`)]);
    MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `min (e:real) ((dA / &2) / &2)` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    USE_THEN "cnt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bq" (fun bq -> REWRITE_TAC[MATCH_MP bq (ASSUME
     `(y:complex) IN
      ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
           min (rhoA:real) dB)`)]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:complex`; `q':complex`; `p:num->complex`] THEN
  INTRO_TAC "qb qb' pin pg" THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
    `a:num->complex`; `rho:real`; `(dA:real) / &2`; `Q0:B->bool`;
    `min (rhoA:real) dB`; `PhiA:num->complex->complex`;
    `\i:num. vsum {j | j < n}
              (\j. (Phi:num->num->complex->complex) j i
                     ((a:num->complex) j))`;
    `q:complex`; `q':complex`; `a:num->complex`; `p:num->complex`]
    CURVE_ABEL_POLYDISC_ONE_POINT)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL [USE_THEN "rp" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_HALF]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `cball((a:num->complex) j,rho)` THEN
    REWRITE_TAC[BALL_SUBSET_CBALL] THEN USE_THEN "cb" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num->complex` THEN REWRITE_TAC[REAL_HALF] THEN
    DISCH_TAC THEN USE_THEN "sA" (MP_TAC o SPEC `u:num->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:num->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yj") ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "yj" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
      (ASSUME `(j:num) < n`)))) THEN
    REWRITE_TAC[IN_BALL] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "bsub" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    USE_THEN "bq" (fun bq -> USE_THEN "good" (fun gd ->
      ACCEPT_TAC(MATCH_MP gd (CONJUNCT1(MATCH_MP bq (ASSUME
       `(y:complex) IN
        ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
             min (rhoA:real) dB)`))))));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
    USE_THEN "prA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bq" (fun bq -> REWRITE_TAC[MATCH_MP bq (ASSUME
     `(y:complex) IN
      ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
           min (rhoA:real) dB)`)]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `min (e:real) ((dA / &2) / &2)` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    USE_THEN "cnt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bq" (fun bq -> REWRITE_TAC[MATCH_MP bq (ASSUME
     `(y:complex) IN
      ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
           min (rhoA:real) dB)`)]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `y:complex`; `y':complex`] THEN
    STRIP_TAC THEN DISCH_TAC THEN
    USE_THEN "bq" (fun bq -> USE_THEN "inW" (fun iw ->
     USE_THEN "dsm" (fun dsm ->
      MP_TAC(REWRITE_RULE[IN_DIFF; dsm] (MATCH_MP iw
       (CONJUNCT1(MATCH_MP bq (ASSUME
         `(y':complex) IN
          ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
               min (rhoA:real) dB)`)))))))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `y:complex`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`(a:num->complex) j`; `rho:real`] BALL_SUBSET_CBALL) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[VECTOR_SUB_REFL; NORM_0] THEN ASM_REWRITE_TAC[REAL_HALF];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "qb" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "qb'" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "ain" MATCH_MP_TAC; USE_THEN "pin" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REWRITE_TAC[]; USE_THEN "pg" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Every place Q0 has a chart ball with primitives Phi1, varying by less     *)
(* than e on it, such that for q, q' in the ball and the point y of the      *)
(* polydisc with G y = G c + (Phi1 q - Phi1 q') the divisor                  *)
(* (B y - B c) - ([cinv Q0 q] - [cinv Q0 q']) is principal. The place Q0     *)
(* lies off the closed discs of radius s / 8 around c, or off those around   *)
(* c'; in the second case the lemma at the centre c' gives a point p with    *)
(* G p = G c' + (Phi1 q - Phi1 q') and B c' + [q] ~ B p + [q'], and the      *)
(* shift gives B c' + B y ~ B p + B c.                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_POINT_CLASS = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi (Q0:B->bool) e.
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
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi) /\
        curve_place (complex_ring,l) h Q0 /\ &0 < e
        ==> ?rho0 (Phi1:num->complex->complex).
              &0 < rho0 /\
              ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
              (!y. y IN ball(cmap Q0 Q0,rho0)
                   ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                       cinv Q0 y IN src Q0 /\ cmap Q0 (cinv Q0 y) = y) /\
              (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho0)
                     ==> (Phi1 i has_complex_derivative
                          curve_read_differential l h (tp,src,cmap,cinv) Q0
                            (b i) y) (at y)) /\
              (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho0)
                     ==> norm(Phi1 i y - Phi1 i (cmap Q0 Q0)) < e) /\
              (!q q' y.
                   q IN ball(cmap Q0 Q0,rho0) /\
                   q' IN ball(cmap Q0 Q0,rho0) /\
                   (!j. j < n ==> y j IN ball(cmap (P j) (P j),s)) /\
                   (!i. i < n
                        ==> vsum {j | j < n} (\j. Phi j i (y j)) =
                            vsum {j | j < n}
                                 (\j. Phi j i (cmap (P j) (P j))) +
                            (Phi1 i q - Phi1 i q'))
                   ==> frag_sub
                        (frag_sub (iterate frag_add {j | j < n}
                                     (\j. frag_of (cinv (P j) (y j))))
                                  (iterate frag_add {j | j < n}
                                     (\j. frag_of (P j))))
                        (frag_sub (frag_of (cinv Q0 q))
                                  (frag_of (cinv Q0 q'))) IN
                       curve_principal_divisors (complex_ring,l) h)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fe tr fin co can ch man cpt hau con mer inj bas pd " ^
             "pq ep") THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  SUBGOAL_THEN `norm(Cx(s / &2)) = s / &2` (LABEL_TAC "ns") THENL
   [REWRITE_TAC[COMPLEX_NORM_CX] THEN USE_THEN "s0" MP_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:num. j < n
            ==> (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                  (P j) + Cx(s / &2) IN ball(cmap (P j) (P j),s)`
  (LABEL_TAC "z0b") THENL
   [GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[IN_BALL] THEN
    USE_THEN "ns" MP_TAC THEN USE_THEN "s0" MP_TAC THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`]
    CURVE_ABEL_POLYDISC_SHIFT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:real` (CONJUNCTS_THEN2 (LABEL_TAC "rs0")
   (CONJUNCTS_THEN2 (LABEL_TAC "ec") (CONJUNCTS_THEN2 (LABEL_TAC "ez")
     (LABEL_TAC "sh"))))) THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  (ANTS_TAC THENL
    [USE_THEN "fl" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sg")]) THEN
  SUBGOAL_THEN
   `iterate frag_add {j | j < n}
      (\j. frag_of ((cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                      ((cmap:(B->bool)->(B->bool)->complex) (P j) (P j)))) =
    iterate frag_add {j | j < n} (\j. frag_of (P j))`
  (LABEL_TAC "bc") THENL
   [MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `(P:num->B->bool) j`]
      CURVE_COMPLEX_CHARTS_CENTRE) THEN
    USE_THEN "d2" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!j y. j < n /\
          y IN cball((cmap:(B->bool)->(B->bool)->complex)
                       ((P:num->B->bool) j) (P j),s / &8)
          ==> ~((cinv:(B->bool)->complex->(B->bool)) (P j) y = (Q0:B->bool))`
  THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
      `\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                 (P j)`;
      `(s:real) / &8`; `Q0:B->bool`; `e:real`]
      CURVE_ABEL_POLYDISC_OUTER_POINT)) THEN
    ANTS_TAC THENL
     [REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      CONJ_TAC THENL [USE_THEN "s0" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "ep" ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN GEN_TAC THEN
        USE_THEN "s0" MP_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho0:real`
     (X_CHOOSE_THEN `Phi1:num->complex->complex` (fun th ->
       MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
        (zip ["o1"; "o2"; "o3"; "o4"; "o5"; "o6"] (CONJUNCTS th))))) THEN
    MAP_EVERY EXISTS_TAC [`rho0:real`; `Phi1:num->complex->complex`] THEN
    REPLICATE_TAC 5 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MAP_EVERY X_GEN_TAC [`q:complex`; `q':complex`; `y:num->complex`] THEN
    INTRO_TAC "qb qb' yin yg" THEN
    USE_THEN "o6" (MP_TAC o SPECL
     [`q:complex`; `q':complex`; `y:num->complex`]) THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [USE_THEN "qb" ACCEPT_TAC; USE_THEN "qb'" ACCEPT_TAC;
         USE_THEN "yin" ACCEPT_TAC; USE_THEN "yg" ACCEPT_TAC];
       ALL_TAC]) THEN
    USE_THEN "bc" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun e1 -> USE_THEN "sg" (fun sg ->
      MP_TAC(MATCH_MP IN_SUBGROUP_INV (CONJ sg e1)))) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `y0:complex`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "kn") (LABEL_TAC "y0b"))
     (LABEL_TAC "y0q"))) o
   REWRITE_RULE[NOT_FORALL_THM; NOT_IMP; IN_CBALL]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
    `\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
               (P j) + Cx(s / &2)`;
    `(s:real) / &8`; `Q0:B->bool`; `min (e:real) (rs / &2)`]
    CURVE_ABEL_POLYDISC_OUTER_POINT)) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL [USE_THEN "s0" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF]; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[SUBSET; IN_CBALL; IN_BALL] THEN GEN_TAC THEN
      USE_THEN "ns" MP_TAC THEN USE_THEN "s0" MP_TAC THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `y:complex`] THEN
    REWRITE_TAC[IN_CBALL] THEN INTRO_TAC "jn yb" THEN
    DISCH_THEN(LABEL_TAC "eq") THEN
    USE_THEN "d4" (MP_TAC o REWRITE_RULE[IN_BALL] o SPECL
     [`j:num`; `k:num`; `y:complex`; `y0:complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["y0b"; "yb"; "ns"; "s0"] THEN
      CONV_TAC NORM_ARITH;
      DISCH_THEN SUBST_ALL_TAC] THEN
    USE_THEN "d3" (MP_TAC o REWRITE_RULE[IN_BALL] o SPECL
     [`k:num`; `y:complex`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["yb"; "ns"; "s0"] THEN
       CONV_TAC NORM_ARITH;
       DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)]) THEN
    USE_THEN "d3" (MP_TAC o REWRITE_RULE[IN_BALL] o SPECL
     [`k:num`; `y0:complex`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["y0b"; "s0"] THEN
       REAL_ARITH_TAC;
       DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2)]) THEN
    DISCH_THEN(fun e1 -> DISCH_THEN(fun e2 -> USE_THEN "eq" (fun eq ->
      USE_THEN "y0q" (fun y0q ->
        SUBST_ALL_TAC(TRANS (SYM e2)
          (TRANS (AP_TERM (rator(lhs(concl e2))) (TRANS eq (SYM y0q)))
                 e1)))))) THEN
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["y0b"; "yb"; "ns"; "s0"] THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho0:real`
   (X_CHOOSE_THEN `Phi1:num->complex->complex` (fun th ->
     MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
      (zip ["o1"; "o2"; "o3"; "o4"; "o5"; "o6"] (CONJUNCTS th))))) THEN
  MAP_EVERY EXISTS_TAC [`rho0:real`; `Phi1:num->complex->complex`] THEN
  REPLICATE_TAC 4 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `y:complex`] THEN
    DISCH_THEN(fun th -> USE_THEN "o5" (fun o5 -> MP_TAC(MATCH_MP o5 th))) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:complex`; `q':complex`; `y:num->complex`] THEN
  INTRO_TAC "qb qb' yin yg" THEN
  SUBGOAL_THEN
   `!i. i < n ==> norm((Phi1:num->complex->complex) i q - Phi1 i q') < rs`
  (LABEL_TAC "In") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "qb" (fun qb -> USE_THEN "qb'" (fun qb' ->
     USE_THEN "o5" (fun th ->
      MP_TAC(MATCH_MP th (CONJ (ASSUME `(i:num) < n`) qb)) THEN
      MP_TAC(MATCH_MP th (CONJ (ASSUME `(i:num) < n`) qb'))))) THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  USE_THEN "ez" (MP_TAC o SPEC
   `\i:num. (Phi1:num->complex->complex) i q - Phi1 i q'`) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     USE_THEN "In" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
     USE_THEN "rs0" MP_TAC THEN REAL_ARITH_TAC;
     ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "pin") (LABEL_TAC "pg"))) THEN
  USE_THEN "o6" (MP_TAC o SPECL
   [`q:complex`; `q':complex`; `p:num->complex`]) THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [USE_THEN "qb" ACCEPT_TAC; USE_THEN "qb'" ACCEPT_TAC;
       USE_THEN "pin" ACCEPT_TAC; USE_THEN "pg" ACCEPT_TAC];
     DISCH_THEN(LABEL_TAC "e1")]) THEN
  USE_THEN "sh" (MP_TAC o SPECL
   [`\i:num. Cx(&0)`;
    `\i:num. (Phi1:num->complex->complex) i q - Phi1 i q'`;
    `y:num->complex`;
    `\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
               (P j) + Cx(s / &2)`;
    `p:num->complex`]) THEN
  REWRITE_TAC[COMPLEX_NORM_0; COMPLEX_ADD_RID; COMPLEX_ADD_LID] THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     MAP_EVERY (fun l -> USE_THEN l (fun th ->
       REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < n`)]))
      ["yin"; "z0b"; "pin"; "yg"; "pg"] THEN
     USE_THEN "In" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
     USE_THEN "rs0" MP_TAC THEN REAL_ARITH_TAC;
     DISCH_THEN(LABEL_TAC "e2")]) THEN
  USE_THEN "sg" (fun sg -> USE_THEN "e1" (fun e1 -> USE_THEN "e2" (fun e2 ->
    MP_TAC(MATCH_MP IN_SUBGROUP_MUL (CONJ sg (CONJ e2
      (MATCH_MP IN_SUBGROUP_INV (CONJ sg e1)))))))) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* ========================================================================= *)
(* The inverse of the Abel-Jacobi map.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inverse near 0: psi u = the class of B y - B c, where y is the point  *)
(* of the polydisc with G y = G c + u. It is additive near 0 by the group    *)
(* law at the centre; psi u is the neutral class only when y = c, since      *)
(* there is no pencil inside the polydisc; and it sends a difference of      *)
(* primitives in a small chart ball at any place to the class of the         *)
(* difference of the two points.                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE_LOCAL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi.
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
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi)
        ==> ?(psi:(num->complex)->(B->bool)frag->bool) r0.
              &0 < r0 /\
              (!u. (!i. i < n ==> norm(u i) < r0)
                   ==> psi u IN
                       group_carrier(curve_pic0 (complex_ring,l) h)) /\
              (!u v. (!i. i < n
                          ==> norm(u i) < r0 /\ norm(v i) < r0 /\
                              norm(u i + v i) < r0)
                     ==> psi (RESTRICTION {i | i < n} (\i. u i + v i)) =
                         group_mul (curve_pic0 (complex_ring,l) h)
                                   (psi u) (psi v)) /\
              (!u. (!i. i < n ==> norm(u i) < r0)
                   ==> ?y. (!j. j < n
                                ==> y j IN ball(cmap (P j) (P j),s)) /\
                           (!i. i < n
                                ==> vsum {j | j < n} (\j. Phi j i (y j)) =
                                    vsum {j | j < n}
                                         (\j. Phi j i (cmap (P j) (P j))) +
                                    u i) /\
                           psi u =
                           right_coset
                            (free_abelian_group
                              {w | curve_place (complex_ring,l) h w})
                            (curve_principal_divisors (complex_ring,l) h INTER
                             {d | curve_divisor_degree (complex_ring,l) h d =
                                  &0})
                            (frag_sub
                              (iterate frag_add {j | j < n}
                                 (\j. frag_of (cinv (P j) (y j))))
                              (iterate frag_add {j | j < n}
                                 (\j. frag_of (P j))))) /\
              (!u. (!i. i < n ==> norm(u i) < r0) /\
                   psi u = group_id (curve_pic0 (complex_ring,l) h)
                   ==> !i. i < n ==> u i = Cx(&0)) /\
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
                             ==> (!i. i < n
                                      ==> norm(Phi0 i q - Phi0 i q') < r0) /\
                                 psi (RESTRICTION {i | i < n}
                                       (\i. Phi0 i q - Phi0 i q')) =
                                 right_coset
                                  (free_abelian_group
                                    {w | curve_place (complex_ring,l) h w})
                                  (curve_principal_divisors
                                    (complex_ring,l) h INTER
                                   {d | curve_divisor_degree
                                         (complex_ring,l) h d = &0})
                                  (frag_sub (frag_of (cinv Q0 q))
                                            (frag_of (cinv Q0 q'))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas pd" THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  (ANTS_TAC THENL
    [USE_THEN "fl" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sg")]) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`]
    CURVE_ABEL_POLYDISC_ADDITIVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:real` (CONJUNCTS_THEN2 (LABEL_TAC "ra0")
   (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "add")))) THEN
  SUBGOAL_THEN
   `?yy. !u:num->complex.
           (!i. i < n ==> norm(u i) < ra)
           ==> (!j. j < n
                    ==> yy u j IN
                        ball((cmap:(B->bool)->(B->bool)->complex)
                               ((P:num->B->bool) j) (P j),s)) /\
               (!i. i < n
                    ==> vsum {j | j < n}
                          (\j. (Phi:num->num->complex->complex) j i
                                 (yy u j)) =
                        vsum {j | j < n} (\j. Phi j i (cmap (P j) (P j))) +
                        u i)`
  (X_CHOOSE_THEN `yy:(num->complex)->num->complex` (LABEL_TAC "ys")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `u:num->complex` THEN DISCH_TAC THEN
    USE_THEN "ex" MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ra0" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
              ((cmap:(B->bool)->(B->bool)->complex) (P j) (P j)) = P j`
  (LABEL_TAC "cen") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `(P:num->B->bool) j`]
      CURVE_COMPLEX_CHARTS_CENTRE) THEN
    USE_THEN "d2" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterate frag_add {j | j < n} (\j. frag_of ((P:num->B->bool) j)) IN
    group_carrier
     (free_abelian_group
       {w | curve_place (complex_ring,l) (h:complex->B) w}) /\
    curve_divisor_degree (complex_ring,l) h
     (iterate frag_add {j | j < n} (\j. frag_of (P j))) = &n`
  (CONJUNCTS_THEN2 (LABEL_TAC "bcc") (LABEL_TAC "bcd")) THENL
   [MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `P:num->B->bool`;
                   `{j:num | j < n}`] CURVE_DIVISOR_OF_PLACES_COMPLEX) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "d2" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:num->complex.
        (!j. j < n
             ==> y j IN ball((cmap:(B->bool)->(B->bool)->complex)
                               ((P:num->B->bool) j) (P j),s))
        ==> frag_sub
             (iterate frag_add {j | j < n}
               (\j. frag_of ((cinv:(B->bool)->complex->(B->bool)) (P j)
                               (y j))))
             (iterate frag_add {j | j < n} (\j. frag_of (P j))) IN
            group_carrier
             (free_abelian_group
               {w | curve_place (complex_ring,l) (h:complex->B) w}) /\
            curve_divisor_degree (complex_ring,l) h
             (frag_sub
               (iterate frag_add {j | j < n}
                 (\j. frag_of (cinv (P j) (y j))))
               (iterate frag_add {j | j < n} (\j. frag_of (P j)))) = &0`
  (LABEL_TAC "dz") THENL
   [X_GEN_TAC `y:num->complex` THEN DISCH_THEN(LABEL_TAC "yb") THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`;
      `\j:num. (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                 ((y:num->complex) j)`;
      `{j:num | j < n}`] CURVE_DIVISOR_OF_PLACES_COMPLEX) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "yb" (fun yb -> USE_THEN "d3" (fun d3 ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP d3 (CONJ (ASSUME `(j:num) < n`)
          (MATCH_MP yb (ASSUME `(j:num) < n`)))))));
      STRIP_TAC] THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_ADD_SUB; CURVE_DIVISOR_DEGREE_SUB;
                 INT_SUB_REFL];
    ALL_TAC] THEN
  EXISTS_TAC
   `\u:num->complex.
      right_coset
       (free_abelian_group
         {w | curve_place (complex_ring,l) (h:complex->B) w})
       (curve_principal_divisors (complex_ring,l) h INTER
        {d | curve_divisor_degree (complex_ring,l) h d = &0})
       (frag_sub
         (iterate frag_add {j | j < n}
           (\j. frag_of ((cinv:(B->bool)->complex->(B->bool))
                           ((P:num->B->bool) j)
                           ((yy:(num->complex)->num->complex) u j))))
         (iterate frag_add {j | j < n} (\j. frag_of (P j))))` THEN
  EXISTS_TAC `ra:real` THEN BETA_TAC THEN
  CONJ_TAC THENL [USE_THEN "ra0" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PIC0_CLASS_IN_CARRIER THEN
    CONJ_TAC THENL [USE_THEN "fl" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "dz" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(fun th -> USE_THEN "ys" (fun ys ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP ys th))));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:num->complex`; `v:num->complex`] THEN
    DISCH_THEN(LABEL_TAC "uv") THEN
    ABBREV_TAC
     `w = RESTRICTION {i | i < n} (\i. (u:num->complex) i + v i)` THEN
    SUBGOAL_THEN `!i. i < n ==> (w:num->complex) i = u i + v i`
    (LABEL_TAC "wi") THENL
     [EXPAND_TAC "w" THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
    MAP_EVERY (fun (t,la,lb) ->
      USE_THEN "ys" (MP_TAC o SPEC t) THEN
      (ANTS_TAC THENL
        [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         USE_THEN "wi" (fun th -> REWRITE_TAC[MATCH_MP th
           (ASSUME `(i:num) < n`)]) THEN
         USE_THEN "uv" (fun th -> REWRITE_TAC[MATCH_MP th
           (ASSUME `(i:num) < n`)]);
         DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC la) (LABEL_TAC lb))]))
     [`u:num->complex`,"uin","ug"; `v:num->complex`,"vin","vg";
      `w:num->complex`,"win","wg"] THEN
    MAP_EVERY (fun (la,lc,ld) ->
      USE_THEN la (fun th -> USE_THEN "dz" (fun dz ->
        let th' = MATCH_MP dz th in
        LABEL_TAC lc (CONJUNCT1 th') THEN LABEL_TAC ld (CONJUNCT2 th'))))
     ["uin","duc","dud"; "vin","dvc","dvd"; "win","dwc","dwd"] THEN
    USE_THEN "add" (MP_TAC o SPECL
     [`u:num->complex`; `v:num->complex`;
      `(yy:(num->complex)->num->complex) u`;
      `(yy:(num->complex)->num->complex) v`;
      `(yy:(num->complex)->num->complex) w`]) THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       MAP_EVERY (fun l -> USE_THEN l (fun th ->
         REWRITE_TAC[MATCH_MP th (ASSUME `(i:num) < n`)]))
        ["uv"; "uin"; "vin"; "win"; "ug"; "vg"; "wg"; "wi"];
       DISCH_THEN(LABEL_TAC "e")]) THEN
    USE_THEN "fl" (fun fl -> USE_THEN "duc" (fun duc ->
     USE_THEN "dvc" (fun dvc -> USE_THEN "dud" (fun dud ->
      USE_THEN "dvd" (fun dvd -> USE_THEN "dwc" (fun dwc ->
       USE_THEN "dwd" (fun dwd ->
        let ac = CONJUNCT1(MATCH_MP FREE_ABELIAN_GROUP_ADD_SUB
                   (CONJ duc dvc))
        and ad = REWRITE_RULE[dud; dvd; INT_ADD_LID]
                  (ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                           rand(rator(concl duc)); rand(rator(concl dvc))]
                     CURVE_DIVISOR_DEGREE_ADD) in
        REWRITE_TAC[MATCH_MP CURVE_PIC0_MUL
                     (CONJ fl (CONJ duc (CONJ dvc (CONJ dud dvd))))] THEN
        REWRITE_TAC[MATCH_MP CURVE_PIC0_CLASS_EQ
                     (CONJ fl (CONJ dwc (CONJ ac (CONJ dwd ad))))]))))))) THEN
    USE_THEN "e" MP_TAC THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `(yy:(num->complex)->num->complex) u` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> USE_THEN "ys" (fun ys ->
      ACCEPT_TAC(MATCH_MP ys th)));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "un") MP_TAC) THEN
    USE_THEN "un" (fun un -> USE_THEN "ys" (fun ys ->
      let th = MATCH_MP ys un in
      LABEL_TAC "yin" (CONJUNCT1 th) THEN LABEL_TAC "yg" (CONJUNCT2 th))) THEN
    ABBREV_TAC `y = (yy:(num->complex)->num->complex) u` THEN
    USE_THEN "yin" (fun th -> USE_THEN "dz" (fun dz ->
      let th' = MATCH_MP dz th in
      LABEL_TAC "dc" (CONJUNCT1 th') THEN LABEL_TAC "dd" (CONJUNCT2 th'))) THEN
    USE_THEN "fl" (fun fl -> USE_THEN "dc" (fun dc -> USE_THEN "dd" (fun dd ->
      REWRITE_TAC[MATCH_MP CURVE_PIC0_EQ_ID (CONJ fl (CONJ dc dd))]))) THEN
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 (LABEL_TAC "fc")
     (CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "ford"))) o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!w:B->bool.
        dest_frag
         (iterate frag_add {j | j < n}
           (\j. frag_of ((cinv:(B->bool)->complex->(B->bool))
                           ((P:num->B->bool) j) ((y:num->complex) j)))) w =
        (if ?j. j < n /\ w = cinv (P j) (y j) then &1 else &0) /\
        dest_frag (iterate frag_add {j | j < n} (\j. frag_of (P j))) w =
        (if ?j. j < n /\ w = P j then &1 else &0)`
    (LABEL_TAC "cf") THENL
     [X_GEN_TAC `w:B->bool` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\j:num. (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                     ((y:num->complex) j)`;
          `{j:num | j < n}`; `w:B->bool`] DEST_FRAG_ITERATE_OF_INJ) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
        USE_THEN "d4" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`(y:num->complex) j`; `(y:num->complex) k`] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [USE_THEN "yin" (fun th -> ACCEPT_TAC(MATCH_MP th
            (ASSUME `(j:num) < n`)));
          USE_THEN "yin" (fun th -> ACCEPT_TAC(MATCH_MP th
            (ASSUME `(k:num) < n`)))];
        MP_TAC(ISPECL
         [`P:num->B->bool`; `{j:num | j < n}`; `w:B->bool`]
         DEST_FRAG_ITERATE_OF_INJ) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
        USE_THEN "d4" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`(cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j) (P j)`;
          `(cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) k) (P k)`]
        THEN
        ASM_REWRITE_TAC[CENTRE_IN_BALL]];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
      `\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
                 (P j)`;
      `f:B`] CURVE_ABEL_POLYDISC_NO_PENCIL)) THEN
    ANTS_TAC THENL
     [REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
        ASM_REWRITE_TAC[CENTRE_IN_BALL];
        ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "fc" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      USE_THEN "ford" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `curve_place (complex_ring,l) (h:complex->B) w`))]) THEN
      REWRITE_TAC[DEST_FRAG_SUB] THEN
      USE_THEN "cf" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `(?j. j < n /\
             (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
               ((cmap:(B->bool)->(B->bool)->complex) (P j) (P j)) =
             (w:B->bool)) <=>
        (?j. j < n /\ w = P j)`
      (fun th -> REWRITE_TAC[th]) THENL
       [USE_THEN "cen" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
      ASM_CASES_TAC `?j. j < n /\ (w:B->bool) = (P:num->B->bool) j` THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:complex` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN
     `!j. j < n
          ==> (y:num->complex) j =
              (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j) (P j)`
    (LABEL_TAC "yc") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "d2" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(j:num) < n`))) THEN
      USE_THEN "ford" (MP_TAC o SPEC `(P:num->B->bool) j`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                     `(P:num->B->bool) j`; `c0:complex`] CURVE_ORD_CONST) THEN
      (ANTS_TAC THENL
        [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
         DISCH_THEN SUBST1_TAC]) THEN
      REWRITE_TAC[DEST_FRAG_SUB] THEN
      USE_THEN "cf" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `?k. k < n /\ (P:num->B->bool) j = P k`
      (fun th -> REWRITE_TAC[th]) THENL
       [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THENL
       [DISCH_THEN(K ALL_TAC);
        CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `k:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pk"))) THEN
      USE_THEN "d4" (MP_TAC o SPECL
       [`k:num`; `j:num`; `(y:num->complex) k`;
        `(cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j) (P j)`])
      THEN
      (ANTS_TAC THENL
        [REPEAT CONJ_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC;
           USE_THEN "yin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[CENTRE_IN_BALL] THEN USE_THEN "s0" ACCEPT_TAC;
           USE_THEN "cen" (fun th -> REWRITE_TAC[MATCH_MP th
             (ASSUME `(j:num) < n`)]) THEN
           USE_THEN "pk" (ACCEPT_TAC o SYM)];
         DISCH_THEN SUBST_ALL_TAC]) THEN
      USE_THEN "yin" (fun yin -> USE_THEN "d3" (fun d3 ->
        MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP d3
          (CONJ (ASSUME `(j:num) < n`)
                (MATCH_MP yin (ASSUME `(j:num) < n`))))))))) THEN
      USE_THEN "pk" (fun th -> REWRITE_TAC[SYM th]) THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "yg" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    SUBGOAL_THEN
     `vsum {j | j < n}
        (\j. (Phi:num->num->complex->complex) j i ((y:num->complex) j)) =
      vsum {j | j < n}
        (\j. Phi j i ((cmap:(B->bool)->(B->bool)->complex)
                        ((P:num->B->bool) j) (P j)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "yc" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:num) < n`)]);
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  X_GEN_TAC `Q0:B->bool` THEN DISCH_THEN(LABEL_TAC "pq") THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
    `Q0:B->bool`; `(ra:real) / &2`] CURVE_ABEL_POLYDISC_POINT_CLASS) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ASM_REWRITE_TAC[REAL_HALF]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho0:real`
   (X_CHOOSE_THEN `Phi1:num->complex->complex` (fun th ->
     MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
      (zip ["o1"; "o2"; "o3"; "o4"; "o5"; "o6"] (CONJUNCTS th))))) THEN
  EXISTS_TAC `rho0:real` THEN
  REPLICATE_TAC 3 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC
   [`rho:real`; `Phi0:num->complex->complex`; `q:complex`; `q':complex`] THEN
  INTRO_TAC "rh0 rhle pr0 qb qb'" THEN
  MP_TAC(ISPECL
   [`(cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0`; `rho:real`;
    `rho0:real`] SUBSET_BALL) THEN
  (ANTS_TAC THENL
    [USE_THEN "rhle" ACCEPT_TAC;
     REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "sub")]) THEN
  USE_THEN "sub" (fun sub -> USE_THEN "qb" (fun qb -> USE_THEN "qb'"
   (fun qb' -> LABEL_TAC "qc" (MATCH_MP sub qb) THEN
               LABEL_TAC "qc'" (MATCH_MP sub qb')))) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (Phi0:num->complex->complex) i q - Phi0 i q' =
            (Phi1:num->complex->complex) i q - Phi1 i q'`
  (LABEL_TAC "df") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_BALL_PRIMITIVE_DIFFERENCE THEN
    REWRITE_TAC[ETA_AX] THEN MAP_EVERY EXISTS_TAC
     [`curve_read_differential (l:B ring) (h:complex->B) (tp,src,cmap,cinv)
         (Q0:B->bool) ((b:num->(B->B)->bool) i)`;
      `(cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0`; `rho:real`] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "pr0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "o4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "qb" ACCEPT_TAC;
      USE_THEN "qb'" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> norm((Phi1:num->complex->complex) i q - Phi1 i q') < ra`
  (LABEL_TAC "In") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "qc" (fun qc -> USE_THEN "qc'" (fun qc' ->
     USE_THEN "o5" (fun th ->
      MP_TAC(MATCH_MP th (CONJ (ASSUME `(i:num) < n`) qc)) THEN
      MP_TAC(MATCH_MP th (CONJ (ASSUME `(i:num) < n`) qc'))))) THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "df" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(i:num) < n`)]) THEN
    USE_THEN "In" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `u = RESTRICTION {i | i < n}
          (\i. (Phi0:num->complex->complex) i q - Phi0 i q')` THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (u:num->complex) i =
            (Phi1:num->complex->complex) i q - Phi1 i q'`
  (LABEL_TAC "ui") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "df" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "ys" (MP_TAC o SPEC `u:num->complex`) THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     USE_THEN "ui" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(i:num) < n`)]) THEN
     USE_THEN "In" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "yg"))]) THEN
  USE_THEN "o6" (MP_TAC o SPECL
   [`q:complex`; `q':complex`; `(yy:(num->complex)->num->complex) u`]) THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [USE_THEN "qc" ACCEPT_TAC; USE_THEN "qc'" ACCEPT_TAC;
       USE_THEN "yin" ACCEPT_TAC;
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       USE_THEN "yg" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(i:num) < n`)]) THEN
       USE_THEN "ui" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(i:num) < n`)])];
     DISCH_THEN(LABEL_TAC "e")]) THEN
  USE_THEN "yin" (fun th -> USE_THEN "dz" (fun dz ->
    let th' = MATCH_MP dz th in
    LABEL_TAC "dc" (CONJUNCT1 th') THEN LABEL_TAC "dd" (CONJUNCT2 th'))) THEN
  USE_THEN "qc" (fun qc -> USE_THEN "qc'" (fun qc' -> USE_THEN "o3" (fun o3 ->
   USE_THEN "fe" (fun fe -> USE_THEN "co" (fun co ->
    let pa = CONJUNCT1(MATCH_MP o3 qc) and pb = CONJUNCT1(MATCH_MP o3 qc') in
    let th = MATCH_MP CURVE_DIVISOR_POINT_DIFFERENCE_COMPLEX
              (CONJ fe (CONJ co (CONJ pa pb))) in
    LABEL_TAC "tc" (CONJUNCT1 th) THEN LABEL_TAC "td" (CONJUNCT2 th)))))) THEN
  USE_THEN "fl" (fun fl -> USE_THEN "dc" (fun dc -> USE_THEN "dd" (fun dd ->
   USE_THEN "tc" (fun tc -> USE_THEN "td" (fun td ->
    REWRITE_TAC[MATCH_MP CURVE_PIC0_CLASS_EQ
                 (CONJ fl (CONJ dc (CONJ tc (CONJ dd td))))]))))) THEN
  USE_THEN "e" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The section property: for a homomorphism Psi from C^n to the divisor      *)
(* classes of degree 0 that sends the differences of primitives in small     *)
(* chart balls to the classes of the differences of the points, the          *)
(* Abel-Jacobi image of a divisor of the class Psi u is u modulo the period  *)
(* lattice. The u with this property are closed under addition (the          *)
(* Abel-Jacobi map is additive on divisors and Psi is a homomorphism); they  *)
(* hold the integrals from the centre c j to a point of a small ball of the  *)
(* j-th chart of a polydisc (the local form of the Abel-Jacobi map), hence   *)
(* the sums of n of them, which fill a neighbourhood of 0; and the           *)
(* Abel-Jacobi image of a principal divisor lies in the lattice.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE_SECTION = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi
    (Psi:(num->complex)->(B->bool)frag->bool).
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
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi) /\
        group_homomorphism
         (product_group {i | i < n} (\i. ring_additive_group complex_ring),
          curve_pic0 (complex_ring,l) h) Psi /\
        (!Q0. curve_place (complex_ring,l) h Q0
              ==> ?rho0.
                    &0 < rho0 /\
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
        ==> !p0 u d.
              curve_place (complex_ring,l) h p0 /\
              u IN group_carrier
                    (product_group {i | i < n}
                      (\i. ring_additive_group complex_ring)) /\
              d IN group_carrier
                    (free_abelian_group
                      {w | curve_place (complex_ring,l) h w}) /\
              curve_divisor_degree (complex_ring,l) h d = &0 /\
              Psi u =
              right_coset
               (free_abelian_group {w | curve_place (complex_ring,l) h w})
               (curve_principal_divisors (complex_ring,l) h INTER
                {d | curve_divisor_degree (complex_ring,l) h d = &0}) d
              ==> RESTRICTION {i | i < n}
                   (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b
                          p0 d i - u i) IN
                  curve_period_lattice l h (tp,src,cmap,cinv) n b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fe tr fin co can ch man cpt hau con mer inj bas pd " ^
             "hom loc") THEN
  X_GEN_TAC `p0:B->bool` THEN
  ASM_CASES_TAC `curve_place (complex_ring,l) (h:complex->B) p0` THENL
   [POP_ASSUM(LABEL_TAC "pp"); ASM_REWRITE_TAC[]] THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  (ANTS_TAC THENL
    [USE_THEN "fl" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sg")]) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `n:num`;
                 `b:num->(B->B)->bool`]
    CURVE_REGULAR_DIFFERENTIALS_BASIS_REGULAR) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "reg")]) THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
              ((cmap:(B->bool)->(B->bool)->complex) (P j) (P j)) = P j`
  (LABEL_TAC "cen") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `(P:num->B->bool) j`]
      CURVE_COMPLEX_CHARTS_CENTRE) THEN
    USE_THEN "d2" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_period_lattice (l:B ring) (h:complex->B) (tp,src,cmap,cinv) n b
    subgroup_of
    product_group {i | i < n} (\i. ring_additive_group complex_ring)`
  (LABEL_TAC "lat") THENL
   [REWRITE_TAC[curve_period_lattice; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> curve_abel_jacobi_div (l:B ring) (h:complex->B)
              (tp,src,cmap,cinv) n b (p0:B->bool) frag_0 i = Cx(&0) /\
            (!v. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                   (frag_of v) i =
                 curve_abel_jacobi_vec l h (tp,src,cmap,cinv) n b p0 v i) /\
            (!d1 d2. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                       (frag_add d1 d2) i =
                     curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                       d1 i +
                     curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                       d2 i) /\
            (!d1 d2. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                       (frag_sub d1 d2) i =
                     curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                       d1 i -
                     curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0
                       d2 i)`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\v:B->bool. curve_abel_jacobi_vec (l:B ring) (h:complex->B)
                     (tp,src,cmap,cinv) n b (p0:B->bool) v i`;
      `\d:(B->bool)frag. curve_abel_jacobi_div (l:B ring) (h:complex->B)
                           (tp,src,cmap,cinv) n b (p0:B->bool) d i`]
     CURVE_ABEL_JACOBI_DIV_LINEAR) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[curve_abel_jacobi_div; RESTRICTION; IN_ELIM_THM];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `H = {u:num->complex |
         u IN group_carrier
               (product_group {i | i < n}
                 (\i. ring_additive_group complex_ring)) /\
         ?d. d IN group_carrier
                   (free_abelian_group
                     {w | curve_place (complex_ring,l) (h:complex->B) w}) /\
             curve_divisor_degree (complex_ring,l) h d = &0 /\
             (Psi:(num->complex)->(B->bool)frag->bool) u =
             right_coset
              (free_abelian_group {w | curve_place (complex_ring,l) h w})
              (curve_principal_divisors (complex_ring,l) h INTER
               {d | curve_divisor_degree (complex_ring,l) h d = &0}) d /\
             RESTRICTION {i | i < n}
              (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b
                     (p0:B->bool) d i - u i) IN
             curve_period_lattice l h (tp,src,cmap,cinv) n b}` THEN
  SUBGOAL_THEN
   `!u:num->complex.
        u IN H <=>
        u IN group_carrier
              (product_group {i | i < n}
                (\i. ring_additive_group complex_ring)) /\
        ?d. d IN group_carrier
                  (free_abelian_group
                    {w | curve_place (complex_ring,l) (h:complex->B) w}) /\
            curve_divisor_degree (complex_ring,l) h d = &0 /\
            (Psi:(num->complex)->(B->bool)frag->bool) u =
            right_coset
             (free_abelian_group {w | curve_place (complex_ring,l) h w})
             (curve_principal_divisors (complex_ring,l) h INTER
              {d | curve_divisor_degree (complex_ring,l) h d = &0}) d /\
            RESTRICTION {i | i < n}
             (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b
                    (p0:B->bool) d i - u i) IN
            curve_period_lattice l h (tp,src,cmap,cinv) n b`
  (LABEL_TAC "hm") THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(frag_0:(B->bool)frag) IN
    group_carrier
     (free_abelian_group {w | curve_place (complex_ring,l) (h:complex->B) w})`
  (LABEL_TAC "f0c") THENL
   [MP_TAC(ISPEC
     `free_abelian_group {w | curve_place (complex_ring,l) (h:complex->B) w}`
     GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 FREE_ABELIAN_GROUP)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN (H:(num->complex)->bool) /\ v IN H
          ==> RESTRICTION {i | i < n} (\i. u i + v i) IN H`
  (LABEL_TAC "hadd") THENL
   [MAP_EVERY X_GEN_TAC [`u:num->complex`; `v:num->complex`] THEN
    USE_THEN "hm" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "uc") (X_CHOOSE_THEN `d:(B->bool)frag`
       (CONJUNCTS_THEN2 (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "dd")
         (CONJUNCTS_THEN2 (LABEL_TAC "du") (LABEL_TAC "dl"))))))
     (CONJUNCTS_THEN2 (LABEL_TAC "vc") (X_CHOOSE_THEN `e:(B->bool)frag`
       (CONJUNCTS_THEN2 (LABEL_TAC "ec") (CONJUNCTS_THEN2 (LABEL_TAC "ed")
         (CONJUNCTS_THEN2 (LABEL_TAC "ev") (LABEL_TAC "el"))))))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    EXISTS_TAC `frag_add (d:(B->bool)frag) e` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "dc" (fun dc -> USE_THEN "ec" (fun ec ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP FREE_ABELIAN_GROUP_ADD_SUB
          (CONJ dc ec)))));
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN
      USE_THEN "dd" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ed" (fun th -> REWRITE_TAC[th; INT_ADD_LID]);
      USE_THEN "hom" (MP_TAC o SPECL [`u:num->complex`; `v:num->complex`] o
        CONJUNCT2 o REWRITE_RULE[GROUP_HOMOMORPHISM; COMPLEX_PRODUCT_GROUP])
      THEN
      (ANTS_TAC THENL
        [CONJ_TAC THENL
          [USE_THEN "uc" (ACCEPT_TAC o REWRITE_RULE[COMPLEX_PRODUCT_GROUP]);
           USE_THEN "vc" (ACCEPT_TAC o REWRITE_RULE[COMPLEX_PRODUCT_GROUP])];
         DISCH_THEN SUBST1_TAC]) THEN
      USE_THEN "du" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC CURVE_PIC0_MUL THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "lat" (fun lat -> USE_THEN "dl" (fun dl -> USE_THEN "el"
       (fun el -> MP_TAC(MATCH_MP IN_SUBGROUP_MUL
                    (CONJ lat (CONJ dl el)))))) THEN
      REWRITE_TAC[COMPLEX_PRODUCT_GROUP] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      USE_THEN "lin" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION {i | i < n} (\i. Cx(&0)) IN (H:(num->complex)->bool)`
  (LABEL_TAC "hz") THENL
   [USE_THEN "hm" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    EXISTS_TAC `frag_0:(B->bool)frag` THEN
    CONJ_TAC THENL [USE_THEN "f0c" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[CURVE_DIVISOR_DEGREE_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[group_homomorphism; COMPLEX_PRODUCT_GROUP]) THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "fl" (fun fl -> USE_THEN "f0c" (fun f0c ->
        REWRITE_TAC[MATCH_MP CURVE_PIC0_EQ_ID (CONJ fl (CONJ f0c
          (ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
             CURVE_DIVISOR_DEGREE_0)))])) THEN
      USE_THEN "sg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP];
      USE_THEN "lat" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[COMPLEX_PRODUCT_GROUP] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      USE_THEN "lin" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ?r. &0 < r /\
                !y. y IN ball((cmap:(B->bool)->(B->bool)->complex)
                                ((P:num->B->bool) j) (P j),r)
                    ==> RESTRICTION {i | i < n}
                         (\i. (Phi:num->num->complex->complex) j i y -
                              Phi j i (cmap (P j) (P j))) IN
                        (H:(num->complex)->bool)`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "d2" (fun th ->
      LABEL_TAC "pj" (CONJUNCT1(MATCH_MP th (ASSUME `(j:num) < n`)))) THEN
    USE_THEN "pj" (fun pj -> USE_THEN "loc" (fun th ->
      MP_TAC(MATCH_MP th pj))) THEN
    DISCH_THEN(X_CHOOSE_THEN `rl:real`
     (CONJUNCTS_THEN2 (LABEL_TAC "rl0") (LABEL_TAC "lj"))) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `p0:B->bool`; `(P:num->B->bool) j`] CURVE_ABEL_JACOBI_VEC_LOCAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rv:real` (CONJUNCTS_THEN2 (LABEL_TAC "rv0")
     (CONJUNCTS_THEN2 (LABEL_TAC "rvs")
       (X_CHOOSE_THEN `PhiL:num->complex->complex`
         (CONJUNCTS_THEN2 (LABEL_TAC "prL") (LABEL_TAC "ajl")))))) THEN
    EXISTS_TAC `min (rl:real) (min rv s)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN
    X_GEN_TAC `y:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
    REWRITE_TAC[GSYM IN_BALL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yl")
     (CONJUNCTS_THEN2 (LABEL_TAC "yv") (LABEL_TAC "ys"))) THEN
    USE_THEN "ys" (fun ys -> USE_THEN "d3" (fun d3 ->
      LABEL_TAC "py"
       (CONJUNCT1(MATCH_MP d3 (CONJ (ASSUME `(j:num) < n`) ys))))) THEN
    USE_THEN "py" (fun py -> USE_THEN "pj" (fun pj -> USE_THEN "fe" (fun fe ->
     USE_THEN "co" (fun co ->
      let th = MATCH_MP CURVE_DIVISOR_POINT_DIFFERENCE_COMPLEX
                (CONJ fe (CONJ co (CONJ py pj))) in
      LABEL_TAC "tc" (CONJUNCT1 th) THEN LABEL_TAC "td" (CONJUNCT2 th))))) THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> (Phi:num->num->complex->complex) j i y -
              Phi j i ((cmap:(B->bool)->(B->bool)->complex)
                         ((P:num->B->bool) j) (P j)) =
              (PhiL:num->complex->complex) i y - PhiL i (cmap (P j) (P j))`
    (LABEL_TAC "pd") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_BALL_PRIMITIVE_DIFFERENCE THEN
      REWRITE_TAC[ETA_AX] THEN
      MAP_EVERY EXISTS_TAC
       [`curve_read_differential (l:B ring) (h:complex->B)
           (tp,src,cmap,cinv) ((P:num->B->bool) j)
           ((b:num->(B->B)->bool) i)`;
        `(cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j) (P j)`;
        `min (rv:real) s`] THEN
      REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN REWRITE_TAC[GSYM IN_BALL] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
        USE_THEN "d5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
        USE_THEN "prL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "yv" ACCEPT_TAC;
        USE_THEN "ys" ACCEPT_TAC;
        REWRITE_TAC[CENTRE_IN_BALL] THEN USE_THEN "rv0" ACCEPT_TAC;
        REWRITE_TAC[CENTRE_IN_BALL] THEN USE_THEN "s0" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "hm" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    EXISTS_TAC
     `frag_sub (frag_of ((cinv:(B->bool)->complex->(B->bool))
                           ((P:num->B->bool) j) (y:complex)))
               (frag_of (P j))` THEN
    CONJ_TAC THENL [USE_THEN "tc" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "td" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "lj" (MP_TAC o SPECL
       [`min (rl:real) (min rv s)`; `(Phi:num->num->complex->complex) j`;
        `y:complex`;
        `(cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j) (P j)`])
      THEN
      USE_THEN "cen" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:num) < n`)]) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`i:num`; `z:complex`] THEN
        REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
        REWRITE_TAC[GSYM IN_BALL] THEN STRIP_TAC THEN
        USE_THEN "d5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN REWRITE_TAC[GSYM IN_BALL] THEN
      ASM_REWRITE_TAC[CENTRE_IN_BALL];
      USE_THEN "yv" (fun yv -> USE_THEN "ajl" (fun ajl ->
        MP_TAC(MATCH_MP ajl yv))) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      USE_THEN "lin" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]) THEN
      USE_THEN "pd" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)])];
    ALL_TAC] THEN
  USE_THEN "gen" (MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:num->real` (LABEL_TAC "rr")) THEN
  MP_TAC(ISPECL [`rr:num->real`; `{j:num | j < n}`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "rr" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ro:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "ro0") (LABEL_TAC "rob"))) THEN
  USE_THEN "d7" (MP_TAC o BETA_RULE o SPECL
   [`\j:num. (cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) j)
               (P j)`;
    `ro:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "dl0") (LABEL_TAC "sc"))) THEN
  SUBGOAL_THEN
   `!u. u IN group_carrier
              (product_group {i | i < n}
                (\i. ring_additive_group complex_ring)) /\
        (!i. i IN {i | i < n} ==> norm(u i) < dl)
        ==> u IN (H:(num->complex)->bool)`
  (LABEL_TAC "small") THENL
   [X_GEN_TAC `u:num->complex` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uc") (LABEL_TAC "un")) THEN
    USE_THEN "sc" (MP_TAC o SPEC
     `\i:num. vsum {j | j < n}
               (\j. (Phi:num->num->complex->complex) j i
                      ((cmap:(B->bool)->(B->bool)->complex)
                         ((P:num->B->bool) j) (P j))) +
              (u:num->complex) i`) THEN
    REWRITE_TAC[] THEN
    (ANTS_TAC THENL
      [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       USE_THEN "un" (fun th ->
         MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
       CONV_TAC NORM_ARITH;
       ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "zj") (LABEL_TAC "zg"))) THEN
    SUBGOAL_THEN
     `!m. m <= n
          ==> RESTRICTION {i | i < n}
               (\i. vsum {j | j < m}
                     (\j. (Phi:num->num->complex->complex) j i
                            ((z:num->complex) j) -
                          Phi j i ((cmap:(B->bool)->(B->bool)->complex)
                                     ((P:num->B->bool) j) (P j)))) IN
              (H:(num->complex)->bool)`
    (LABEL_TAC "ps") THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[CONJUNCT1 NUMSEG_CLAUSES_LT; VSUM_CLAUSES;
                    COMPLEX_VEC_0; LE_0] THEN
        USE_THEN "hz" ACCEPT_TAC;
        POP_ASSUM(LABEL_TAC "ih")] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `m < n /\ m <= n` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `SUC m <= n` THEN ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[NUMSEG_CLAUSES_LT; VSUM_CLAUSES; FINITE_NUMSEG_LT;
               IN_ELIM_THM; LT_REFL] THEN
      USE_THEN "hadd" (MP_TAC o SPECL
       [`RESTRICTION {i | i < n}
          (\i. (Phi:num->num->complex->complex) m i ((z:num->complex) m) -
               Phi m i ((cmap:(B->bool)->(B->bool)->complex)
                          ((P:num->B->bool) m) (P m)))`;
        `RESTRICTION {i | i < n}
          (\i. vsum {j | j < m}
                (\j. (Phi:num->num->complex->complex) j i
                       ((z:num->complex) j) -
                     Phi j i ((cmap:(B->bool)->(B->bool)->complex)
                                ((P:num->B->bool) j) (P j))))`]) THEN
      (ANTS_TAC THENL
        [CONJ_TAC THENL
          [USE_THEN "rr" (fun th -> MATCH_MP_TAC(CONJUNCT2(MATCH_MP th
             (ASSUME `(m:num) < n`)))) THEN
           REWRITE_TAC[IN_BALL] THEN
           USE_THEN "zj" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
             (ASSUME `(m:num) < n`)))) THEN
           USE_THEN "rob" (fun th -> MP_TAC(MATCH_MP th
             (ASSUME `(m:num) < n`))) THEN
           CONV_TAC NORM_ARITH;
           USE_THEN "ih" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
         ALL_TAC]) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "ps" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "uc" MP_TAC THEN REWRITE_TAC[COMPLEX_PRODUCT_GROUP; IN];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN
      USE_THEN "zg" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(i:num) < n`)]) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`; `H:(num->complex)->bool`; `dl:real`]
   COMPLEX_PRODUCT_ADDITIVE_SET_CONTAINS_BALL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  (ANTS_TAC THENL
    [CONJ_TAC THENL [USE_THEN "dl0" ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL [USE_THEN "small" ACCEPT_TAC; USE_THEN "hadd" ACCEPT_TAC];
     REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "all")]) THEN
  MAP_EVERY X_GEN_TAC [`u:num->complex`; `d:(B->bool)frag`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "uc")
   (CONJUNCTS_THEN2 (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "dd")
     (LABEL_TAC "du"))))) THEN
  USE_THEN "uc" (fun uc -> USE_THEN "all" (fun all -> USE_THEN "hm" (fun hm ->
    MP_TAC(CONJUNCT2(REWRITE_RULE[hm] (MATCH_MP all uc)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "ec") (CONJUNCTS_THEN2 (LABEL_TAC "ed")
     (CONJUNCTS_THEN2 (LABEL_TAC "eu") (LABEL_TAC "el"))))) THEN
  SUBGOAL_THEN
   `frag_sub (d:(B->bool)frag) e IN
    curve_principal_divisors (complex_ring,l) (h:complex->B)`
  (LABEL_TAC "pr") THENL
   [USE_THEN "fl" (fun fl -> USE_THEN "dc" (fun dc -> USE_THEN "ec" (fun ec ->
     USE_THEN "dd" (fun dd -> USE_THEN "ed" (fun ed ->
      REWRITE_TAC[GSYM(MATCH_MP CURVE_PIC0_CLASS_EQ
        (CONJ fl (CONJ dc (CONJ ec (CONJ dd ed)))))]))))) THEN
    USE_THEN "du" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "eu" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `p0:B->bool`; `frag_sub (d:(B->bool)frag) e`]
    CURVE_ABEL_JACOBI_DIV_PRINCIPAL) THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(LABEL_TAC "ap")]) THEN
  USE_THEN "lat" (fun lat -> USE_THEN "el" (fun el -> USE_THEN "ap" (fun ap ->
    MP_TAC(MATCH_MP IN_SUBGROUP_MUL (CONJ lat (CONJ el ap)))))) THEN
  REWRITE_TAC[COMPLEX_PRODUCT_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  USE_THEN "lin" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(i:num) < n`)]) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the Abel-Jacobi map: a homomorphism Psi from C^n to the    *)
(* group of divisor classes of degree 0 such that Psi of a difference of     *)
(* primitives in a small chart ball at any place is the class of the         *)
(* difference of the two points; Psi is one to one near 0; and the           *)
(* Abel-Jacobi image of a divisor of the class Psi u is u modulo the period  *)
(* lattice. Psi extends the local inverse of a polydisc.                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_INVERSE = prove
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
              group_homomorphism
               (product_group {i | i < n}
                 (\i. ring_additive_group complex_ring),
                curve_pic0 (complex_ring,l) h) Psi /\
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
              (!p0 u d.
                   curve_place (complex_ring,l) h p0 /\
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
                     {d | curve_divisor_degree (complex_ring,l) h d = &0}) d
                   ==> RESTRICTION {i | i < n}
                        (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                               n b p0 d i - u i) IN
                       curve_period_lattice l h (tp,src,cmap,cinv) n b)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas n0" THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`]
    CURVE_ABEL_POLYDISC) THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->B->bool` (X_CHOOSE_THEN `s:real`
   (X_CHOOSE_THEN `Phi:num->num->complex->complex` (LABEL_TAC "pd")))) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`]
    CURVE_ABEL_INVERSE_LOCAL) THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(num->complex)->(B->bool)frag->bool`
   (X_CHOOSE_THEN `r0:real` (fun th ->
     MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
      (zip ["r00"; "pcar"; "padd"; "ppt"; "pinj"; "ploc"]
           (CONJUNCTS th))))) THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{i:num | i < n}`; `curve_pic0 (complex_ring,l) (h:complex->B)`;
    `psi:(num->complex)->(B->bool)frag->bool`; `r0:real`]
   COMPLEX_PRODUCT_LOCAL_HOMOMORPHISM_EXTENSION) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  (ANTS_TAC THENL
    [CONJ_TAC THENL
      [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN USE_THEN "fl" ACCEPT_TAC;
       ALL_TAC] THEN
     CONJ_TAC THENL [USE_THEN "r00" ACCEPT_TAC; ALL_TAC] THEN
     CONJ_TAC THENL
      [X_GEN_TAC `u:num->complex` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
       USE_THEN "pcar" MATCH_ACCEPT_TAC;
       MAP_EVERY X_GEN_TAC [`u:num->complex`; `v:num->complex`] THEN
       DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
       USE_THEN "padd" MATCH_ACCEPT_TAC];
     ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `Psi:(num->complex)->(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "ext"))) THEN
  MAP_EVERY EXISTS_TAC
   [`Psi:(num->complex)->(B->bool)frag->bool`; `r0:real`] THEN
  CONJ_TAC THENL [USE_THEN "r00" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "hom" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q0. curve_place (complex_ring,l) (h:complex->B) Q0
         ==> ?rho0.
               &0 < rho0 /\
               ball((cmap:(B->bool)->(B->bool)->complex) Q0 Q0,rho0) SUBSET
               IMAGE (cmap Q0) ((src:(B->bool)->(B->bool)->bool) Q0) /\
               (!y. y IN ball(cmap Q0 Q0,rho0)
                    ==> curve_place (complex_ring,l) h
                          ((cinv:(B->bool)->complex->(B->bool)) Q0 y) /\
                        cinv Q0 y IN src Q0 /\
                        cmap Q0 (cinv Q0 y) = y) /\
               !rho (Phi0:num->complex->complex) q q'.
                  &0 < rho /\ rho <= rho0 /\
                  (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho)
                         ==> (Phi0 i has_complex_derivative
                              curve_read_differential l h
                                ((tp:(B->bool)topology),src,cmap,cinv) Q0
                                ((b:num->(B->B)->bool) i) y)
                             (at y)) /\
                  q IN ball(cmap Q0 Q0,rho) /\
                  q' IN ball(cmap Q0 Q0,rho)
                  ==> (Psi:(num->complex)->(B->bool)frag->bool)
                       (RESTRICTION {i | i < n}
                         (\i. Phi0 i q - Phi0 i q')) =
                      right_coset
                       (free_abelian_group
                         {w | curve_place (complex_ring,l) h w})
                       (curve_principal_divisors (complex_ring,l) h INTER
                        {d | curve_divisor_degree (complex_ring,l) h d = &0})
                       (frag_sub (frag_of (cinv Q0 q))
                                 (frag_of (cinv Q0 q')))`
  (LABEL_TAC "bb") THENL
   [X_GEN_TAC `Q0:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ploc" (fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rho0:real` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pl")))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC
     [`rho:real`; `Phi0:num->complex->complex`; `q:complex`; `q':complex`]
    THEN
    DISCH_THEN(fun th -> USE_THEN "pl" (fun pl -> MP_TAC(MATCH_MP pl th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm")
     (fun th -> REWRITE_TAC[SYM th])) THEN
    USE_THEN "ext" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_PRODUCT_GROUP; RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    USE_THEN "sm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "bb" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:num->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uc")
     (CONJUNCTS_THEN2 (LABEL_TAC "un") (LABEL_TAC "uid"))) THEN
    REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN CONJ_TAC THENL
     [USE_THEN "uc" MP_TAC THEN REWRITE_TAC[COMPLEX_PRODUCT_GROUP; IN];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "pinj" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "un" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "uc" (fun uc -> USE_THEN "un" (fun un -> USE_THEN "ext"
     (fun ext -> REWRITE_TAC[GSYM(MATCH_MP ext (CONJ uc un))]))) THEN
    USE_THEN "uid" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_ABEL_INVERSE_SECTION THEN
  MAP_EVERY EXISTS_TAC
   [`x:B`; `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`] THEN
  REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL [USE_THEN "hom" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `Q0:B->bool` THEN DISCH_TAC THEN
  USE_THEN "bb" (fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rho0:real` THEN
  DISCH_THEN(fun th -> CONJ_TAC THENL
   [ACCEPT_TAC(CONJUNCT1 th);
    ACCEPT_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]));;

the_interface := curveabeladditive_saved_interface;;
type_invention_error := curveabeladditive_saved_tie;;
