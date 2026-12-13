(* ========================================================================= *)
(* Places of the residue curve against the charts of a two-chart model.      *)
(*                                                                           *)
(* The setting (g6_point_setting) is a lift datum (r,f,h,pu,j,wj,a1,a2,a12)  *)
(* of FLT/mg_lift_bundle1.ml with r local with maximal ideal (pu), a         *)
(* subring w0 of f that contains the charts, a ring homomorphism rs of w0    *)
(* into a function field kb over k0 (the residue map: its kernel is the set  *)
(* of nonunits of w0), a family vert of valuation rings of f over the        *)
(* charts with w0 among them, and elements ea of a1 and eb = ea wj^m of a2   *)
(* with the properties of the model elements of FLT/mg_g6_s3_defs.ml.        *)
(* For the two-chart model of X_1(M) over a base at q these are the chart    *)
(* algebras, the Gauss ring with its residue map, the vertical valuations    *)
(* and the model elements; nothing of that instance is used here.            *)
(*                                                                           *)
(* Main theorems. G6S_CHART_RESIDUE_PLACE: the residues of a chart lie in    *)
(* every place that holds the residue of its coordinate.                     *)
(* G6S_CHART_CENTRE_MAXIMAL: the elements of a chart whose residue is a      *)
(* nonunit of such a place form a maximal ideal of the chart.                *)
(* G6S_GOOD_PLACE_LOCAL: at a place that holds jb and where the residue of   *)
(* ea is a unit, every element of the place is a quotient of residues of     *)
(* elements of a1 with a unit denominator. G6S_GOOD_POINT: such a place is   *)
(* a good point of the first chart in the sense of lift_good_point of        *)
(* FLT/mg_lift_bundle5.ml, with an element whose residue has order 1.        *)
(*                                                                           *)
(* Section 1 holds general lemmas.                                           *)
(* ========================================================================= *)

let mg_g6_s3_place_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_alg.ml";;
type_invention_error := false;;
needs "FLT/mg_lift_bundle5.ml";;
type_invention_error := false;;
needs "ANT/integral_primes.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;

let mg_g6_s3_place_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subring of an algebraic field extension of k that contains the image    *)
(* of k is a field.                                                          *)
(* ------------------------------------------------------------------------- *)

let FIELD_SUBRING_ALGEBRAIC_EXTENSION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) t.
        algebraic_extension (k,l) h /\ t subring_of l /\
        IMAGE h (ring_carrier k) SUBSET t
        ==> field (subring_generated l t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[algebraic_extension] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_carrier (subring_generated l t) = (t:B->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,subring_generated l t) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subring_generated l (t:B->bool)`; `h:A->B`;
    `{ring_0 l:B}`] INTEGRAL_EXTENSION_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `t:B->bool`; `y:B`]
       INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      MP_TAC(ISPEC `subring_generated l (t:B->bool)` PRIME_IDEAL_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier k /\ (h:A->B) x IN {ring_0 l}} = {ring_0 k}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `x:A` THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[MAXIMAL_IDEAL_0] THEN
  MP_TAC(ISPEC `subring_generated l (t:B->bool)` MAXIMAL_IDEAL_0) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a ring homomorphism u into an algebraic field extension of  *)
(* k whose image contains the image of k is a maximal ideal.                 *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_IDEAL_ALGEBRAIC_KERNEL = prove
 (`!(r:C ring) (k:A ring) (l:B ring) (h:A->B) (u:C->B).
        algebraic_extension (k,l) h /\ ring_homomorphism (r,l) u /\
        IMAGE h (ring_carrier k) SUBSET IMAGE u (ring_carrier r)
        ==> maximal_ideal r {x | x IN ring_carrier r /\ u x = ring_0 l}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t = IMAGE (u:C->B) (ring_carrier r)` THEN
  SUBGOAL_THEN `(t:B->bool) subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:C ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B->bool`]
    FIELD_SUBRING_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:C ring`; `subring_generated l (t:B->bool)`; `u:C->B`]
   MAXIMAL_IDEAL_EPIMORPHISM_KERNEL) THEN
  ASM_REWRITE_TAC[ring_epimorphism; ring_kernel;
                  CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism rs of a subring w0 of f, elementwise, and its         *)
(* restriction to a subring a of w0 with values in a subring y.              *)
(* ------------------------------------------------------------------------- *)

let G6S_RESIDUE_MAP_RULES = prove
 (`!(f:B ring) (kb:D ring) w0 (rs:B->D).
        w0 subring_of f /\ ring_homomorphism (subring_generated f w0,kb) rs
        ==> (!x. x IN w0 ==> rs x IN ring_carrier kb) /\
            rs (ring_0 f) = ring_0 kb /\ rs (ring_1 f) = ring_1 kb /\
            (!x. x IN w0 ==> rs (ring_neg f x) = ring_neg kb (rs x)) /\
            (!x y. x IN w0 /\ y IN w0
                   ==> rs (ring_add f x y) = ring_add kb (rs x) (rs y)) /\
            (!x y. x IN w0 /\ y IN w0
                   ==> rs (ring_mul f x y) = ring_mul kb (rs x) (rs y)) /\
            (!x y. x IN w0 /\ y IN w0
                   ==> rs (ring_sub f x y) = ring_sub kb (rs x) (rs y)) /\
            (!x n. x IN w0 ==> rs (ring_pow f x n) = ring_pow kb (rs x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
               FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_sub]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow]);;

let RING_HOMOMORPHISM_SUBRINGS_GENERATED = prove
 (`!(f:B ring) (kb:D ring) w0 a y (rs:B->D).
        w0 subring_of f /\ a subring_of f /\ a SUBSET w0 /\
        y subring_of kb /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        (!x. x IN a ==> rs x IN y)
        ==> ring_homomorphism
             (subring_generated f a,subring_generated kb y) rs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_homomorphism (subring_generated f w0,kb) (rs:B->D)` THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
               FORALL_IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image under rs of an element of w0 that is integral over the subring  *)
(* generated by a set gs lies in every valuation ring that holds the images  *)
(* of gs.                                                                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_INTEGRAL_RESIDUE = prove
 (`!(f:B ring) (kb:D ring) w0 (rs:B->D) gs yp x.
        w0 subring_of f /\ ring_homomorphism (subring_generated f w0,kb) rs /\
        valuation_subring kb yp /\
        (!c. c IN gs ==> c IN w0 /\ rs c IN yp) /\
        x IN w0 /\ integral_element (subring_generated f gs,f) I x
        ==> rs x IN yp`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  SUBGOAL_THEN `{c:B | c IN w0 /\ (rs:B->D) c IN yp} subring_of f`
  ASSUME_TAC THENL
   [REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B. c IN ring_carrier (subring_generated f gs)
          ==> c IN w0 /\ (rs:B->D) c IN yp`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:B ring`; `{c:B | c IN w0 /\ (rs:B->D) c IN yp}`; `gs:B->bool`]
     SUBRING_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (subring_generated f gs,f) (I:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated f gs,subring_generated f w0) (I:B->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; I_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element (subring_generated f gs,subring_generated f w0)
                     I (x:B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated f (gs:B->bool)`; `f:B ring`; `I:B->B`;
      `w0:B->bool`; `x:B`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; I_THM] THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated f (gs:B->bool)`; `subring_generated f (w0:B->bool)`;
    `kb:D ring`; `I:B->B`; `rs:B->D`; `x:B`]
   INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated f (gs:B->bool)`; `kb:D ring`;
    `(rs:B->D) o (I:B->B)`; `yp:D->bool`; `(rs:B->D) x`]
   INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `subring_generated f (w0:B->bool)` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                   FORALL_IN_IMAGE; o_THM; I_THM]];
    DISCH_TAC] THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN
  EXISTS_TAC `kb:D ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The nonunits m of a valuation subring v of a field: the clauses of        *)
(* VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES for valuation_nonunits, with      *)
(* "m is prime" and "1 + m consists of units".                               *)
(* ------------------------------------------------------------------------- *)

let VALUATION_NONUNITS_RULES = prove
 (`!(k:B ring) v m.
        valuation_subring k v /\ m = valuation_nonunits k v
        ==> v subring_of k /\ (!y. y IN m ==> y IN v) /\
            ring_0 k IN m /\ ~(ring_1 k IN m) /\
            (!y z. y IN m /\ z IN m ==> ring_add k y z IN m) /\
            (!y z. y IN m /\ z IN m ==> ring_sub k y z IN m) /\
            (!y z. y IN v /\ z IN m ==> ring_mul k y z IN m) /\
            (!y z. y IN m /\ z IN v ==> ring_mul k y z IN m) /\
            (!y. y IN v /\ ~(y IN m)
                 ==> ~(y = ring_0 k) /\ ring_inv k y IN v /\
                     ~(ring_inv k y IN m)) /\
            (!y. y IN ring_carrier k /\ ~(y IN v)
                 ==> ~(y = ring_0 k) /\ ring_inv k y IN m) /\
            (!y z. y IN v /\ z IN v /\ ring_mul k y z IN m
                   ==> y IN m \/ z IN m) /\
            (!y. y IN v /\ ring_sub k y (ring_1 k) IN m ==> ~(y IN m))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `valuation_nonunits (k:B ring) v`]
   VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    REWRITE_TAC[valuation_nonunits; EXTENSION; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(y:B) IN valuation_nonunits k v` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(y:B = ring_0 k) /\ ring_inv k y IN v`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `z:B = ring_mul k (ring_inv k y) (ring_mul k y z)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `y:B`] FIELD_MUL_LINV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      FIRST_ASSUM(fun th -> LFT_RING_WITH [th]);
      ASM_SIMP_TAC[]];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 k:B IN valuation_nonunits k v)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k:B = ring_sub k y (ring_sub k y (ring_1 k))`
    SUBST1_TAC THENL [LFT_RING_WITH []; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A place of a function field: its nonunits and its order function.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_NONUNITS = prove
 (`!k l (h:A->B) w.
        curve_place (k,l) h w
        ==> field l /\ valuation_subring l w /\
            (!c. c IN ring_carrier k ==> h c IN w) /\
            (!x. x IN w ==> &0 <= curve_ord l w x) /\
            (!x. x IN ring_carrier l /\ &0 <= curve_ord l w x ==> x IN w) /\
            (!x. x IN valuation_nonunits l w
                 ==> x = ring_0 l \/ &0 < curve_ord l w x) /\
            (!x. x IN w /\ &0 < curve_ord l w x
                 ==> x IN valuation_nonunits l w) /\
            (!x. x IN w /\ ~(x IN valuation_nonunits l w)
                 ==> curve_ord l w x = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:B. x IN w
          ==> (x IN valuation_nonunits l w <=>
               x = ring_0 l \/ &0 < curve_ord l w x)`
  (LABEL_TAC "iff") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_IDEAL_ORD THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    REWRITE_TAC[valuation_nonunits; EXTENSION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN valuation_nonunits l w ==> x IN w`
  ASSUME_TAC THENL
   [SIMP_TAC[valuation_nonunits; IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "iff" (MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[];
    REMOVE_THEN "iff" (MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "iff" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lower bounds for the order at a place, with 0 allowed: sums and products. *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_GE_ADD = prove
 (`!k l (h:A->B) w x y (n:int).
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ n <= curve_ord l w x) /\
        (y = ring_0 l \/ n <= curve_ord l w y)
        ==> ring_add l x y = ring_0 l \/
            n <= curve_ord l w (ring_add l x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_add l x y:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
   CURVE_ORD_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(n:int) <= curve_ord l w (x:B)` THEN
  UNDISCH_TAC `(n:int) <= curve_ord l w (y:B)` THEN INT_ARITH_TAC);;

let CURVE_ORD_GE_MUL = prove
 (`!k l (h:A->B) w x y (n1:int) (n2:int).
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        (x = ring_0 l \/ n1 <= curve_ord l w x) /\
        (y = ring_0 l \/ n2 <= curve_ord l w y)
        ==> ring_mul l x y = ring_0 l \/
            n1 + n2 <= curve_ord l w (ring_mul l x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISJ2_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`; `y:B`]
   CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(n1:int) <= curve_ord l w (x:B)` THEN
  UNDISCH_TAC `(n2:int) <= curve_ord l w (y:B)` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The inverse of an invertible module over a chart is its full dual.        *)
(* ------------------------------------------------------------------------- *)

let CHART_INVERTIBLE_DUAL_MEM = prove
 (`!r f (h:A->B) a m m' v.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        chart_invertible (r,f) h a (m,m') /\
        v IN ring_carrier f /\ (!x. x IN m ==> ring_mul f v x IN a)
        ==> v IN m'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  LFT_SUBMODULE_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (m:B->bool) m'`;
    `{e:B | e IN ring_carrier f /\ ring_mul f v e IN m'}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_add f (ring_mul f v x1) (ring_mul f v x2):B`];
      MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f v x1)`];
      X_GEN_TAC `e:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `y1:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
      ASM_REWRITE_TAC[] THEN
      LFT_MEM_AS `ring_mul f (ring_mul f v x1) y1:B`];
    DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `ring_mul f v (ring_1 f):B = v` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID]; REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 2. The setting.                                                   *)
(* ========================================================================= *)

(* A lift datum with r local with maximal ideal (pu); the ring w0 with its   *)
(* residue map rs into the function field kb over k0 (constants hc), the     *)
(* residue of j being jb; the residues of the constants of r are exactly     *)
(* the constants of kb; kb is finite over k0(jb); a place that holds jb is   *)
(* a ring of fractions of the ring of the functions in all such places;      *)
(* the valuation rings vert over the charts, w0 among them, with h pu a      *)
(* nonunit of each; the elements ea, eb with their six properties.           *)
let g6_point_setting = new_definition
 `g6_point_setting (r:A ring,f:B ring) (h:A->B) (pu:A) (j:B,wj:B)
                   (a1:B->bool,a2:B->bool,a12:B->bool) (w0:B->bool)
                   (vert:(B->bool)->bool) (k0:C ring,kb:D ring) (hc:C->D)
                   (rs:B->D) (jb:D) (ea:B,eb:B,m:num) <=>
        lift_datum (r,f) h pu (j,wj) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        (!z. z IN w0
             ==> (rs z = ring_0 kb <=> z IN valuation_nonunits f w0)) /\
        rs j = jb /\
        (!c. c IN ring_carrier r
             ==> ?b. b IN ring_carrier k0 /\ rs (h c) = hc b) /\
        (!b. b IN ring_carrier k0
             ==> ?c. c IN ring_carrier r /\ rs (h c) = hc b) /\
        field_extension (k0,kb) hc /\
        finite_extension
         (subfield_generated kb (jb INSERT IMAGE hc (ring_carrier k0)),kb)
         I /\
        (!yp ph. curve_place (k0,kb) hc yp /\ jb IN yp /\ ph IN yp
                 ==> ?bt. bt IN ring_carrier kb /\
                          ~(bt IN valuation_nonunits kb yp) /\
                          (!yq. curve_place (k0,kb) hc yq /\ jb IN yq
                                ==> bt IN yq /\ ring_mul kb ph bt IN yq)) /\
        vert w0 /\
        (!vw. vert vw
              ==> valuation_subring f vw /\ a1 SUBSET vw /\ a2 SUBSET vw /\
                  h pu IN valuation_nonunits f vw) /\
        ea IN a1 /\ eb IN a2 /\
        ring_mul f (ring_pow f wj m) ea = eb /\
        ~(rs ea = ring_0 kb) /\
        (?ba. ba IN a1 /\ ring_mul f j ba = ea) /\
        (?bw. bw IN a2 /\ ring_mul f wj bw = eb) /\
        (!t. t IN a1 /\ rs t = ring_0 kb
             ==> ?s. s IN a1 /\ ring_mul f ea t = ring_mul f (h pu) s) /\
        (!t. t IN a2 /\ rs t = ring_0 kb
             ==> ?s. s IN a2 /\ ring_mul f eb t = ring_mul f (h pu) s) /\
        (!vw. vert vw /\ ~(vw = w0)
              ==> ea IN valuation_nonunits f vw /\
                  eb IN valuation_nonunits f vw) /\
        (!ph. ph IN ring_carrier kb /\
              (!yp. curve_place (k0,kb) hc yp /\ jb IN yp ==> ph IN yp)
              ==> ?a. a IN a1 /\ rs a = ring_mul kb (rs ea) ph) /\
        (!ph. ph IN ring_carrier kb /\
              (!yp. curve_place (k0,kb) hc yp /\ ring_inv kb jb IN yp
                    ==> ph IN yp)
              ==> ?a. a IN a2 /\ rs a = ring_mul kb (rs eb) ph)`;;

(* Unpacking: the clauses of the setting and of its datum, the closure       *)
(* rules of the subrings, the rules of h and of rs.                          *)
let G6S_UNFOLD_TAC : tactic =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [g6_point_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_datum]) THEN
  SUBGOAL_THEN
   `valuation_subring (f:B ring) w0 /\ a1 SUBSET w0 /\ a2 SUBSET w0 /\
    (h:A->B) pu IN valuation_nonunits f w0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  UNDISCH_TAC
   `!z. z IN w0
        ==> ((rs:B->D) z = ring_0 kb <=>
             z IN valuation_nonunits (f:B ring) w0)` THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(!z. z IN w0 /\ (rs:B->D) z = ring_0 kb
           ==> z IN valuation_nonunits (f:B ring) w0) /\
      (!z. z IN valuation_nonunits (f:B ring) w0
           ==> (rs:B->D) z = ring_0 kb)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC th THEN REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `(j:B) IN ring_carrier f /\ (wj:B) IN ring_carrier f /\
    (h:A->B) pu IN ring_carrier f /\
    h pu IN a1 /\ h pu IN a2 /\ h pu IN a12`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_mul f (ring_pow f (j:B) k) (ring_pow f wj k) = ring_1 f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC];;

(* The rules of a place yp of kb and of its nonunits.                        *)
let G6S_PLACE_TAC (yp:term) : tactic =
  MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`; yp]
    CURVE_PLACE_NONUNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`kb:D ring`; yp;
    vsubst [yp,`yp:D->bool`] `valuation_nonunits (kb:D ring) yp`]
   VALUATION_NONUNITS_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES o
    check (fun th -> lhand(concl th) = yp));;

(* The rules of a valuation ring vw of the family vert.                      *)
let G6S_VERT_TAC (vw:term) : tactic =
  FIRST_ASSUM(fun th ->
    let th' = SPEC vw th in
    if is_imp(concl th') &&
       lhand(concl th') = mk_comb(`vert:(B->bool)->bool`,vw) &&
       is_conj(rand(concl th'))
    then MP_TAC th' else failwith "G6S_VERT_TAC") THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; vw;
    vsubst [vw,`vw:B->bool`] `valuation_nonunits (f:B ring) vw`]
   VALUATION_NONUNITS_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES o
    check (fun th -> lhand(concl th) = vw));;

let G6S_SETTING_FACTS = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m)
        ==> (!x. x IN a12 ==> x IN w0) /\
            integral_domain f /\ integral_domain kb /\
            rs (h pu) = ring_0 kb /\
            jb IN ring_carrier kb /\ ~(jb = ring_0 kb) /\
            ring_inv kb jb IN ring_carrier kb /\
            ~(ring_inv kb jb = ring_0 kb) /\
            ring_mul kb jb (ring_inv kb jb) = ring_1 kb /\
            rs wj = ring_inv kb jb /\
            ring_mul f (ring_pow f j m) eb = ea /\
            ~(rs eb = ring_0 kb)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN G6S_UNFOLD_TAC THEN
  SUBGOAL_THEN `!x:B. x IN a12 ==> x IN w0` ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!y:B. y IN a12 ==> ?k. ring_mul f (ring_pow f j k) y IN a1` THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN LFT_JW_TAC `k:num` THEN
    LFT_MEM_AS
     `ring_mul f (ring_pow f wj k) (ring_mul f (ring_pow f j k) y):B`;
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (f:B ring) /\ integral_domain (kb:D ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `(rs:B->D) ((h:A->B) pu) = ring_0 kb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(jb:D) IN ring_carrier kb` ASSUME_TAC THENL
   [SUBGOAL_THEN `(rs:B->D) j IN ring_carrier kb` MP_TAC THENL
     [LFT_MEM_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(jb:D = ring_0 kb)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((rs:B->D) ea = ring_0 kb)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_THEN `ring_mul f j ba:B = ea` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv kb (jb:D) IN ring_carrier kb /\
    ~(ring_inv kb jb = ring_0 kb) /\
    ring_mul kb jb (ring_inv kb jb) = ring_1 kb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `(rs:B->D) wj = ring_inv kb jb` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul kb jb ((rs:B->D) wj) = ring_1 kb`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(rs:B->D) (ring_mul f j wj) = ring_mul kb (rs j) (rs wj)`
      MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN LFT_MEM_TAC;
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    LFT_RING_WITH
     [ASSUME `ring_mul kb jb ((rs:B->D) wj) = ring_1 kb`;
      ASSUME `ring_mul kb (jb:D) (ring_inv kb jb) = ring_1 kb`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f (ring_pow f j m) eb:B = ea` ASSUME_TAC THENL
   [LFT_RING_WITH
     [ASSUME `ring_mul f (ring_pow f wj m) ea:B = eb`;
      SPEC `m:num` (ASSUME
       `!k. ring_mul f (ring_pow f (j:B) k) (ring_pow f wj k) =
            ring_1 f`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((rs:B->D) eb = ring_0 kb)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((rs:B->D) ea = ring_0 kb)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_THEN `ring_mul f (ring_pow f j m) eb:B = ea`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let G6S_SETUP_TAC : tactic =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP G6S_SETTING_FACTS) THEN
  G6S_UNFOLD_TAC;;

(* ========================================================================= *)
(* Section 3. The residues of a chart at the places.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A chart a (a subring of w0 over r that is a finite module over r[u]):     *)
(* its residues lie in every valuation ring of kb that holds the residues    *)
(* of the constants and of u.                                                *)
(* ------------------------------------------------------------------------- *)

let G6S_CHART_RESIDUE_PLACE = prove
 (`!(r:A ring) (f:B ring) (h:A->B) a u w0 (kb:D ring) (rs:B->D) yp.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\ u IN a /\
        (?gs. FINITE gs /\ gs SUBSET a /\
              ring_span
               (subring_generated f (IMAGE h (ring_carrier r) UNION {u}),f)
               I gs = a) /\
        w0 subring_of f /\ (!x. x IN a ==> x IN w0) /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        valuation_subring kb yp /\
        (!c. c IN ring_carrier r ==> rs (h c) IN yp) /\ rs u IN yp
        ==> !x. x IN a ==> rs x IN yp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {u}),f) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_RESIDUE THEN
  MAP_EVERY EXISTS_TAC
   [`f:B ring`; `kb:D ring`; `w0:B->bool`;
    `IMAGE (h:A->B) (ring_carrier r) UNION {u}`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_IMAGE; IN_SING] THEN X_GEN_TAC `c:B` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC INTEGRAL_ELEMENT_SPAN THEN EXISTS_TAC `gs:B->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The centre of a place on a chart is a maximal ideal: the residue field    *)
(* of the place is finite over k0, and the residues of the constants of r    *)
(* are all the constants.                                                    *)
(* ------------------------------------------------------------------------- *)

let G6S_CHART_CENTRE_MAXIMAL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) a w0 (k0:C ring) (kb:D ring) (hc:C->D)
    (rs:B->D) jb yp.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        w0 subring_of f /\ (!x. x IN a ==> x IN w0) /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        (!b. b IN ring_carrier k0
             ==> ?c. c IN ring_carrier r /\ rs (h c) = hc b) /\
        field_extension (k0,kb) hc /\ jb IN ring_carrier kb /\
        finite_extension
         (subfield_generated kb (jb INSERT IMAGE hc (ring_carrier k0)),kb)
         I /\
        curve_place (k0,kb) hc yp /\ (!x. x IN a ==> rs x IN yp)
        ==> maximal_ideal (subring_generated f a)
             {x | x IN a /\ rs x IN valuation_nonunits kb yp}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`]
    CURVE_PLACE_NONUNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `?z:D. z IN yp /\ ~(z = ring_0 kb) /\ ~(ring_inv kb z IN yp)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`]
      CURVE_ORD_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:D` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:D` THEN
    SUBGOAL_THEN `~(t:D = ring_0 kb)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `curve_ord kb yp (ring_0 kb:D) = &1` THEN
      REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:D) IN yp` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`; `t:D`]
     CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated kb yp) = (yp:D->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated kb yp)
                  (valuation_nonunits (kb:D ring) yp)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    REWRITE_TAC[valuation_nonunits; EXTENSION; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated f a,subring_generated kb yp)
                      (rs:B->D)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRINGS_GENERATED THEN
    EXISTS_TAC `w0:B->bool` THEN ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `mm = valuation_nonunits (kb:D ring) yp` THEN
  ABBREV_TAC `yr = subring_generated (kb:D ring) yp` THEN
  MP_TAC(ISPECL
   [`k0:C ring`; `kb:D ring`; `hc:C->D`; `jb:D`; `yp:D->bool`; `z:D`]
   CURVE_PLACE_DEGREE_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`; `mm:D->bool`]
   CURVE_PLACE_FINITE_RESIDUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated f a,quotient_ring yr mm)
                      (ring_coset yr mm o (rs:B->D))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `yr:D ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated f (a:B->bool)`; `k0:C ring`;
    `quotient_ring (yr:D ring) mm`; `ring_coset (yr:D ring) mm o (hc:C->D)`;
    `ring_coset (yr:D ring) mm o (rs:B->D)`]
   MAXIMAL_IDEAL_ALGEBRAIC_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; o_THM] THEN
    X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!b. b IN ring_carrier k0
          ==> ?c. c IN ring_carrier r /\
                  (rs:B->D) ((h:A->B) c) = (hc:C->D) b` THEN
    DISCH_THEN(MP_TAC o SPEC `b:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(h:A->B) c` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN a` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_0 (quotient_ring (yr:D ring) mm) = mm` SUBST1_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING] THEN MATCH_MP_TAC RING_COSET_0 THEN
    UNDISCH_TAC `ring_ideal (yr:D ring) mm` THEN SIMP_TAC[ring_ideal];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In the setting: the residues of the first chart lie in the places that    *)
(* hold jb, those of the second in the places that hold 1/jb, and the        *)
(* centres of these places are maximal ideals.                               *)
(* ------------------------------------------------------------------------- *)

let G6S_CHART_PLACES = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m yp.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        curve_place (k0,kb) hc yp
        ==> (jb IN yp ==> !x. x IN a1 ==> rs x IN yp) /\
            (ring_inv kb jb IN yp ==> !x. x IN a2 ==> rs x IN yp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN G6S_SETUP_TAC THEN
  G6S_PLACE_TAC `yp:D->bool` THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (rs:B->D) ((h:A->B) c) IN yp`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!c. c IN ring_carrier r
          ==> ?b. b IN ring_carrier k0 /\
                  (rs:B->D) ((h:A->B) c) = (hc:C->D) b` THEN
    DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC G6S_CHART_RESIDUE_PLACE THENL
   [MAP_EVERY EXISTS_TAC
     [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`; `w0:B->bool`; `kb:D ring`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `gj:B->bool` THEN
    ASM_REWRITE_TAC[SUBSET];
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `f:B ring`; `h:A->B`; `wj:B`; `w0:B->bool`; `kb:D ring`] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `gw:B->bool` THEN
    ASM_REWRITE_TAC[SUBSET]]);;

let G6S_CENTRE_MAXIMAL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m yp.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        curve_place (k0,kb) hc yp
        ==> (jb IN yp
             ==> maximal_ideal (subring_generated f a1)
                  {x | x IN a1 /\ rs x IN valuation_nonunits kb yp}) /\
            (ring_inv kb jb IN yp
             ==> maximal_ideal (subring_generated f a2)
                  {x | x IN a2 /\ rs x IN valuation_nonunits kb yp})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_CHART_PLACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  G6S_SETUP_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC G6S_CHART_CENTRE_MAXIMAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `h:A->B`; `w0:B->bool`; `k0:C ring`; `hc:C->D`; `jb:D`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A good place: a place that holds jb where the residue of ea is a unit.    *)
(* There jb, 1/jb and the residue of eb are units, and the residues of both  *)
(* charts lie in the place.                                                  *)
(* ------------------------------------------------------------------------- *)

let G6S_GOOD_PLACE = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m yp.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        curve_place (k0,kb) hc yp /\ jb IN yp /\
        ~(rs ea IN valuation_nonunits kb yp)
        ==> ring_inv kb jb IN yp /\
            ~(jb IN valuation_nonunits kb yp) /\
            ~(ring_inv kb jb IN valuation_nonunits kb yp) /\
            ~(rs eb IN valuation_nonunits kb yp) /\
            (!x. x IN a1 ==> rs x IN yp) /\ (!x. x IN a2 ==> rs x IN yp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_CHART_PLACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  G6S_SETUP_TAC THEN G6S_PLACE_TAC `yp:D->bool` THEN
  SUBGOAL_THEN `~((jb:D) IN valuation_nonunits kb yp)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((rs:B->D) ea IN valuation_nonunits kb yp)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_THEN `ring_mul f j ba:B = ea` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv kb (jb:D) IN yp /\
    ~(ring_inv kb jb IN valuation_nonunits kb yp)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN a2 ==> (rs:B->D) x IN yp` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((rs:B->D) ea IN valuation_nonunits kb yp)` THEN
  REWRITE_TAC[] THEN
  UNDISCH_THEN `ring_mul f (ring_pow f j m) eb:B = ea`
   (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* The clause "the nonunits of the place yp are a prime ideal" as a theorem  *)
(* on the assumptions that G6S_PLACE_TAC makes.                              *)
let G6S_PRIME_THM (yp:term) : thm =
  ASSUME(vsubst [yp,`yp:D->bool`]
   `!y z. y IN yp /\ z IN yp /\
          ring_mul kb y z IN valuation_nonunits (kb:D ring) yp
          ==> y IN valuation_nonunits kb yp \/
              z IN valuation_nonunits kb yp`);;

(* ------------------------------------------------------------------------- *)
(* A good place is a ring of fractions of the residues of each chart: every  *)
(* element of the place is a quotient of two residues, the denominator a     *)
(* unit of the place.                                                        *)
(* ------------------------------------------------------------------------- *)

let G6S_GOOD_PLACE_LOCAL = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m yp ph.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        curve_place (k0,kb) hc yp /\ jb IN yp /\
        ~(rs ea IN valuation_nonunits kb yp) /\ ph IN yp
        ==> (?c b. c IN a1 /\ b IN a1 /\
                   ~(rs b IN valuation_nonunits kb yp) /\
                   ring_mul kb ph (rs b) = rs c) /\
            (?c b. c IN a2 /\ b IN a2 /\
                   ~(rs b IN valuation_nonunits kb yp) /\
                   ring_mul kb ph (rs b) = rs c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_GOOD_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  G6S_SETUP_TAC THEN G6S_PLACE_TAC `yp:D->bool` THEN
  SUBGOAL_THEN
   `?c b:B. c IN a1 /\ b IN a1 /\
            ~((rs:B->D) b IN valuation_nonunits kb yp) /\
            ring_mul kb ph (rs b) = rs c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `!yp ph. curve_place (k0,kb) (hc:C->D) yp /\ jb IN yp /\ ph IN yp
              ==> ?bt. bt IN ring_carrier kb /\
                       ~(bt IN valuation_nonunits kb yp) /\
                       (!yq. curve_place (k0,kb) hc yq /\ jb IN yq
                             ==> bt IN yq /\ ring_mul kb ph bt IN yq)` THEN
    DISCH_THEN(MP_TAC o SPECL [`yp:D->bool`; `ph:D`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `bt:D` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(bt:D) IN yp /\ ring_mul kb ph bt IN yp`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `!ph. ph IN ring_carrier kb /\
           (!yp. curve_place (k0,kb) (hc:C->D) yp /\ jb IN yp ==> ph IN yp)
           ==> ?a. a IN a1 /\ (rs:B->D) a = ring_mul kb (rs ea) ph` THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `bt:D` th) THEN MP_TAC(SPEC `ring_mul kb ph bt:D` th)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`c:B`; `b:B`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`(rs:B->D) ea`; `bt:D`]
       (G6S_PRIME_THM `yp:D->bool`)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      LFT_RING_WITH []];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`c:B`; `b:B`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?k1. ring_mul f (ring_pow f wj k1) (c:B) IN a2`
  (X_CHOOSE_TAC `k1:num`) THENL
   [UNDISCH_TAC
     `!y:B. y IN a12 ==> ?k. ring_mul f (ring_pow f wj k) y IN a2` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?k2. ring_mul f (ring_pow f wj k2) (b:B) IN a2`
  (X_CHOOSE_TAC `k2:num`) THENL
   [UNDISCH_TAC
     `!y:B. y IN a12 ==> ?k. ring_mul f (ring_pow f wj k) y IN a2` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f wj (k1 + k2)) (c:B) IN a2 /\
    ring_mul f (ring_pow f wj (k1 + k2)) (b:B) IN a2`
  STRIP_ASSUME_TAC THENL
   [LFT_POW_ADD_TAC `wj:B` `k1:num` `k2:num` THEN CONJ_TAC THENL
     [LFT_MEM_AS
       `ring_mul f (ring_pow f wj k2)
                   (ring_mul f (ring_pow f wj k1) c):B`;
      LFT_MEM_AS
       `ring_mul f (ring_pow f wj k1)
                   (ring_mul f (ring_pow f wj k2) b):B`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(ring_pow kb (ring_inv kb (jb:D)) n IN valuation_nonunits kb yp)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`ring_inv kb (jb:D)`; `ring_pow kb (ring_inv kb (jb:D)) n`]
     (G6S_PRIME_THM `yp:D->bool`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f (ring_pow f wj (k1 + k2)) (c:B)`;
    `ring_mul f (ring_pow f wj (k1 + k2)) (b:B)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL
     [`ring_pow kb (ring_inv kb (jb:D)) (k1 + k2)`; `(rs:B->D) b`]
     (G6S_PRIME_THM `yp:D->bool`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    LFT_RING_WITH [ASSUME `ring_mul kb ph ((rs:B->D) b) = rs (c:B)`]]);;

(* ------------------------------------------------------------------------- *)
(* Two places are separated by a chart on which the first has a maximal      *)
(* centre and is a ring of fractions: some element of the chart has a        *)
(* residue that is a nonunit of the first place and a unit of the second.    *)
(* ------------------------------------------------------------------------- *)

let G6S_PLACE_SEPARATE = prove
 (`!(f:B ring) a w0 (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) yp yq.
        a subring_of f /\ w0 subring_of f /\ (!x. x IN a ==> x IN w0) /\
        ring_homomorphism (subring_generated f w0,kb) rs /\
        curve_place (k0,kb) hc yp /\ curve_place (k0,kb) hc yq /\
        ~(yp = yq) /\
        (!x. x IN a ==> rs x IN yp) /\ (!x. x IN a ==> rs x IN yq) /\
        maximal_ideal (subring_generated f a)
         {x | x IN a /\ rs x IN valuation_nonunits kb yp} /\
        (!ph. ph IN yp
              ==> ?c b. c IN a /\ b IN a /\
                        ~(rs b IN valuation_nonunits kb yp) /\
                        ring_mul kb ph (rs b) = rs c)
        ==> ?y. y IN a /\ rs y IN valuation_nonunits kb yp /\
                ~(rs y IN valuation_nonunits kb yq)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "loc" (last l)) THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  DISCH_THEN(LABEL_TAC "no" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  MP_TAC(ISPECL [`f:B ring`; `kb:D ring`; `w0:B->bool`; `rs:B->D`]
    G6S_RESIDUE_MAP_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  G6S_PLACE_TAC `yp:D->bool` THEN G6S_PLACE_TAC `yq:D->bool` THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a:B->bool`;
    `{x:B | x IN a /\ (rs:B->D) x IN valuation_nonunits kb yp}`]
   MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "inv") THEN
  SUBGOAL_THEN
   `!t:B. t IN a /\ (rs:B->D) t IN valuation_nonunits kb yq
          ==> rs t IN valuation_nonunits kb yp`
  (LABEL_TAC "rev") THENL
   [X_GEN_TAC `t:B` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    REMOVE_THEN "inv" (MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `s:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (LABEL_TAC "tu" o AP_TERM `rs:B->D`))))) THEN
    UNDISCH_TAC `~(ring_1 kb:D IN valuation_nonunits kb yq)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 kb:D =
      ring_sub kb (ring_mul kb (rs (t:B)) (rs (u:B))) (rs (s:B))`
    SUBST1_TAC THENL
     [REMOVE_THEN "tu" MP_TAC THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(fun th -> LFT_RING_WITH [th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(rs:B->D) s IN valuation_nonunits kb yq` ASSUME_TAC THENL
     [USE_THEN "no" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(yp:D->bool) SUBSET yq` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `ph:D` THEN DISCH_TAC THEN
    REMOVE_THEN "loc" (MP_TAC o SPEC `ph:D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `b:B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `~((rs:B->D) b IN valuation_nonunits kb yq)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((rs:B->D) b IN valuation_nonunits kb yp)` THEN
      REWRITE_TAC[] THEN USE_THEN "rev" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((rs:B->D) b = ring_0 kb) /\ ring_inv kb (rs b) IN yq`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ph:D = ring_mul kb (rs (c:B)) (ring_inv kb (rs (b:B)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`kb:D ring`; `(rs:B->D) b`] FIELD_MUL_RINV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      LFT_RING_WITH
       [ASSUME `ring_mul kb ph ((rs:B->D) b) = rs (c:B)`;
        ASSUME `ring_mul kb ((rs:B->D) b) (ring_inv kb (rs b)) =
                ring_1 kb`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `~(yp:D->bool = yq)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`]
    CURVE_PLACE_SUBSET_EQ) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 4. The good point.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A good place yp is a good point of the first chart: its centre xm is a    *)
(* maximal ideal that holds h pu, and for z in xm with a residue of order 1  *)
(* at yp: xm is generated by h pu and z up to a factor outside xm, and z is  *)
(* regular modulo h pu up to such a factor (the factor is ea times a         *)
(* denominator; ea carries the kernel of rs on a1 into the multiples of      *)
(* h pu).                                                                    *)
(* ------------------------------------------------------------------------- *)

let G6S_GOOD_POINT = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j wj a1 a2 a12 w0 vert
    (k0:C ring) (kb:D ring) (hc:C->D) (rs:B->D) jb ea eb m yp.
        g6_point_setting (r,f) h pu (j,wj) (a1,a2,a12) w0 vert
                         (k0,kb) hc rs jb (ea,eb,m) /\
        curve_place (k0,kb) hc yp /\ jb IN yp /\
        ~(rs ea IN valuation_nonunits kb yp)
        ==> ?z. lift_good_point f (h pu) a1
                 ({a | a IN a1 /\ rs a IN valuation_nonunits kb yp},z) /\
                curve_ord kb yp (rs z) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL G6S_GOOD_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL G6S_CENTRE_MAXIMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!ph:D. ph IN yp
           ==> ?c b:B. c IN a1 /\ b IN a1 /\
                       ~((rs:B->D) b IN valuation_nonunits kb yp) /\
                       ring_mul kb ph (rs b) = rs c`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `ph:D` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL G6S_GOOD_PLACE_LOCAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  G6S_SETUP_TAC THEN G6S_PLACE_TAC `yp:D->bool` THEN
  MP_TAC(ISPECL [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`]
    CURVE_ORD_EQ_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t0:D` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(t0:D = ring_0 kb)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `curve_ord kb yp (ring_0 kb:D) = &1` THEN
    REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(t0:D) IN yp` ASSUME_TAC THENL
   [MATCH_MP_TAC(ASSUME
     `!x. x IN ring_carrier kb /\ &0 <= curve_ord kb yp x
          ==> x IN (yp:D->bool)`) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "loc" (MP_TAC o SPEC `t0:D`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `z:B` THEN
  SUBGOAL_THEN `curve_ord kb yp ((rs:B->D) z) = &1` ASSUME_TAC THENL
   [UNDISCH_THEN `ring_mul kb t0 ((rs:B->D) b) = rs (z:B)`
     (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`; `t0:D`;
      `(rs:B->D) b`] CURVE_ORD_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rs:B->D) z IN valuation_nonunits kb yp` ASSUME_TAC THENL
   [MATCH_MP_TAC(ASSUME
     `!x. x IN yp /\ &0 < curve_ord kb yp x
          ==> x IN valuation_nonunits (kb:D ring) yp`) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((rs:B->D) z = ring_0 kb) /\ ring_inv kb (rs z) IN ring_carrier kb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_INV]] THEN DISCH_TAC THEN
    UNDISCH_TAC `curve_ord kb yp ((rs:B->D) z) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[lift_good_point; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_div kb ((rs:B->D) y) (rs (z:B)) IN yp`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `(rs:B->D) y = ring_0 kb` THENL
       [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO]; ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME
       `!x. x IN ring_carrier kb /\ &0 <= curve_ord kb yp x
            ==> x IN (yp:D->bool)`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k0:C ring`; `kb:D ring`; `hc:C->D`; `yp:D->bool`;
        `(rs:B->D) y`; `(rs:B->D) z`] CURVE_ORD_DIV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `(rs:B->D) y` (ASSUME
       `!x. x IN valuation_nonunits kb yp
            ==> x = ring_0 kb \/ &0 < curve_ord kb (yp:D->bool) x`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "loc"
     (MP_TAC o SPEC `ring_div kb ((rs:B->D) y) (rs (z:B))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:B` (X_CHOOSE_THEN `b0:B`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(rs:B->D) (ring_sub f (ring_mul f b0 y) (ring_mul f c0 z)) =
      ring_0 kb`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(rs:B->D) (ring_sub f (ring_mul f b0 y) (ring_mul f c0 z)) =
        ring_sub kb (ring_mul kb (rs b0) (rs y))
                    (ring_mul kb (rs c0) (rs z))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`kb:D ring`; `(rs:B->D) z`] FIELD_MUL_LINV) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
      UNDISCH_TAC
       `ring_mul kb (ring_div kb ((rs:B->D) y) (rs (z:B))) (rs (b0:B)) =
        rs (c0:B)` THEN
      REWRITE_TAC[ring_div] THEN DISCH_TAC THEN
      LFT_RING_WITH
       [ASSUME
         `ring_mul kb (ring_mul kb ((rs:B->D) y) (ring_inv kb (rs (z:B))))
                      (rs (b0:B)) = rs (c0:B)`;
        ASSUME
         `ring_mul kb (ring_inv kb ((rs:B->D) z)) (rs z) = ring_1 kb`];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!t. t IN a1 /\ (rs:B->D) t = ring_0 kb
          ==> ?s. s IN a1 /\
                  ring_mul f ea t = ring_mul f ((h:A->B) pu) s` THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_sub f (ring_mul f b0 y) (ring_mul f c0 z):B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN LFT_MEM_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f ea b0:B`; `s:B`; `ring_mul f ea c0:B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(rs:B->D) ea`; `(rs:B->D) b0`]
       (G6S_PRIME_THM `yp:D->bool`)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[];
      LFT_MEM_TAC;
      LFT_RING_WITH
       [ASSUME
         `ring_mul f ea
           (ring_sub f (ring_mul f b0 y) (ring_mul f c0 z)):B =
          ring_mul f ((h:A->B) pu) s`]];
    MAP_EVERY X_GEN_TAC [`c1:B`; `b1:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "zc" o AP_TERM `rs:B->D`))) THEN
    SUBGOAL_THEN `(rs:B->D) c1 = ring_0 kb` ASSUME_TAC THENL
     [REMOVE_THEN "zc" MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0];
      ALL_TAC] THEN
    UNDISCH_TAC
     `!t. t IN a1 /\ (rs:B->D) t = ring_0 kb
          ==> ?s. s IN a1 /\
                  ring_mul f ea t = ring_mul f ((h:A->B) pu) s` THEN
    DISCH_THEN(MP_TAC o SPEC `c1:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`ea:B`; `s:B`] THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_g6_s3_place_saved_interface;;
type_invention_error := mg_g6_s3_place_saved_tie;;
