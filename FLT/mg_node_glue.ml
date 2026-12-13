(* ========================================================================= *)
(* Gluing at a node: the two residue values of a function regular on the     *)
(* tube of a node agree, from a crossing and the separation of one place.    *)
(*                                                                           *)
(* The setting is the tube of a node of FLT/mg_node_annulus.ml: two          *)
(* regular prolongations (w1,r1), (w2,r2) of a valuation subring v of the    *)
(* constants to a function field l, places x1, x2 of the two residue fields  *)
(* and a set S of rational places of l with the sum formula of the orders.   *)
(* A function is REGULAR ON THE TUBE when it lies in w1, in w2 and in every  *)
(* place of S. Its first residue VANISHES when r1 f is 0 or has positive     *)
(* order at x1; likewise for the second residue at x2.                       *)
(*                                                                           *)
(*   CURVE_NODE_TUBE_QUOTIENT_NONUNIT_SND    the pole lemma: if f^n / y is   *)
(*       integral for the first prolongation, for y a unit of w2 with 1 / y  *)
(*       regular on S and second residue vanishing at x2, then the second    *)
(*       residue of f vanishes (else the second residue of f^n / y has a     *)
(*       pole at x2, against the regularity of the residues).                *)
(*   CURVE_NODE_TUBE_NONUNIT_VALUE_RESIDUES  a function regular on the tube  *)
(*       with a nonunit value at one place of S has a vanishing residue      *)
(*       (subtract the value: a zero on S, residues of order 0).             *)
(*   CURVE_NODE_TUBE_KERNEL_OF_CROSSING      for v archimedean and x y =     *)
(*       c u on the tube (c a nonzero constant of v, u a unit on the tube,   *)
(*       the second residue of x nonzero and vanishing at x2): first residue *)
(*       0 implies second residue vanishing. Write f = d b with d a nonunit  *)
(*       constant and b a unit of w1, take d^n = c e: f^n / x = e b^n y / u, *)
(*       and the pole lemma applies.                                         *)
(*   CURVE_NODE_TUBE_GLUED                   with that kernel inclusion, one *)
(*       function with first residue 0 and second residue not 0, and the     *)
(*       separation of x1 by the first residues and the nonunit values at a  *)
(*       place of S: second residue vanishing implies first residue          *)
(*       vanishing. The first residues of the functions whose second residue *)
(*       vanishes form a prime ideal of the ring of all first residues; a    *)
(*       place of the first residue field lies over it; by the separation it *)
(*       is x1.                                                              *)
(*                                                                           *)
(* Beside these: the positive order clauses of a place, the ring of the      *)
(* functions regular on a tube, and the clauses of the vanishing residues.   *)
(* No completion and no node ring is used.                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines (seven files   *)
(* of the libraries are needed by name, each under the numeral order of its  *)
(* own load) and restores the interface and the type invention flag at its   *)
(* end.                                                                      *)
(* ========================================================================= *)
let mg_node_glue_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
needs "FLT/mg_node_annulus.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
type_invention_error := false;;
needs "Permutation/permuted.ml";;
type_invention_error := false;;
needs "Algebra/regular.ml";;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
prioritize_real();;
type_invention_error := false;;
needs "Algebra/dvr.ml";;
prioritize_num();;
type_invention_error := false;;
needs "Library/integer.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "Library/multiplicative.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/fibremodelspplace.ml";;
type_invention_error := true;;

let mg_node_glue_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* One place, the elements of positive order                                 *)
(* ------------------------------------------------------------------------- *)

(* At a place w the elements that are 0 or of positive order are closed      *)
(* under sums and differences and under multiples by elements of order at    *)
(* least 0; a product of two elements of order at least 0 is among them only *)
(* if a factor is.                                                           *)
let CURVE_PLACE_POS_ORD_CLAUSES = prove
 (`!k l (h:A->B) w.
     curve_place (k,l) h w
     ==> (!a b. a IN ring_carrier l /\ b IN ring_carrier l /\
                (a = ring_0 l \/ &0 < curve_ord l w a) /\
                (b = ring_0 l \/ &0 < curve_ord l w b)
                ==> (ring_add l a b = ring_0 l \/
                     &0 < curve_ord l w (ring_add l a b)) /\
                    (ring_sub l a b = ring_0 l \/
                     &0 < curve_ord l w (ring_sub l a b))) /\
         (!a b. a IN ring_carrier l /\ b IN ring_carrier l /\
                &0 <= curve_ord l w a /\
                (b = ring_0 l \/ &0 < curve_ord l w b)
                ==> ring_mul l a b = ring_0 l \/
                    &0 < curve_ord l w (ring_mul l a b)) /\
         (!a b. a IN ring_carrier l /\ b IN ring_carrier l /\
                &0 <= curve_ord l w a /\ &0 <= curve_ord l w b /\
                (ring_mul l a b = ring_0 l \/
                 &0 < curve_ord l w (ring_mul l a b))
                ==> (a = ring_0 l \/ &0 < curve_ord l w a) \/
                    b = ring_0 l \/ &0 < curve_ord l w b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `!a b:B. a IN ring_carrier l /\ b IN ring_carrier l /\
            (a = ring_0 l \/ &0 < curve_ord l w a) /\
            (b = ring_0 l \/ &0 < curve_ord l w b)
            ==> ring_add l a b = ring_0 l \/
                &0 < curve_ord l w (ring_add l a b)`
  (LABEL_TAC "add") THENL
   [MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN
    ASM_CASES_TAC `a:B = ring_0 l` THENL
     [ASM_SIMP_TAC[RING_ADD_LZERO] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `b:B = ring_0 l` THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `ring_add l a b:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `a:B`; `b:B`] CURVE_ORD_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < curve_ord l w (a:B)` THEN
    UNDISCH_TAC `&0 < curve_ord l w (b:B)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_sub] THEN USE_THEN "add" MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `b:B`]
        CURVE_ORD_NEG) THEN
      ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]];
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN
    ASM_CASES_TAC `b:B = ring_0 l` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `a:B = ring_0 l` THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `a:B`; `b:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `&0 <= curve_ord l w (a:B)` THEN
    UNDISCH_TAC `&0 < curve_ord l w (b:B)` THEN INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN
    ASM_CASES_TAC `a:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `b:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL [ASM_SMT_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `a:B`; `b:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < curve_ord l w (ring_mul l (a:B) b)` THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The functions regular on a tube                                           *)
(* ------------------------------------------------------------------------- *)

(* The arguments of a tube, and of its two places, for the instantiations.   *)
let mg_node_glue_tube =
  [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`; `s1:A->C`;
   `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`; `w2:B->bool`;
   `r2:B->D`; `x1:C->bool`; `x2:D->bool`; `S:(B->bool)->bool`];;

let mg_node_glue_place1 =
  [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`; `fb1:C ring`;
   `I:C->C`; `x1:C->bool`];;

let mg_node_glue_place2 =
  [`subfield_generated (fb2:D ring) (IMAGE (s2:A->D) v)`; `fb2:D ring`;
   `I:D->D`; `x2:D->bool`];;

(* The assumption with the label lab at the terms tms, its antecedent        *)
(* discharged by rewriting with the assumptions. (Rewriting the instance     *)
(* itself with the assumptions would turn it into T.)                        *)
let mg_node_glue_inst lab tms =
  USE_THEN lab (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* The functions regular on a tube form a subring of l that holds the        *)
(* constants of v.                                                           *)
let CURVE_NODE_TUBE_REGULAR_SUBRING = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S
     ==> {f | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)} subring_of l /\
         (!c. c IN v
              ==> h c IN {f | f IN w1 /\ f IN w2 /\
                              (!P. P IN S ==> f IN P)})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> P subring_of l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[subring_of; IN_ELIM_THM] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(w1:B->bool) subring_of l` THEN
      REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG; IN_SUBRING_ADD;
                 IN_SUBRING_MUL] THEN
    ASM_MESON_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG;
                  IN_SUBRING_ADD; IN_SUBRING_MUL];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[]]);;

(* The functions regular on a tube whose second residue is 0 or vanishes at  *)
(* x2 are closed under sums, differences and multiples by functions regular  *)
(* on the tube; a product is among them only if a factor is; 1 is not.       *)
let CURVE_NODE_TUBE_NONUNIT_SND_CLAUSES = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S
     ==> (!f e. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
                e IN w1 /\ e IN w2 /\ (!P. P IN S ==> e IN P) /\
                (r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)) /\
                (r2 e = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 e))
                ==> (r2 (ring_add l f e) = ring_0 fb2 \/
                     &0 < curve_ord fb2 x2 (r2 (ring_add l f e))) /\
                    (r2 (ring_sub l f e) = ring_0 fb2 \/
                     &0 < curve_ord fb2 x2 (r2 (ring_sub l f e)))) /\
         (!f e. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
                e IN w1 /\ e IN w2 /\ (!P. P IN S ==> e IN P) /\
                (r2 e = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 e))
                ==> r2 (ring_mul l f e) = ring_0 fb2 \/
                    &0 < curve_ord fb2 x2 (r2 (ring_mul l f e))) /\
         (!f e. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
                e IN w1 /\ e IN w2 /\ (!P. P IN S ==> e IN P) /\
                (r2 (ring_mul l f e) = ring_0 fb2 \/
                 &0 < curve_ord fb2 x2 (r2 (ring_mul l f e)))
                ==> (r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)) \/
                    r2 e = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 e)) /\
         ~(r2 (ring_1 l) = ring_0 fb2 \/
           &0 < curve_ord fb2 x2 (r2 (ring_1 l)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "ws wc rz ro rops" THEN
  MP_TAC(ISPECL mg_node_glue_place2 CURVE_PLACE_POS_ORD_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "padd pmul pprime" THEN
  SUBGOAL_THEN
   `!f:B. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)
          ==> (r2:B->D) f IN ring_carrier fb2 /\
              &0 <= curve_ord fb2 x2 (r2 f)`
  (LABEL_TAC "reg") THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `(r2:B->D) f = ring_0 fb2` THENL
     [ASM_REWRITE_TAC[CURVE_ORD_0; INT_LE_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL (mg_node_glue_tube @ [`f:B`]) CURVE_NODE_TUBE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B`; `e:B`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    mg_node_glue_inst "rops" [`f:B`; `e:B`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "padd" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B`; `e:B`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    mg_node_glue_inst "rops" [`f:B`; `e:B`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "pmul" MATCH_MP_TAC THEN
    mg_node_glue_inst "reg" [`f:B`] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B`; `e:B`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    REMOVE_THEN "pprime" MATCH_MP_TAC THEN
    mg_node_glue_inst "reg" [`f:B`] THEN STRIP_TAC THEN
    mg_node_glue_inst "reg" [`e:B`] THEN STRIP_TAC THEN
    mg_node_glue_inst "rops" [`f:B`; `e:B`] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL mg_node_glue_place2 CURVE_ORD_1) THEN
    MP_TAC(ISPECL mg_node_glue_place2 CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; INT_LT_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The pole lemma                                                            *)
(* ------------------------------------------------------------------------- *)

(* f regular on the tube, y a unit of w2 whose second residue vanishes at x2 *)
(* and whose inverse is regular on S, f^n / y integral for the first         *)
(* prolongation: then the second residue of f is 0 or vanishes at x2. For    *)
(* z = f^n / y is regular on the tube, and if the second residue of f had    *)
(* order 0 the second residue of z would have a pole at x2.                  *)
let CURVE_NODE_TUBE_QUOTIENT_NONUNIT_SND = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    f y n.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
     y IN w2 /\ ~(r2 y = ring_0 fb2) /\ &0 < curve_ord fb2 x2 (r2 y) /\
     (!P. P IN S ==> ring_inv l y IN P) /\
     ring_mul l (ring_pow l f n) (ring_inv l y) IN w1
     ==> r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> P subring_of l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated l w2,fb2) (r2:B->D)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2) (w2,r2)` THEN
    SIMP_TAC[regular_prolongation];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL mg_node_glue_place2 CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`; `y:B`]
    REGULAR_PROLONGATION_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(r2:B->D) (ring_pow l f n) = ring_pow fb2 (r2 f) n`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`f:B`; `n:num`] o
      MATCH_MP RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (f:B) n) (ring_inv l y) IN w2 /\
    (!P. P IN S ==> ring_mul l (ring_pow l f n) (ring_inv l y) IN P) /\
    (r2:B->D) (ring_mul l (ring_pow l f n) (ring_inv l y)) =
    ring_mul fb2 (ring_pow fb2 (r2 f) n) (ring_inv fb2 (r2 y))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
      ASM_SIMP_TAC[IN_SUBRING_POW]];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul l (ring_pow l (f:B) n) (ring_inv l y) IN w1` THEN
  SPEC_TAC(`ring_mul l (ring_pow l (f:B) n) (ring_inv l y)`,`z:B`) THEN
  GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(r2:B->D) f = ring_0 fb2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_ord fb2 x2 ((r2:B->D) f) = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL (mg_node_glue_tube @ [`f:B`]) CURVE_NODE_TUBE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `curve_ord fb2 x2 ((r2:B->D) f) <= &0` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r2:B->D) f IN ring_carrier fb2 /\ r2 y IN ring_carrier fb2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow fb2 ((r2:B->D) f) n IN ring_carrier fb2 /\
    ~(ring_pow fb2 (r2 f) n = ring_0 fb2) /\
    ring_inv fb2 (r2 y) IN ring_carrier fb2 /\
    ~(ring_inv fb2 ((r2:B->D) y) = ring_0 fb2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL (mg_node_glue_tube @ [`z:B`]) CURVE_NODE_TUBE_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN
  MP_TAC(ISPECL (mg_node_glue_place2 @
     [`ring_pow fb2 ((r2:B->D) f) n`; `ring_inv fb2 ((r2:B->D) y)`])
    CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL (mg_node_glue_place2 @ [`(r2:B->D) f`; `n:num`])
    CURVE_ORD_POW) THEN
  MP_TAC(ISPECL (mg_node_glue_place2 @ [`(r2:B->D) y`]) CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  UNDISCH_TAC `&0 < curve_ord fb2 x2 ((r2:B->D) y)` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A nonunit value at one place of the tube                                  *)
(* ------------------------------------------------------------------------- *)

(* A function regular on the tube with a nonunit value a at a place P0 of S  *)
(* has a residue that is 0 or vanishes: f - h a has the residues of f and a  *)
(* zero at P0, so its two residue orders cannot both be 0. (The converse for *)
(* both residues is CURVE_NODE_TUBE_VALUE_NONUNIT.)                          *)
let CURVE_NODE_TUBE_NONUNIT_VALUE_RESIDUES = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    f P0.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\ P0 IN S /\
     (curve_eval (k,l) h P0 f = ring_0 k \/
      ~(ring_inv k (curve_eval (k,l) h P0 f) IN v))
     ==> (r1 f = ring_0 fb1 \/ &0 < curve_ord fb1 x1 (r1 f)) \/
         r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  ASM_CASES_TAC `(r1:B->C) f = ring_0 fb1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(r2:B->D) f = ring_0 fb2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
  REWRITE_TAC[INT_NOT_LT] THEN STRIP_TAC THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) P0 f` THEN
  SUBGOAL_THEN `(a:A) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s1:A->C) a = ring_0 fb1 /\ (s2:A->D) a = ring_0 fb2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
      REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
      REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `(r1:B->C) (ring_sub l f (h (a:A))) = r1 f /\
    (r2:B->D) (ring_sub l f (h a)) = r2 f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l f ((h:A->B) a) = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `r1:B->C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL (mg_node_glue_tube @ [`f:B`; `a:A`])
    CURVE_NODE_TUBE_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "b1 b2 bS bz" THEN
  REMOVE_THEN "bz" (MP_TAC o SPEC `P0:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (mg_node_glue_tube @ [`ring_sub l f ((h:A->B) a)`])
    CURVE_NODE_TUBE_SUM_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [EXISTS_TAC `P0:B->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) f) <= &0` THEN
  UNDISCH_TAC `curve_ord fb2 x2 ((r2:B->D) f) <= &0` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The kernel inclusion from a crossing                                      *)
(* ------------------------------------------------------------------------- *)

(* Two identities in a commutative ring for a crossing x y = c u with        *)
(* inverses ix, ic, iu of x, c, u.                                           *)
let mg_node_glue_quot = RING_RULE
 `!r x y u c t ix iu:A.
     x IN ring_carrier r /\ y IN ring_carrier r /\ u IN ring_carrier r /\
     c IN ring_carrier r /\ t IN ring_carrier r /\ ix IN ring_carrier r /\
     iu IN ring_carrier r /\
     ring_mul r x y = ring_mul r c u /\
     ring_mul r x ix = ring_1 r /\ ring_mul r u iu = ring_1 r
     ==> ring_mul r (ring_mul r c t) ix = ring_mul r t (ring_mul r y iu)`;;

let mg_node_glue_inv = RING_RULE
 `!r x y u c ic iu:A.
     x IN ring_carrier r /\ y IN ring_carrier r /\ u IN ring_carrier r /\
     c IN ring_carrier r /\ ic IN ring_carrier r /\ iu IN ring_carrier r /\
     ring_mul r x y = ring_mul r c u /\
     ring_mul r c ic = ring_1 r /\ ring_mul r u iu = ring_1 r
     ==> ring_mul r x (ring_mul r (ring_mul r y ic) iu) = ring_1 r`;;

(* v archimedean (a power of a nonunit is a multiple of any nonzero element  *)
(* of v), x, y, u and 1 / u regular on the tube with x y = h c u for a       *)
(* nonzero c in v, the second residue of x nonzero and vanishing at x2: a    *)
(* function f regular on the tube with first residue 0 has second residue 0  *)
(* or vanishing at x2. For f = h d b with d a nonunit of v and b a unit of   *)
(* w1 (scale f into the units of w1); d^n = c e gives f^n / x = h e b^n y /  *)
(* u, integral for the first prolongation; 1 / x = y / (h c u) is regular on *)
(* S; so the pole lemma applies with x.                                      *)
let CURVE_NODE_TUBE_KERNEL_OF_CROSSING = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    x y u c f.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n d. d IN v /\ ring_pow k a n = ring_mul k b d) /\
     x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
     y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
     u IN w1 /\ u IN w2 /\ (!P. P IN S ==> u IN P) /\
     ~(u = ring_0 l) /\
     ring_inv l u IN w1 /\ ring_inv l u IN w2 /\
     (!P. P IN S ==> ring_inv l u IN P) /\
     c IN v /\ ~(c = ring_0 k) /\
     ring_mul l x y = ring_mul l (h c) u /\
     ~(r2 x = ring_0 fb2) /\ &0 < curve_ord fb2 x2 (r2 x) /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
     r1 f = ring_0 fb1
     ==> r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ASM_CASES_TAC `f:B = ring_0 l` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ x IN ring_carrier l /\
    y IN ring_carrier l /\ u IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((r2:B->D) (ring_0 l) = ring_0 fb2)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN ring_carrier k ==> (h:A->B) z IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> P subring_of l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(P:B->bool) (z:A). P IN S /\ z IN ring_carrier k ==> (h:A->B) z IN P`
  ASSUME_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) (ring_0 k)) f = ring_0 l` ASSUME_TAC
  THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC `f:B` (last(CONJUNCTS(GEN_REWRITE_RULE I
   [regular_prolongation] (ASSUME
     `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1) (w1,r1)`))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(c0:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~((r1:B->C) (ring_mul l (h (ring_0 k:A)) f) = ring_0 fb1)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((c0:A) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((r1:B->C) (ring_mul l (h (c0:A)) f) = ring_0 fb1)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (c0:A) IN v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `c0:A` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_inv k (c0:A)`; `c:A`] o
    check (mg_node_has "ring_pow")) THEN
  ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) (ring_inv k c0)) (h c0) = ring_1 l`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`ring_inv k (c0:A)`; `c0:A`] (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) (ring_inv k c0)) (ring_mul l (h c0) f) = f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r a b t:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ t IN ring_carrier r /\
        ring_mul r a b = ring_1 r
        ==> ring_mul r a (ring_mul r b t) = t`) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_inv k (c0:A)` THEN
  ABBREV_TAC `b = ring_mul l ((h:A->B) c0) f` THEN
  SUBGOAL_THEN
   `(d:A) IN ring_carrier k /\ (e:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k /\ (b:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (c:A) IN ring_carrier k /\
    (h:A->B) (ring_inv k c) IN ring_carrier l /\
    h c IN ring_carrier l /\ h e IN ring_carrier l /\
    h d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l ((h:A->B) d) n = ring_mul l (h c) (h e)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:A`; `n:num`] (MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (ring_pow l (f:B) n) (ring_inv l x) IN w1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow l (f:B) n =
      ring_mul l (h (c:A)) (ring_mul l (h (e:A)) (ring_pow l b n))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) d`; `b:B`; `n:num`]
        RING_MUL_POW) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `x:B`; `y:B`; `u:B`; `(h:A->B) c`;
      `ring_mul l ((h:A->B) e) (ring_pow l b n)`;
      `ring_inv l (x:B)`; `ring_inv l (u:B)`] mg_node_glue_quot) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; FIELD_MUL_RINV];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> ring_inv l (x:B) IN P` ASSUME_TAC
  THENL
   [SUBGOAL_THEN
     `ring_inv l (x:B) =
      ring_mul l (ring_mul l y (h (ring_inv k (c:A)))) (ring_inv l u)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_mul l ((h:A->B) c) (h (ring_inv k c)) = ring_1 l`
      ASSUME_TAC THENL
       [MP_TAC(SPECL [`c:A`; `ring_inv k (c:A)`]
         (MATCH_MP RING_HOMOMORPHISM_MUL
           (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
        ALL_TAC] THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN
      MP_TAC(ISPECL
       [`l:B ring`; `x:B`; `y:B`; `u:B`; `(h:A->B) c`;
        `(h:A->B) (ring_inv k c)`; `ring_inv l (u:B)`]
       mg_node_glue_inv) THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_RINV];
      ALL_TAC] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL (mg_node_glue_tube @ [`f:B`; `x:B`; `n:num`])
    CURVE_NODE_TUBE_QUOTIENT_NONUNIT_SND) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Zeros on the tube, and the ideal of the vanishing second residues         *)
(* ------------------------------------------------------------------------- *)

(* A function regular on the tube with nonzero residues whose residue orders *)
(* at x1 and x2 have a positive sum has a zero on S.                         *)
let CURVE_NODE_TUBE_ZERO_EXISTS = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
     ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2) /\
     &0 < curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f)
     ==> ?P. P IN S /\ curve_eval (k,l) h P f = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `~(f:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((r1:B->C) (ring_0 l) = ring_0 fb1)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?P:B->bool. P IN S /\ ~(curve_ord l P (f:B) = &0)` MP_TAC
  THENL
   [MATCH_MP_TAC(MESON[]
     `((!P:B->bool. P IN S ==> curve_ord l P (f:B) = &0) ==> F)
      ==> ?P. P IN S /\ ~(curve_ord l P f = &0)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL (mg_node_glue_tube @ [`f:B`])
      CURVE_NODE_TUBE_SUM_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC
     `&0 < curve_ord fb1 x1 ((r1:B->C) f) +
           curve_ord fb2 x2 ((r2:B->D) f)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P0:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P0 /\ curve_place_degree (k,l) h P0 = 1 /\
    (f:B) IN P0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P0:B->bool`; `f:B`]
    CURVE_EVAL_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P0:B->bool`; `f:B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(curve_ord l P0 (f:B) = &0)` THEN INT_ARITH_TAC);;

(* The two sets of the next lemmas, for the terms of their proofs: nn the    *)
(* functions regular on the tube, nu those whose second residue is 0 or      *)
(* vanishes at x2.                                                           *)
let mg_node_glue_sets =
  vsubst
   [`{f:B | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)}`,`nn:B->bool`;
    `{f:B | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
            ((r2:B->D) f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f))}`,
    `nu:B->bool`];;

(* The functions regular on a tube whose second residue is 0 or vanishes at  *)
(* x2 form a prime ideal of the ring of the functions regular on the tube.   *)
let CURVE_NODE_TUBE_NONUNIT_SND_PRIME_IDEAL = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S
     ==> prime_ideal
          (subring_generated l
            {f | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)})
          {f | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
               (r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f))}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_TUBE_NONUNIT_SND_CLAUSES) THEN
  INTRO_TAC "uadd umul uprime uone" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_REGULAR_SUBRING) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[subring_of; SUBSET; IN_ELIM_THM] o
    MATCH_MP CURVE_NODE_TUBE_REGULAR_SUBRING) THEN
  INTRO_TAC "(ncar nz no nneg nadd nmul) nconst" THEN
  SUBGOAL_THEN `(r2:B->D) (ring_0 l) = ring_0 fb2` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
      REGULAR_PROLONGATION_RESIDUE_OPS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[prime_ideal; proper_ideal; ring_ideal; PSUBSET;
               CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `f:B` THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
     [USE_THEN "ncar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    mg_node_glue_inst "nneg" [`f:B`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    mg_node_glue_inst "uadd" [`ring_0 l:B`; `f:B`] THEN
    SUBGOAL_THEN `ring_sub l (ring_0 l) (f:B) = ring_neg l f` SUBST1_TAC
    THENL
     [MATCH_MP_TAC RING_SUB_LZERO THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`f:B`; `e:B`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    mg_node_glue_inst "nadd" [`f:B`; `e:B`] THEN
    mg_node_glue_inst "uadd" [`f:B`; `e:B`] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B`; `e:B`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    mg_node_glue_inst "nmul" [`f:B`; `e:B`] THEN
    mg_node_glue_inst "umul" [`f:B`; `e:B`] THEN SIMP_TAC[];
    SIMP_TAC[];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:B`) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B`; `e:B`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    mg_node_glue_inst "uprime" [`f:B`; `e:B`] THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The first residues of the functions with vanishing second residue         *)
(* ------------------------------------------------------------------------- *)

(* Under the kernel inclusion (first residue 0 implies second residue 0 or   *)
(* vanishing at x2): the first residues of the functions regular on the tube *)
(* form a subring of fb1 that holds the constants s1 a; the first residue of *)
(* a function regular on the tube is a first residue of a function with      *)
(* vanishing second residue exactly when its own second residue vanishes;    *)
(* and these residues form a prime ideal of the ring of all first residues   *)
(* (the image of a prime ideal that holds the kernel of r1).                 *)
let CURVE_NODE_TUBE_FST_RESIDUES_PRIME_IDEAL = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     (!f. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
          r1 f = ring_0 fb1
          ==> r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f))
     ==> IMAGE r1 {f | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)}
         subring_of fb1 /\
         (!a. a IN v
              ==> s1 a IN
                  IMAGE r1 {f | f IN w1 /\ f IN w2 /\
                                (!P. P IN S ==> f IN P)}) /\
         (!f. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)
              ==> (r1 f IN
                   IMAGE r1 {f | f IN w1 /\ f IN w2 /\
                                 (!P. P IN S ==> f IN P) /\
                                 (r2 f = ring_0 fb2 \/
                                  &0 < curve_ord fb2 x2 (r2 f))} <=>
                   r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f))) /\
         prime_ideal
          (subring_generated fb1
            (IMAGE r1 {f | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)}))
          (IMAGE r1 {f | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
                         (r2 f = ring_0 fb2 \/
                          &0 < curve_ord fb2 x2 (r2 f))})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  FIRST_ASSUM(LABEL_TAC "uadd" o CONJUNCT1 o
    MATCH_MP CURVE_NODE_TUBE_NONUNIT_SND_CLAUSES) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP CURVE_NODE_TUBE_NONUNIT_SND_PRIME_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_REGULAR_SUBRING) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[subring_of; SUBSET; IN_ELIM_THM] o
    MATCH_MP CURVE_NODE_TUBE_REGULAR_SUBRING) THEN
  INTRO_TAC "(ncar nz no nneg nadd nmul) nconst" THEN
  SUBGOAL_THEN
   `!x y:B. x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
            y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P)
            ==> ring_sub l x y IN w1 /\ ring_sub l x y IN w2 /\
                (!P. P IN S ==> ring_sub l x y IN P)`
  (LABEL_TAC "nsub") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    USE_THEN "nadd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "nneg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "ws wc rz ro rops; mw rc hc" THEN
  SUBGOAL_THEN (mg_node_glue_sets
   `!f:B. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)
          ==> ((r1:B->C) f IN IMAGE r1 (nu:B->bool) <=>
               (r2:B->D) f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f))`)
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `e:B` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
      mg_node_glue_inst "nsub" [`f:B`; `e:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(r1:B->C) (ring_sub l f e) = ring_0 fb1` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB_REFL]; ALL_TAC] THEN
      mg_node_glue_inst "ker" [`ring_sub l (f:B) e`] THEN DISCH_TAC THEN
      mg_node_glue_inst "uadd" [`ring_sub l (f:B) e`; `e:B`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN `ring_add l (ring_sub l f e) e = (f:B)` SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                    ==> ring_add r (ring_sub r a b) b = a`) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[]];
      DISCH_TAC THEN EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mg_node_glue_sets
   `ring_homomorphism(subring_generated l (nn:B->bool),fb1) (r1:B->C)`)
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_homomorphism(subring_generated l w1,fb1) (r1:B->C)`
    MP_TAC THENL
     [UNDISCH_TAC
       `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1) (w1,r1)` THEN
      SIMP_TAC[regular_prolongation];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mg_node_glue_sets
   `IMAGE (r1:B->C) (nn:B->bool) subring_of fb1`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC (mg_node_glue_sets `subring_generated (l:B ring) nn`) THEN
    ASM_SIMP_TAC[SUBRING_OF_SUBRING_GENERATED; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN (mg_node_glue_sets
   `ring_epimorphism(subring_generated l (nn:B->bool),
                     subring_generated fb1 (IMAGE (r1:B->C) nn)) r1`)
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_epimorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET_REFL];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mg_node_glue_sets
   `ring_ideal (subring_generated fb1 (IMAGE (r1:B->C) (nn:B->bool)))
               (IMAGE r1 (nu:B->bool))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC (mg_node_glue_sets `subring_generated (l:B ring) nn`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
    SIMP_TAC[proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN (mg_node_glue_sets
   `{x | x IN ring_carrier (subring_generated l (nn:B->bool)) /\
         (r1:B->C) x IN IMAGE r1 (nu:B->bool)} = nu`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `f:B` THEN
    USE_THEN "key" (MP_TAC o SPEC `f:B`) THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `(h:A->B) a` THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL (map mg_node_glue_sets
     [`subring_generated (l:B ring) nn`;
      `subring_generated (fb1:C ring) (IMAGE (r1:B->C) nn)`;
      `r1:B->C`; `nu:B->bool`; `IMAGE (r1:B->C) nu`])
     PRIME_IDEAL_CORRESPONDENCE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The general theorem: a tube with the kernel inclusion and separation is   *)
(* glued                                                                     *)
(* ------------------------------------------------------------------------- *)

(* Hypotheses: fb1 is finite over its constants s1(v) and t; (K) the kernel  *)
(* inclusion; (Z) a function regular on the tube with first residue 0 and    *)
(* second residue not 0; (S) for every place P0 of S, x1 is the only place   *)
(* of fb1 over s1(v) that holds the first residues of the functions regular  *)
(* on the tube and at which the first residue is a nonunit whenever the      *)
(* value at P0 is a nonunit of v. Then a function regular on the tube whose  *)
(* second residue is 0 or vanishes at x2 has first residue 0 or vanishing at *)
(* x1. Proof: let e be against it; adding the function of (Z) the second     *)
(* residue of e is not 0; e has a zero P0 on S; every function regular on    *)
(* the tube with a nonunit value at P0 has vanishing second residue; a place *)
(* x' lies over the prime ideal of the first residues of such functions; by  *)
(* (S) it is x1, and the first residue of e is a nonunit of it.              *)
let CURVE_NODE_TUBE_GLUED = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S t.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     t IN ring_carrier fb1 /\
     finite_extension (subfield_generated fb1 (t INSERT IMAGE s1 v),fb1) I /\
     (!f. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
          r1 f = ring_0 fb1
          ==> r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)) /\
     (?y. y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
          r1 y = ring_0 fb1 /\ ~(r2 y = ring_0 fb2)) /\
     (!P0 x'.
          P0 IN S /\
          curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x' /\
          (!f. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)
               ==> r1 f IN x') /\
          (!f. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
               (curve_eval (k,l) h P0 f = ring_0 k \/
                ~(ring_inv k (curve_eval (k,l) h P0 f) IN v))
               ==> r1 f = ring_0 fb1 \/ ~(ring_inv fb1 (r1 f) IN x'))
          ==> x' = x1)
     ==> !f. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
             (r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f))
             ==> r1 f = ring_0 fb1 \/ &0 < curve_ord fb1 x1 (r1 f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ker") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y:B` (MAP_EVERY ASSUME_TAC o CONJUNCTS))
   (LABEL_TAC "sep")) THEN
  X_GEN_TAC `e:B` THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `(r1:B->C) e = ring_0 fb1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_NODE_TUBE_NONUNIT_SND_CLAUSES) THEN
  INTRO_TAC "uadd umul uprime uone" THEN
  MP_TAC(ISPECL mg_node_glue_tube
    CURVE_NODE_TUBE_FST_RESIDUES_PRIME_IDEAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  INTRO_TAC "dsub dconst key dprime" THEN
  MP_TAC(ISPECL mg_node_glue_place1 CURVE_PLACE_POS_ORD_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "p1sub" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `?e':B. e' IN w1 /\ e' IN w2 /\ (!P. P IN S ==> e' IN P) /\
           (r1:B->C) e' = r1 e /\ ~((r2:B->D) e' = ring_0 fb2) /\
           &0 < curve_ord fb2 x2 (r2 e')`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(r2:B->D) e = ring_0 fb2` THENL
     [EXISTS_TAC `ring_add l (e:B) y` THEN
      mg_node_glue_inst "ker" [`y:B`] THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD; RING_ADD_RZERO; RING_ADD_LZERO];
      EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(r2:B->D) e = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 e)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL (mg_node_glue_tube @ [`e':B`])
    CURVE_NODE_TUBE_ZERO_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL (mg_node_glue_tube @ [`e:B`]) CURVE_NODE_TUBE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `&0 < curve_ord fb2 x2 ((r2:B->D) e')` THEN INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!f:B. f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
          (curve_eval (k,l) (h:A->B) P0 f = ring_0 k \/
           ~(ring_inv k (curve_eval (k,l) h P0 f) IN v))
          ==> (r2:B->D) f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)`
  (LABEL_TAC "val") THENL
   [X_GEN_TAC `f:B` THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    MP_TAC(ISPECL (mg_node_glue_tube @ [`f:B`; `P0:B->bool`])
      CURVE_NODE_TUBE_NONUNIT_VALUE_RESIDUES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ACCEPT_TAC) THEN
    SUBGOAL_THEN
     `ring_add l (f:B) e' IN w1 /\ ring_add l f e' IN w2 /\
      (!P. P IN S ==> ring_add l f e' IN P)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
    MP_TAC(ISPECL (mg_node_glue_tube @ [`ring_add l (f:B) e'`; `P0:B->bool`])
      CURVE_NODE_TUBE_NONUNIT_VALUE_RESIDUES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `curve_eval (k,l) (h:A->B) P0 (ring_add l f e') =
        curve_eval (k,l) h P0 f`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_ADD_RZERO; CURVE_EVAL_IN_CARRIER];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(r1:B->C) (ring_add l f e') IN ring_carrier fb1 /\
      r1 f IN ring_carrier fb1 /\ r1 e IN ring_carrier fb1 /\
      (f:B) IN ring_carrier l /\ e' IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [SUBGOAL_THEN
       `ring_sub fb1 ((r1:B->C) (ring_add l f e')) (r1 f) = r1 e`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                    ==> ring_sub r (ring_add r a b) a = b`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      mg_node_glue_inst "p1sub"
       [`(r1:B->C) (ring_add l f e')`; `(r1:B->C) f`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) e) <= &0` THEN
      REWRITE_TAC[GSYM INT_NOT_LT] THEN CONV_TAC TAUT;
      mg_node_glue_inst "uadd" [`ring_add l (f:B) e'`; `e':B`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN `ring_sub l (ring_add l (f:B) e') e' = f` SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                    ==> ring_sub r (ring_add r a b) b = a`) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL mg_node_glue_place1 CURVE_PLACE_IMP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL (map mg_node_glue_sets
   [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`; `fb1:C ring`;
    `I:C->C`; `t:C`; `IMAGE (r1:B->C) nn`; `IMAGE (r1:B->C) nu`])
   CURVE_PLACE_OVER_PRIME_IDEAL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I; I_THM] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN USE_THEN "dconst" ACCEPT_TAC;
      EXISTS_TAC `(r1:B->C) e'` THEN
      mg_node_glue_inst "key" [`e':B`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xp")))) THEN
  SUBGOAL_THEN `x':C->bool = x1` SUBST_ALL_TAC THENL
   [USE_THEN "sep" MATCH_MP_TAC THEN EXISTS_TAC `P0:B->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
      UNDISCH_TAC (mg_node_glue_sets
        `IMAGE (r1:B->C) nn SUBSET (x':C->bool)`) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B` THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      mg_node_glue_inst "val" [`f:B`] THEN DISCH_TAC THEN
      mg_node_glue_inst "key" [`f:B`] THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      USE_THEN "xp" (MP_TAC o SPEC `(r1:B->C) f`) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `f:B` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`fb1:C ring`; `x':C->bool`; `(r1:B->C) f`]
        VALUATION_SUBRING_UNIT_INV_EQ) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL
         [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
          `fb1:C ring`; `I:C->C`; `x':C->bool`] CURVE_PLACE_IMP) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT]];
    ALL_TAC] THEN
  mg_node_glue_inst "key" [`e':B`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  USE_THEN "xp" (MP_TAC o SPEC `(r1:B->C) e`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `e:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`fb1:C ring`; `x1:C->bool`; `(r1:B->C) e`]
    VALUATION_SUBRING_UNIT_INV_EQ) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL mg_node_glue_place1 CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL (mg_node_glue_place1 @ [`(r1:B->C) e`])
    CURVE_PLACE_NONUNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) e) <= &0` THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_node_glue_saved_interface;;
type_invention_error := mg_node_glue_saved_tie;;
