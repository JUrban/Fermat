(* ========================================================================= *)
(* The annulus pair of a node from the sum formula of the orders.            *)
(*                                                                           *)
(* Let l be the function field of a curve over an algebraically closed field *)
(* k (constants h), v a valuation subring of k, (w1,r1) and (w2,r2) two      *)
(* regular prolongations of v to l with residue fields fb1, fb2, and x1, x2  *)
(* rational places of the residue fields. A set S of rational places of l is *)
(* THE TUBE OF A NODE between the two prolongations at x1, x2                *)
(* (curve_node_tube) when the functions integral for both prolongations and  *)
(* regular on S have values in v on S, and THE SUM FORMULA holds: for f in   *)
(* w1 and w2 with both residues nonzero,                                     *)
(*     sum over S of ord_P f  =  ord_x1 (r1 f) + ord_x2 (r2 f).              *)
(* For node coordinates x, y, u in the tube (x y = h(pw)^e0 u, u a unit, r1  *)
(* x = 0, r2 y = 0, the other two residues of order 1), FLT/                 *)
(* curvenodeannulus.ml proves that (S,y,pw^e0) and (S,x / u,pw^e0) are       *)
(* annuli attached to the two prolongations, from three further hypotheses:  *)
(* the residues of the functions regular on S are regular at x1, x2; a local *)
(* subring n0 with x, y, u; and S = the places that hold n0 and at which the *)
(* nonunits of n0 have nonunit values. This file derives all three from the  *)
(* sum formula:                                                              *)
(*   CURVE_NODE_TUBE_REGULAR       the regularity of the residues;           *)
(*   curve_node_ring               the functions with one residue class on   *)
(*                                 S: a local ring (CURVE_NODE_RING_LOCAL)   *)
(*                                 that cuts out S (CURVE_NODE_RING_PLACES,  *)
(*                                 by a function with one pole);             *)
(*   CURVE_NODE_TUBE_ANNULUS_PAIR  the annulus pair with its attachments.    *)
(* The proofs count zeros: a function g regular on S whose two residues have *)
(* orders 0 at x1, x2 has no zero on S; so the value of g at a place of S is *)
(* a residue value, a function with unit values has unit residues, and a     *)
(* pole of a residue would give a negative sum. No completion is used.       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_node_annulus_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvenodeannulus.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvelinsys.ml";;
type_invention_error := false;;
needs "FLT/curveweil.ml";;
type_invention_error := false;;
needs "FLT/curveholomorphy.ml";;
type_invention_error := true;;

let mg_node_annulus_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The two notions                                                           *)
(* ------------------------------------------------------------------------- *)

(* The tube of a node: S is a set of rational places of l between two        *)
(* regular prolongations of v at the places x1, x2 of their residue fields;  *)
(* the functions integral for both and regular on S have values in v on S;   *)
(* the orders over S of a function with nonzero residues sum to the orders   *)
(* of its residues at x1 and x2.                                             *)
let curve_node_tube = new_definition
 `curve_node_tube (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                  (fb1:C ring,s1:A->C) (w1:B->bool,r1:B->C)
                  (fb2:D ring,s2:A->D) (w2:B->bool,r2:B->D)
                  (x1:C->bool,x2:D->bool) (S:(B->bool)->bool) <=>
  field_extension (k,l) h /\ valuation_subring k v /\
  regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
  regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
  curve_place (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 /\
  curve_place (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 /\
  (!P. P IN S
       ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1) /\
  (!f P. f IN w1 /\ f IN w2 /\ (!Q. Q IN S ==> f IN Q) /\ P IN S
         ==> curve_eval (k,l) h P f IN v) /\
  (!f. f IN w1 /\ f IN w2 /\
       ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2)
       ==> FINITE {P | P IN S /\ ~(curve_ord l P f = &0)} /\
           isum {P | P IN S /\ ~(curve_ord l P f = &0)}
                (\P. curve_ord l P f) =
           curve_ord fb1 x1 (r1 f) + curve_ord fb2 x2 (r2 f))`;;

(* The node ring of a tube: the functions integral for both prolongations    *)
(* and regular on S whose values on S lie in one residue class of v.         *)
let curve_node_ring = new_definition
 `curve_node_ring (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                  (w1:B->bool,w2:B->bool) (S:(B->bool)->bool) =
  {f | f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
       ?a. a IN v /\
           !P. P IN S
               ==> ring_sub k (curve_eval (k,l) h P f) a = ring_0 k \/
                   ~(ring_inv k (ring_sub k (curve_eval (k,l) h P f) a)
                     IN v)}`;;

(* ------------------------------------------------------------------------- *)
(* One valuation ring: sums and products of units and nonunits               *)
(* ------------------------------------------------------------------------- *)

(* The nonunits of a valuation subring v are closed under sums, differences  *)
(* and multiples by v; a unit plus or minus a nonunit is a unit.             *)
let VALUATION_SUBRING_NONUNIT_CLAUSES = prove
 (`!(k:A ring) v.
     valuation_subring k v
     ==> (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
                b IN v /\ (b = ring_0 k \/ ~(ring_inv k b IN v))
                ==> (ring_add k a b = ring_0 k \/
                     ~(ring_inv k (ring_add k a b) IN v)) /\
                    (ring_sub k a b = ring_0 k \/
                     ~(ring_inv k (ring_sub k a b) IN v))) /\
         (!a b. a IN v /\ b IN v /\ (b = ring_0 k \/ ~(ring_inv k b IN v))
                ==> ring_mul k a b = ring_0 k \/
                    ~(ring_inv k (ring_mul k a b) IN v)) /\
         (!a b. a IN v /\ ~(a = ring_0 k) /\ ring_inv k a IN v /\
                b IN v /\ (b = ring_0 k \/ ~(ring_inv k b IN v))
                ==> ~(ring_add k a b = ring_0 k) /\
                    ring_inv k (ring_add k a b) IN v /\
                    ~(ring_sub k a b = ring_0 k) /\
                    ring_inv k (ring_sub k a b) IN v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`;
    `{x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))}`]
   VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  INTRO_TAC "sub msub z0 n1 addsub mulc unitc outc" THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` (LABEL_TAC "car") THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add k (a:A) b IN v /\ ring_sub k a b IN v`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_add k (a:A) b = ring_0 k \/
        ~(ring_inv k (ring_add k a b) IN v)) /\
      ~(ring_sub k a b = ring_0 k \/
        ~(ring_inv k (ring_sub k a b) IN v))`
    MP_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [REMOVE_THEN "addsub"
       (MP_TAC o SPECL [`ring_add k (a:A) b`; `b:A`]) THEN
      ASM_SIMP_TAC[RING_RULE `ring_sub r (ring_add r y z) z = y:A`];
      REMOVE_THEN "addsub"
       (MP_TAC o SPECL [`ring_sub k (a:A) b`; `b:A`]) THEN
      ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r y z) z = y:A`]]]);;

(* ------------------------------------------------------------------------- *)
(* One regular prolongation                                                  *)
(* ------------------------------------------------------------------------- *)

(* The residue map r of a regular prolongation is a ring homomorphism of the *)
(* integers w into the residue field with the nonunits of w as its kernel.   *)
let REGULAR_PROLONGATION_RESIDUE_HOM = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
     regular_prolongation (k,l) h v (fb,s) (w,r)
     ==> w subring_of l /\
         (!f. f IN w ==> f IN ring_carrier l /\ r f IN ring_carrier fb) /\
         r(ring_0 l) = ring_0 fb /\ r(ring_1 l) = ring_1 fb /\
         (!f g. f IN w /\ g IN w
                ==> r(ring_add l f g) = ring_add fb (r f) (r g) /\
                    r(ring_sub l f g) = ring_sub fb (r f) (r g) /\
                    r(ring_mul l f g) = ring_mul fb (r f) (r g)) /\
         (!f. f IN w
              ==> (r f = ring_0 fb <=>
                   f = ring_0 l \/ ~(ring_inv l f IN w)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ring_sub] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NEG] THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ASM SET_TAC[]]);;

(* The same without the kernel (kept apart: as an assumption the kernel      *)
(* clause rewrites every equation r f = 0).                                  *)
let REGULAR_PROLONGATION_RESIDUE_OPS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r.
     regular_prolongation (k,l) h v (fb,s) (w,r)
     ==> w subring_of l /\
         (!f. f IN w ==> f IN ring_carrier l /\ r f IN ring_carrier fb) /\
         r(ring_0 l) = ring_0 fb /\ r(ring_1 l) = ring_1 fb /\
         (!f g. f IN w /\ g IN w
                ==> r(ring_add l f g) = ring_add fb (r f) (r g) /\
                    r(ring_sub l f g) = ring_sub fb (r f) (r g) /\
                    r(ring_mul l f g) = ring_mul fb (r f) (r g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP REGULAR_PROLONGATION_RESIDUE_HOM) THEN
  SIMP_TAC[]);;

(* A unit a of v gives a nonzero constant s a of the residue field, of order *)
(* 0 at every place x of the residue field over the image of v.              *)
let REGULAR_PROLONGATION_UNIT_CONST = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x a.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
     a IN v /\ ~(a = ring_0 k) /\ ring_inv k a IN v
     ==> h a IN w /\ r(h a) = s a /\ s a IN ring_carrier fb /\
         ~(s a = ring_0 fb) /\ curve_ord fb x (s a) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "mw rc hc; sc sone sops sker" THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (s:A->C) a IN ring_carrier fb /\
                s (ring_inv k a) IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((s:A->C) a = ring_0 fb)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!c:C. c IN IMAGE (s:A->C) v ==> c IN x` (LABEL_TAC "cx")
  THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:C` o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [curve_place]) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`;
                 `fb:C ring`; `I:C->C`; `x:C->bool`; `(s:A->C) a`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_inv fb ((s:A->C) a) = s (ring_inv k a)` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "sops" (MP_TAC o SPECL [`a:A`; `ring_inv k (a:A)`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV];
    CONJ_TAC THEN USE_THEN "cx" MATCH_MP_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* For f in w and a unit a of v, the residue of f - h a is r f - s a: if r f *)
(* is 0 or has positive order at x, it is nonzero of order 0 at x; if r f    *)
(* has negative order at x, it is nonzero of the same order.                 *)
let REGULAR_PROLONGATION_SUB_UNIT_CONST = prove
 (`!k l (h:A->B) v (fb:C ring) s w r x a f.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
     a IN v /\ ~(a = ring_0 k) /\ ring_inv k a IN v /\ f IN w
     ==> ring_sub l f (h a) IN w /\
         r(ring_sub l f (h a)) = ring_sub fb (r f) (s a) /\
         ((r f = ring_0 fb \/ &0 < curve_ord fb x (r f))
          ==> ~(ring_sub fb (r f) (s a) = ring_0 fb) /\
              curve_ord fb x (ring_sub fb (r f) (s a)) = &0) /\
         (~(r f = ring_0 fb) /\ curve_ord fb x (r f) < &0
          ==> ~(ring_sub fb (r f) (s a) = ring_0 fb) /\
              curve_ord fb x (ring_sub fb (r f) (s a)) =
              curve_ord fb x (r f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `x:C->bool`; `a:A`]
    REGULAR_PROLONGATION_UNIT_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_HOM) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "ws wc rz ro rops rker" THEN
  SUBGOAL_THEN `(r:B->C) f IN ring_carrier fb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = (s:A->C) a` THEN ABBREV_TAC `g = (r:B->C) f` THEN
  SUBGOAL_THEN
   `ring_neg fb (c:C) IN ring_carrier fb /\
    ~(ring_neg fb c = ring_0 fb) /\ curve_ord fb x (ring_neg fb c) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
    MP_TAC(ISPECL [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`;
                   `fb:C ring`; `I:C->C`; `x:C->bool`; `c:C`]
      CURVE_ORD_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub fb (g:C) c = ring_0 fb ==> curve_ord fb x g = &0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `g:C = ring_0 fb` THENL
     [ASM_SIMP_TAC[RING_SUB_LZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord fb x (g:C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[INT_LT_REFL]; ALL_TAC] THEN
    REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`;
                   `fb:C ring`; `I:C->C`; `x:C->bool`;
                   `ring_neg fb (c:C)`; `g:C`] CURVE_ORD_ADD_STRICT) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[INT_LT_REFL]; ALL_TAC] THEN
    REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`subfield_generated (fb:C ring) (IMAGE (s:A->C) v)`;
                   `fb:C ring`; `I:C->C`; `x:C->bool`;
                   `g:C`; `ring_neg fb (c:C)`] CURVE_ORD_ADD_STRICT) THEN
    ASM_REWRITE_TAC[]]);;

(* Two regular prolongations: a nonzero function has a constant multiple     *)
(* that is integral for both (scale it into the units of each; one of the    *)
(* two constants divides the other in v).                                    *)
let REGULAR_PROLONGATION_PAIR_SCALING =
  let lemma = prove
   (`!k l (h:A->B) v (fb:C ring) s w r c d t.
       field_extension (k,l) h /\ valuation_subring k v /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       c IN ring_carrier k /\ ~(c = ring_0 k) /\ d IN ring_carrier k /\
       t IN ring_carrier l /\ ring_mul l (h c) t IN w /\
       ring_mul k d (ring_inv k c) IN v
       ==> ring_mul l (h d) t IN w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (l:B ring) /\
      ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN ring_carrier k ==> (h:A->B) z IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
      REGULAR_PROLONGATION_MUL_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) d) t =
      ring_mul l (h (ring_mul k d (ring_inv k c))) (ring_mul l (h c) t)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `d:A = ring_mul k (ring_mul k d (ring_inv k c)) c`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
      THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                     RING_MUL_RID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
        RING_MUL; RING_INV; GSYM RING_MUL_ASSOC] THEN
      SUBGOAL_THEN
       `(h:A->B) d IN ring_carrier l /\ h c IN ring_carrier l /\
        h (ring_inv k c) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL];
      ASM_SIMP_TAC[]]) in
  prove
   (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 t.
       field_extension (k,l) h /\ valuation_subring k v /\
       regular_prolongation (k,l) h v (fb1,s1) (w1,r1) /\
       regular_prolongation (k,l) h v (fb2,s2) (w2,r2) /\
       t IN ring_carrier l /\ ~(t = ring_0 l)
       ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
               ring_mul l (h c) t IN w1 /\ ring_mul l (h c) t IN w2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ ring_homomorphism(k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) (ring_0 k)) t = ring_0 l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MUL_LZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
      REGULAR_PROLONGATION_RESIDUE_HOM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
      REGULAR_PROLONGATION_RESIDUE_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
    DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
    MP_TAC(SPEC `t:B` (last(CONJUNCTS(GEN_REWRITE_RULE I
     [regular_prolongation] (ASSUME
       `regular_prolongation (k,l) (h:A->B) v (fb2:D ring,s2) (w2,r2)`)))))
    THEN
    MP_TAC(SPEC `t:B` (last(CONJUNCTS(GEN_REWRITE_RULE I
     [regular_prolongation] (ASSUME
       `regular_prolongation (k,l) (h:A->B) v (fb1:C ring,s1) (w1,r1)`)))))
    THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(c1:A = ring_0 k) /\ ~(c2:A = ring_0 k)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_mul k (c1:A) (ring_inv k c2)` o
      last o CONJUNCTS o GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0] THEN
    STRIP_TAC THENL
     [EXISTS_TAC `c1:A` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`;
                     `c2:A`; `c1:A`; `t:B`] lemma) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `c2:A` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`;
                     `c1:A`; `c2:A`; `t:B`] lemma) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC
       `ring_inv k (ring_mul k (c1:A) (ring_inv k c2)) IN v` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b ia ib:A.
          a IN ring_carrier r /\ b IN ring_carrier r /\
          ia IN ring_carrier r /\ ib IN ring_carrier r /\
          ring_mul r a ia = ring_1 r /\ ring_mul r b ib = ring_1 r
          ==> ring_mul r (ring_mul r a ib) (ring_mul r b ia) = ring_1 r`)
      THEN ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* A place of degree 1: a nonzero value means order 0                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_NONZERO_ORD = prove
 (`!k l (h:A->B) w f.
     field_extension (k,l) h /\ curve_place (k,l) h w /\
     curve_place_degree (k,l) h w = 1 /\ f IN w /\
     ~(curve_eval (k,l) h w f = ring_0 k)
     ==> ~(f = ring_0 l) /\ curve_ord l w f = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(f:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(curve_eval (k,l) (h:A->B) w (ring_0 l) = ring_0 k)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_0 k:A`] CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    SUBGOAL_THEN `(h:A->B) (ring_0 k) = ring_0 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism; RING_HOMOMORPHISM_0];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_EVAL_EQ_0) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The tube of a node: first facts                                           *)
(* ------------------------------------------------------------------------- *)

(* An assumption that mentions the constant with the given name.             *)
let mg_node_has (s:string) (th:thm) =
  exists (fun c -> fst(dest_const c) = s) (find_terms is_const (concl th));;

(* The notion is symmetric in the two prolongations.                         *)
let CURVE_NODE_TUBE_SYM = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S
     ==> curve_node_tube (k,l) h v (fb2,s2) (w2,r2) (fb1,s1) (w1,r1)
           (x2,x1) S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_node_tube] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B` o check (mg_node_has "isum")) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC INT_ADD_SYM]);;

(* The rings and the evaluation maps of a tube: the constants of v are       *)
(* integral for both prolongations; a place of S is a subring that holds the *)
(* constants, with the evaluation a ring homomorphism on it.                 *)
let CURVE_NODE_TUBE_FACTS = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S
     ==> field k /\ field l /\ ring_homomorphism(k,l) h /\ v subring_of k /\
         w1 subring_of l /\ w2 subring_of l /\
         (!c. c IN v ==> c IN ring_carrier k /\ h c IN w1 /\ h c IN w2) /\
         (!P. P IN S
              ==> P subring_of l /\
                  (!c. c IN ring_carrier k
                       ==> h c IN P /\ curve_eval (k,l) h P (h c) = c)) /\
         (!P f g. P IN S /\ f IN P /\ g IN P
                  ==> curve_eval (k,l) h P (ring_add l f g) =
                      ring_add k (curve_eval (k,l) h P f)
                                 (curve_eval (k,l) h P g) /\
                      curve_eval (k,l) h P (ring_sub l f g) =
                      ring_sub k (curve_eval (k,l) h P f)
                                 (curve_eval (k,l) h P g) /\
                      curve_eval (k,l) h P (ring_mul l f g) =
                      ring_mul k (curve_eval (k,l) h P f)
                                 (curve_eval (k,l) h P g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_node_tube] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\
    ring_homomorphism(k,l) (h:A->B) /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_MUL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_HOM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[CURVE_EVAL_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:B->bool`; `f:B`; `g:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL] THEN
  SUBGOAL_THEN `(f:B) IN ring_carrier l /\ g IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (f:B) g =
    ring_add l f (ring_mul l ((h:A->B) (ring_neg k (ring_1 k))) g)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_sub] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                 RING_1; RING_MUL_LNEG; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) (ring_neg k (ring_1 k)) IN P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_MUL; IN_SUBRING_MUL;
               CURVE_EVAL_CONST; RING_NEG; RING_1] THEN
  REWRITE_TAC[ring_sub] THEN AP_TERM_TAC THEN
  SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID; CURVE_EVAL_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The sum formula on the functions regular on the tube                      *)
(* ------------------------------------------------------------------------- *)

(* For g integral for both prolongations and regular on S, with both         *)
(* residues nonzero: the sum of the two residue orders is not negative; it   *)
(* is positive when g has a zero on S and 0 when g has none.                 *)
let CURVE_NODE_TUBE_SUM_BOUNDS = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S g.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     g IN w1 /\ g IN w2 /\ (!P. P IN S ==> g IN P) /\
     ~(r1 g = ring_0 fb1) /\ ~(r2 g = ring_0 fb2)
     ==> &0 <= curve_ord fb1 x1 (r1 g) + curve_ord fb2 x2 (r2 g) /\
         ((?P. P IN S /\ ~(curve_ord l P g = &0))
          ==> &1 <= curve_ord fb1 x1 (r1 g) + curve_ord fb2 x2 (r2 g)) /\
         ((!P. P IN S ==> curve_ord l P g = &0)
          ==> curve_ord fb1 x1 (r1 g) + curve_ord fb2 x2 (r2 g) = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_node_tube] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B` o check (mg_node_has "isum")) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> &0 <= curve_ord l P (g:B)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
    TRANS_TAC INT_LE_TRANS
     `isum {P0:B->bool} (\P. curve_ord l P (g:B))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ISUM_SING] THEN
      SUBGOAL_THEN `&0 <= curve_ord l P0 (g:B)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(curve_ord l P0 (g:B) = &0)` THEN INT_ARITH_TAC;
      MATCH_MP_TAC ISUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SING_SUBSET; IN_DIFF; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `{P:B->bool | P IN S /\ ~(curve_ord l P (g:B) = &0)} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[ISUM_CLAUSES]]]);;

(* For f regular on the tube and a in v, f - h a is regular on the tube, and *)
(* it has a zero at every place of S where f takes the value a.              *)
let CURVE_NODE_TUBE_SUB_CONST = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f a.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\ a IN v
     ==> ring_sub l f (h a) IN w1 /\ ring_sub l f (h a) IN w2 /\
         (!P. P IN S ==> ring_sub l f (h a) IN P) /\
         (!P. P IN S /\ curve_eval (k,l) h P f = a /\
              ~(ring_sub l f (h a) = ring_0 l)
              ==> ~(curve_ord l P (ring_sub l f (h a)) = &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!P:B->bool. P IN S ==> ring_sub l f ((h:A->B) a) IN P`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_SUB] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_sub l f ((h:A->B) a)`] CURVE_EVAL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB_REFL] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Regularity of the residues                                                *)
(* ------------------------------------------------------------------------- *)

(* A nonzero first residue of a function regular on the tube has no pole at  *)
(* x1: else f, or f - 1 when the second residue of f is 0 or vanishes at x2, *)
(* would be regular on S with a negative sum of residue orders.              *)
let CURVE_NODE_TUBE_REGULAR_FST = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
     ~(r1 f = ring_0 fb1)
     ==> &0 <= curve_ord fb1 x1 (r1 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  ASM_CASES_TAC
   `(r2:B->D) f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)`
  THENL
   [ALL_TAC;
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DE_MORGAN_THM]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `f:B`] CURVE_NODE_TUBE_SUM_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) f) < &0` THEN
    UNDISCH_TAC `~(&0 < curve_ord fb2 x2 ((r2:B->D) f))` THEN
    INT_ARITH_TAC] THEN
  SUBGOAL_THEN
   `ring_1 k IN (v:A->bool) /\ ~(ring_1 k:A = ring_0 k) /\
    ring_inv k (ring_1 k:A) IN v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_INV_1] THEN
    ASM_SIMP_TAC[IN_SUBRING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb2:D ring`;
    `s2:A->D`; `w2:B->bool`; `r2:B->D`; `x2:D->bool`; `ring_1 k:A`; `f:B`]
   REGULAR_PROLONGATION_SUB_UNIT_CONST) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `x1:C->bool`; `ring_1 k:A`; `f:B`]
   REGULAR_PROLONGATION_SUB_UNIT_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `!P:B->bool. P IN S ==> ring_sub l f ((h:A->B) (ring_1 k)) IN P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_sub l f ((h:A->B) (ring_1 k))`]
   CURVE_NODE_TUBE_SUM_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) f) < &0` THEN
  INT_ARITH_TAC);;

(* REGULARITY: the nonzero residues of a function regular on the tube are    *)
(* regular at x1 and at x2.                                                  *)
let CURVE_NODE_TUBE_REGULAR = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P)
     ==> (~(r1 f = ring_0 fb1) ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
         (~(r2 f = ring_0 fb2) ==> &0 <= curve_ord fb2 x2 (r2 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `f:B`] CURVE_NODE_TUBE_REGULAR_FST) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb2:D ring`;
      `s2:A->D`; `w2:B->bool`; `r2:B->D`; `fb1:C ring`; `s1:A->C`;
      `w1:B->bool`; `r1:B->C`; `x2:D->bool`; `x1:C->bool`;
      `S:(B->bool)->bool`; `f:B`] CURVE_NODE_TUBE_REGULAR_FST) THEN
    ASM_SIMP_TAC[CURVE_NODE_TUBE_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* Values at the places of the tube                                          *)
(* ------------------------------------------------------------------------- *)

(* A function regular on the tube whose two residues are 0 or vanish at x1,  *)
(* x2 has nonunit values on S: if f took a unit value a at P, f - h a would  *)
(* have a zero at P and both residues of order 0.                            *)
let CURVE_NODE_TUBE_VALUE_NONUNIT = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f P.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!Q. Q IN S ==> f IN Q) /\
     (r1 f = ring_0 fb1 \/ &0 < curve_ord fb1 x1 (r1 f)) /\
     (r2 f = ring_0 fb2 \/ &0 < curve_ord fb2 x2 (r2 f)) /\ P IN S
     ==> curve_eval (k,l) h P f = ring_0 k \/
         ~(ring_inv k (curve_eval (k,l) h P f) IN v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) P f` THEN
  SUBGOAL_THEN `(a:A) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `a:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb2:D ring`;
    `s2:A->D`; `w2:B->bool`; `r2:B->D`; `x2:D->bool`; `a:A`; `f:B`]
   REGULAR_PROLONGATION_SUB_UNIT_CONST) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `x1:C->bool`; `a:A`; `f:B`]
   REGULAR_PROLONGATION_SUB_UNIT_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `f:B`; `a:A`] CURVE_NODE_TUBE_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `P:B->bool`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `r1:B->C`) THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_sub l f ((h:A->B) a)`]
   CURVE_NODE_TUBE_SUM_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && is_exists(lhand(concl th)))) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `P:B->bool` THEN ASM_REWRITE_TAC[]; INT_ARITH_TAC]);;

(* THE SMALLEST OBJECT: a tube with node coordinates is not empty (x + y has *)
(* residues of order 1 at x1 and at x2, so it has zeros on S).               *)
let CURVE_NODE_TUBE_NONEMPTY = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S x y.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
     y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1
     ==> ~(S = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  SUBGOAL_THEN `~((r1:B->C) y = ring_0 fb1) /\ ~((r2:B->D) x = ring_0 fb2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) y) = &1`;
      UNDISCH_TAC `curve_ord fb2 x2 ((r2:B->D) x) = &1`] THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_add l (x:B) y`]
   CURVE_NODE_TUBE_SUM_BOUNDS) THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; RING_ADD_LZERO; RING_ADD_RZERO] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[INT_ARITH `&1 + &1:int = &0 <=> F`;
              GSYM MEMBER_NOT_EMPTY] THEN
  MESON_TAC[]);;

(* The node coordinates have nonunit values on the tube.                     *)
let CURVE_NODE_TUBE_COORD_VALUES = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S x y.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
     y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1
     ==> !P. P IN S
             ==> curve_eval (k,l) h P x IN v /\
                 (curve_eval (k,l) h P x = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P x) IN v)) /\
                 curve_eval (k,l) h P y IN v /\
                 (curve_eval (k,l) h P y = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P y) IN v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `x:B`; `P:B->bool`]
     CURVE_NODE_TUBE_VALUE_NONUNIT) THEN
    ASM_REWRITE_TAC[INT_LT_01];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `y:B`; `P:B->bool`]
     CURVE_NODE_TUBE_VALUE_NONUNIT) THEN
    ASM_REWRITE_TAC[INT_LT_01]]);;

(* A function regular on the tube with no zero on S and both residues        *)
(* nonzero: the two residue orders sum to 0, and its orders on S are 0.      *)
let CURVE_NODE_TUBE_NO_ZERO = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S g.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     g IN w1 /\ g IN w2 /\ (!P. P IN S ==> g IN P) /\
     (!P. P IN S ==> ~(curve_eval (k,l) h P g = ring_0 k)) /\
     ~(r1 g = ring_0 fb1) /\ ~(r2 g = ring_0 fb2)
     ==> curve_ord fb1 x1 (r1 g) + curve_ord fb2 x2 (r2 g) = &0 /\
         (!P. P IN S ==> ~(g = ring_0 l) /\ curve_ord l P g = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  SUBGOAL_THEN
   `!P:B->bool. P IN S ==> ~(g:B = ring_0 l) /\ curve_ord l P g = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_EVAL_NONZERO_ORD THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `g:B`] CURVE_NODE_TUBE_SUM_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* A function with unit values on the tube plus one with nonunit values: if *)
(* both residues of the sum are nonzero, their orders sum to 0.              *)
let CURVE_NODE_TUBE_UNIT_ADD = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f e.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P f = ring_0 k) /\
              ring_inv k (curve_eval (k,l) h P f) IN v) /\
     e IN w1 /\ e IN w2 /\ (!P. P IN S ==> e IN P) /\
     (!P. P IN S
          ==> curve_eval (k,l) h P e = ring_0 k \/
              ~(ring_inv k (curve_eval (k,l) h P e) IN v)) /\
     ~(r1 (ring_add l f e) = ring_0 fb1) /\
     ~(r2 (ring_add l f e) = ring_0 fb2)
     ==> curve_ord fb1 x1 (r1 (ring_add l f e)) +
         curve_ord fb2 x2 (r2 (ring_add l f e)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_add l (f:B) e`] CURVE_NODE_TUBE_NO_ZERO) THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`curve_eval (k,l) (h:A->B) P f`; `curve_eval (k,l) (h:A->B) P e`] o
     last o CONJUNCTS) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* A function regular on the tube with unit values on S has a nonzero first  *)
(* residue: else f + y (when the second residue is nonzero) or f + x + y     *)
(* would have unit values and a positive sum of residue orders.              *)
let CURVE_NODE_TUBE_UNIT_RESIDUE_FST = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    x y f.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
     y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P f = ring_0 k) /\
              ring_inv k (curve_eval (k,l) h P f) IN v)
     ==> ~(r1 f = ring_0 fb1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `x:B`; `y:B`] CURVE_NODE_TUBE_COORD_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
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
  SUBGOAL_THEN `~((r1:B->C) y = ring_0 fb1) /\ ~((r2:B->D) x = ring_0 fb2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) y) = &1`;
      UNDISCH_TAC `curve_ord fb2 x2 ((r2:B->D) x) = &1`] THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(r2:B->D) f = ring_0 fb2` THENL
   [SUBGOAL_THEN
     `!P:B->bool. P IN S
          ==> curve_eval (k,l) (h:A->B) P (ring_add l x y) = ring_0 k \/
              ~(ring_inv k (curve_eval (k,l) h P (ring_add l x y)) IN v)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
        VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`curve_eval (k,l) (h:A->B) P x`;
        `curve_eval (k,l) (h:A->B) P y`] o CONJUNCT1) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `f:B`; `ring_add l (x:B) y`]
     CURVE_NODE_TUBE_UNIT_ADD) THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; RING_ADD_LZERO; RING_ADD_RZERO] THEN
    INT_ARITH_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `f:B`; `y:B`] CURVE_NODE_TUBE_UNIT_ADD) THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `f:B`] CURVE_NODE_TUBE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* A function regular on the tube with unit values on S: both residues are   *)
(* nonzero of order 0 at x1, x2, and its inverse is regular on the tube,     *)
(* with the inverse values.                                                  *)
let CURVE_NODE_TUBE_UNIT_VALUES = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    x y f.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
     y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     f IN w1 /\ f IN w2 /\ (!P. P IN S ==> f IN P) /\
     (!P. P IN S
          ==> ~(curve_eval (k,l) h P f = ring_0 k) /\
              ring_inv k (curve_eval (k,l) h P f) IN v)
     ==> ~(f = ring_0 l) /\
         ~(r1 f = ring_0 fb1) /\ ~(r2 f = ring_0 fb2) /\
         curve_ord fb1 x1 (r1 f) = &0 /\ curve_ord fb2 x2 (r2 f) = &0 /\
         ring_inv l f IN w1 /\ ring_inv l f IN w2 /\
         (!P. P IN S ==> ring_inv l f IN P) /\
         (!P. P IN S
              ==> curve_eval (k,l) h P (ring_inv l f) =
                  ring_inv k (curve_eval (k,l) h P f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((r1:B->C) f = ring_0 fb1) /\ ~((r2:B->D) f = ring_0 fb2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
        `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
        `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
        `S:(B->bool)->bool`; `x:B`; `y:B`; `f:B`]
       CURVE_NODE_TUBE_UNIT_RESIDUE_FST) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb2:D ring`;
        `s2:A->D`; `w2:B->bool`; `r2:B->D`; `fb1:C ring`; `s1:A->C`;
        `w1:B->bool`; `r1:B->C`; `x2:D->bool`; `x1:C->bool`;
        `S:(B->bool)->bool`; `y:B`; `x:B`; `f:B`]
       CURVE_NODE_TUBE_UNIT_RESIDUE_FST) THEN
      ASM_SIMP_TAC[CURVE_NODE_TUBE_SYM]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb2:D ring`; `s2:A->D`; `w2:B->bool`; `r2:B->D`]
    REGULAR_PROLONGATION_RESIDUE_HOM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(SPEC `f:B` (last(CONJUNCTS th2))) THEN
    MP_TAC(SPEC `f:B` (last(CONJUNCTS th1))) THEN
    MP_TAC(SPEC `f:B` (el 1 (CONJUNCTS th1))))) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `f:B`] CURVE_NODE_TUBE_NO_ZERO) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `f:B`] CURVE_NODE_TUBE_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_ord fb1 x1 ((r1:B->C) f) = &0 /\
    curve_ord fb2 x2 ((r2:B->D) f) = &0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_ord fb1 x1 ((r1:B->C) f) + curve_ord fb2 x2 ((r2:B->D) f) =
      &0` THEN
    UNDISCH_TAC `&0 <= curve_ord fb1 x1 ((r1:B->C) f)` THEN
    UNDISCH_TAC `&0 <= curve_ord fb2 x2 ((r2:B->D) f)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CURVE_EVAL_INV THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The node ring of a tube                                                   *)
(* ------------------------------------------------------------------------- *)

(* The constants of v lie in the node ring.                                  *)
let CURVE_NODE_RING_CONST = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S c.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     c IN v
     ==> h c IN curve_node_ring (k,l) h v (w1,w2) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `c:A` THEN ASM_SIMP_TAC[RING_SUB_REFL]);;

(* Sums and products stay in the node ring: the residue classes add and      *)
(* multiply.                                                                 *)
let CURVE_NODE_RING_ADD_MUL = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S f g.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     f IN curve_node_ring (k,l) h v (w1,w2) S /\
     g IN curve_node_ring (k,l) h v (w1,w2) S
     ==> ring_add l f g IN curve_node_ring (k,l) h v (w1,w2) S /\
         ring_mul l f g IN curve_node_ring (k,l) h v (w1,w2) S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  SUBGOAL_THEN
   `!P:B->bool. P IN S
        ==> curve_eval (k,l) (h:A->B) P f IN v /\
            curve_eval (k,l) h P g IN v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (a':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "nu1" (CONJUNCT1 th) THEN
    LABEL_TAC "nu2" (CONJUNCT1(CONJUNCT2 th))) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
    EXISTS_TAC `ring_add k (a:A) a'` THEN ASM_SIMP_TAC[IN_SUBRING_ADD] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_add k (curve_eval (k,l) (h:A->B) P f)
                             (curve_eval (k,l) h P g))
                 (ring_add k a a') =
      ring_add k (ring_sub k (curve_eval (k,l) h P f) a)
                 (ring_sub k (curve_eval (k,l) h P g) a')`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r x y a b:A.
          x IN ring_carrier r /\ y IN ring_carrier r /\
          a IN ring_carrier r /\ b IN ring_carrier r
          ==> ring_sub r (ring_add r x y) (ring_add r a b) =
              ring_add r (ring_sub r x a) (ring_sub r y b)`) THEN
      ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      ALL_TAC] THEN
    REMOVE_THEN "nu1" (MP_TAC o SPECL
     [`ring_sub k (curve_eval (k,l) (h:A->B) P f) a`;
      `ring_sub k (curve_eval (k,l) (h:A->B) P g) a'`]) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  EXISTS_TAC `ring_mul k (a:A) a'` THEN ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k (curve_eval (k,l) (h:A->B) P f)
                           (curve_eval (k,l) h P g))
               (ring_mul k a a') =
    ring_add k (ring_mul k (curve_eval (k,l) h P g)
                           (ring_sub k (curve_eval (k,l) h P f) a))
               (ring_mul k a (ring_sub k (curve_eval (k,l) h P g) a'))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r x y a b:A.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_sub r (ring_mul r x y) (ring_mul r a b) =
            ring_add r (ring_mul r y (ring_sub r x a))
                       (ring_mul r a (ring_sub r y b))`) THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mul k (curve_eval (k,l) (h:A->B) P g)
                (ring_sub k (curve_eval (k,l) h P f) a) = ring_0 k \/
     ~(ring_inv k (ring_mul k (curve_eval (k,l) h P g)
                    (ring_sub k (curve_eval (k,l) h P f) a)) IN v)) /\
    (ring_mul k a (ring_sub k (curve_eval (k,l) h P g) a') = ring_0 k \/
     ~(ring_inv k (ring_mul k a (ring_sub k (curve_eval (k,l) h P g) a'))
       IN v))`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THEN USE_THEN "nu2" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB];
    ALL_TAC] THEN
  REMOVE_THEN "nu1" (MP_TAC o SPECL
   [`ring_mul k (curve_eval (k,l) (h:A->B) P g)
                (ring_sub k (curve_eval (k,l) h P f) a)`;
    `ring_mul k a (ring_sub k (curve_eval (k,l) (h:A->B) P g) a')`]) THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_SUB]);;

(* The node ring is a subring of l.                                          *)
let CURVE_NODE_RING_SUBRING = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S
     ==> curve_node_ring (k,l) h v (w1,w2) S subring_of l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  SUBGOAL_THEN
   `!c:A. c IN v
          ==> (h:A->B) c IN curve_node_ring (k,l) h v (w1,w2) S`
  (LABEL_TAC "const") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `c:A`] CURVE_NODE_RING_CONST) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g:B. f IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S /\
            g IN curve_node_ring (k,l) h v (w1,w2) S
            ==> ring_add l f g IN curve_node_ring (k,l) h v (w1,w2) S /\
                ring_mul l f g IN curve_node_ring (k,l) h v (w1,w2) S`
  (LABEL_TAC "ops") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `f:B`; `g:B`] CURVE_NODE_RING_ADD_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S
          ==> f IN ring_carrier l`
  (LABEL_TAC "car") THENL
   [REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[subring_of] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[SUBSET];
    SUBGOAL_THEN `ring_0 l = (h:A->B) (ring_0 k)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      USE_THEN "const" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0]];
    SUBGOAL_THEN `ring_1 l = (h:A->B) (ring_1 k)` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      USE_THEN "const" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_1]];
    X_GEN_TAC `f:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_neg l (f:B) =
      ring_mul l ((h:A->B) (ring_neg k (ring_1 k))) f`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
                    (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                   MATCH_MP RING_HOMOMORPHISM_1
                    (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
                   RING_1; RING_MUL_LNEG; RING_MUL_LID];
      REMOVE_THEN "ops" (MP_TAC o SPECL
       [`(h:A->B) (ring_neg k (ring_1 k))`; `f:B`]) THEN
      ASM_SIMP_TAC[IN_SUBRING_NEG; IN_SUBRING_1]];
    MAP_EVERY X_GEN_TAC [`f:B`; `g:B`] THEN DISCH_TAC THEN
    REMOVE_THEN "ops" (MP_TAC o SPECL [`f:B`; `g:B`]) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B`; `g:B`] THEN DISCH_TAC THEN
    REMOVE_THEN "ops" (MP_TAC o SPECL [`f:B`; `g:B`]) THEN
    ASM_SIMP_TAC[]]);;

(* An element of the node ring with a unit value at one place of S has unit  *)
(* values on S (its residue class is a class of units), so it is not 0 and   *)
(* its inverse lies in the node ring.                                        *)
let CURVE_NODE_RING_INV = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    x y f P.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!Q. Q IN S ==> x IN Q) /\
     y IN w1 /\ y IN w2 /\ (!Q. Q IN S ==> y IN Q) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     f IN curve_node_ring (k,l) h v (w1,w2) S /\ P IN S /\
     ~(curve_eval (k,l) h P f = ring_0 k) /\
     ring_inv k (curve_eval (k,l) h P f) IN v
     ==> ~(f = ring_0 l) /\
         ring_inv l f IN curve_node_ring (k,l) h v (w1,w2) S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  SUBGOAL_THEN
   `!Q:B->bool. Q IN S ==> curve_eval (k,l) (h:A->B) Q f IN v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = ring_0 k) /\ ring_inv k a IN v`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`curve_eval (k,l) (h:A->B) P f`;
      `ring_sub k (curve_eval (k,l) (h:A->B) P f) a`] o
     last o CONJUNCTS) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; CURVE_EVAL_IN_CARRIER;
                 RING_RULE `ring_sub r x (ring_sub r x y) = y:A`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:B->bool. Q IN S
        ==> ~(curve_eval (k,l) (h:A->B) Q f = ring_0 k) /\
            ring_inv k (curve_eval (k,l) h Q f) IN v`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`a:A`; `ring_sub k (curve_eval (k,l) (h:A->B) Q f) a`] o
     last o CONJUNCTS) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; CURVE_EVAL_IN_CARRIER;
                 RING_RULE `ring_add r y (ring_sub r x y) = x:A`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `x:B`; `y:B`; `f:B`]
   CURVE_NODE_TUBE_UNIT_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `ring_inv k (a:A)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_inv k (curve_eval (k,l) (h:A->B) Q f))
               (ring_inv k a) =
    ring_mul k (ring_mul k (ring_inv k a)
                           (ring_inv k (curve_eval (k,l) h Q f)))
               (ring_sub k (ring_0 k)
                           (ring_sub k (curve_eval (k,l) h Q f) a))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r e a ie ia:A.
        e IN ring_carrier r /\ a IN ring_carrier r /\
        ie IN ring_carrier r /\ ia IN ring_carrier r /\
        ring_mul r e ie = ring_1 r /\ ring_mul r a ia = ring_1 r
        ==> ring_sub r ie ia =
            ring_mul r (ring_mul r ia ie)
                       (ring_sub r (ring_0 r) (ring_sub r e a))`) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV; CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(el 1 (CONJUNCTS th)) THEN
    MP_TAC(SPECL [`ring_0 k:A`;
                  `ring_sub k (curve_eval (k,l) (h:A->B) Q f) a`]
            (CONJUNCT1 th))) THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_SUB; IN_SUBRING_MUL]);;

(* The units of the node ring are its elements with a unit value at a place  *)
(* of S (at one place, or at all).                                           *)
let CURVE_NODE_RING_UNIT = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    x y f P.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!Q. Q IN S ==> x IN Q) /\
     y IN w1 /\ y IN w2 /\ (!Q. Q IN S ==> y IN Q) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     f IN curve_node_ring (k,l) h v (w1,w2) S /\ P IN S
     ==> (ring_unit
            (subring_generated l (curve_node_ring (k,l) h v (w1,w2) S)) f <=>
          ~(curve_eval (k,l) h P f = ring_0 k \/
            ~(ring_inv k (curve_eval (k,l) h P f) IN v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`] CURVE_NODE_RING_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  SUBGOAL_THEN
   `!g:B. g IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S
          ==> g IN ring_carrier l /\ g IN P /\
              curve_eval (k,l) h P g IN v`
  (LABEL_TAC "nn") THENL
   [X_GEN_TAC `g:B` THEN REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET];
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_unit; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `g:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o AP_TERM `curve_eval (k,l) (h:A->B) P`))) THEN
    ASM_SIMP_TAC[CURVE_EVAL_1] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_inv k (curve_eval (k,l) (h:A->B) P f) = curve_eval (k,l) h P g`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul k (curve_eval (k,l) (h:A->B) P f)
                   (curve_eval (k,l) h P g) = ring_1 k` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; CURVE_EVAL_IN_CARRIER] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ASM_SIMP_TAC[]];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `x:B`; `y:B`; `f:B`; `P:B->bool`]
     CURVE_NODE_RING_INV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_inv l (f:B)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[]]);;

(* The node ring of a tube with node coordinates is a local ring: its        *)
(* nonunits are the elements with a nonunit value at a place of S, and they  *)
(* form an ideal.                                                            *)
let CURVE_NODE_RING_LOCAL = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S x y.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
     y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1
     ==> local_ring
          (subring_generated l (curve_node_ring (k,l) h v (w1,w2) S))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `x:B`; `y:B`] CURVE_NODE_TUBE_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `P0:B->bool`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`] CURVE_NODE_RING_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  SUBGOAL_THEN
   `!f:B. f IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S
          ==> f IN P0 /\ curve_eval (k,l) h P0 f IN v /\
              (ring_unit
                (subring_generated l (curve_node_ring (k,l) h v (w1,w2) S))
                f <=>
               ~(curve_eval (k,l) h P0 f = ring_0 k \/
                 ~(ring_inv k (curve_eval (k,l) h P0 f) IN v)))`
  (LABEL_TAC "unit") THENL
   [X_GEN_TAC `f:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `x:B`; `y:B`; `f:B`; `P0:B->bool`]
     CURVE_NODE_RING_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
    UNDISCH_TAC `(f:B) IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S` THEN
    REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `n0 = curve_node_ring (k,l) (h:A->B) v (w1:B->bool,w2:B->bool) S` THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) P0 (ring_0 l) = ring_0 k /\
    !f:B. f IN n0
          ==> curve_eval (k,l) h P0 (ring_neg l f) =
              ring_sub k (ring_0 k) (curve_eval (k,l) h P0 f)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ring_0 l = (h:A->B) (ring_0 k)` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ASM_SIMP_TAC[RING_0]];
      DISCH_TAC THEN X_GEN_TAC `f:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_neg l (f:B) = ring_sub l (ring_0 l) f`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_LZERO THEN
        ASM_MESON_TAC[subring_of; SUBSET];
        ASM_SIMP_TAC[IN_SUBRING_0]]];
    ALL_TAC] THEN
  REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS; ring_ideal] THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
               (ASSUME `(n0:B->bool) subring_of l`)] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBSET; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
    VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [curve_node_tube]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "nu1" (CONJUNCT1 th) THEN
    LABEL_TAC "nu2" (CONJUNCT1(CONJUNCT2 th))) THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_neg l (f:B) IN n0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_NEG]; ALL_TAC] THEN
    UNDISCH_TAC `~ring_unit (subring_generated l n0) (f:B)` THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "nu1" (MP_TAC o SPECL
     [`ring_0 k:A`; `curve_eval (k,l) (h:A->B) P0 f`]) THEN
    ASM_SIMP_TAC[IN_SUBRING_0];
    MAP_EVERY X_GEN_TAC [`f:B`; `g:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_add l (f:B) g IN n0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
    UNDISCH_TAC `~ring_unit (subring_generated l n0) (g:B)` THEN
    UNDISCH_TAC `~ring_unit (subring_generated l n0) (f:B)` THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    REMOVE_THEN "nu1" (MP_TAC o SPECL
     [`curve_eval (k,l) (h:A->B) P0 f`;
      `curve_eval (k,l) (h:A->B) P0 g`]) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`f:B`; `g:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul l (f:B) g IN n0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    UNDISCH_TAC `~ring_unit (subring_generated l n0) (g:B)` THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "nu2" (MP_TAC o SPECL
     [`curve_eval (k,l) (h:A->B) P0 f`;
      `curve_eval (k,l) (h:A->B) P0 g`]) THEN
    ASM_SIMP_TAC[]]);;

(* The node ring cuts out the tube: S is the set of the places of l that     *)
(* hold the node ring and at which its nonunits have nonunit values. (A      *)
(* place P outside S has a function with its only pole at P; a constant      *)
(* multiple of it, integral for both prolongations, times a nonunit pw of v  *)
(* lies in the node ring and not in P.)                                      *)
let CURVE_NODE_RING_PLACES = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    x y pw.
     algebraically_closed_field k /\ curve_over (k,l) h /\
     finitely_generated_extension (k,l) h /\
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     x IN w1 /\ x IN w2 /\ (!Q. Q IN S ==> x IN Q) /\
     y IN w1 /\ y IN w2 /\ (!Q. Q IN S ==> y IN Q) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     pw IN v /\ ~(pw = ring_0 k) /\ ~(ring_inv k pw IN v)
     ==> !P. P IN S <=>
             curve_place (k,l) h P /\
             (!f. f IN curve_node_ring (k,l) h v (w1,w2) S ==> f IN P) /\
             (!f. f IN curve_node_ring (k,l) h v (w1,w2) S /\
                  (f = ring_0 l \/
                   ~(ring_inv l f IN curve_node_ring (k,l) h v (w1,w2) S))
                  ==> curve_eval (k,l) h P f IN v /\
                      (curve_eval (k,l) h P f = ring_0 k \/
                       ~(ring_inv k (curve_eval (k,l) h P f) IN v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  X_GEN_TAC `P:B->bool` THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `f:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [UNDISCH_TAC
         `(f:B) IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S` THEN
        REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN REWRITE_TAC[TAUT `a \/ ~b <=> ~(~a /\ b)`] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
          `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
          `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
          `S:(B->bool)->bool`; `x:B`; `y:B`; `f:B`; `P:B->bool`]
         CURVE_NODE_RING_INV) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `(f:B) = ring_0 l \/
          ~(ring_inv l f IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S)`
        THEN CONV_TAC TAUT]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `(P:B->bool) IN S` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_POLE_ONLY_AT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_0 l IN (P:B->bool))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `t:B`] REGULAR_PROLONGATION_PAIR_SCALING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(pw:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:B->bool. Q IN S ==> ring_mul l ((h:A->B) c) t IN Q`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        UNDISCH_TAC `~((P:B->bool) IN S)` THEN
        UNDISCH_TAC `(Q:B->bool) IN S` THEN MESON_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) pw) (ring_mul l (h c) t) IN
    curve_node_ring (k,l) h v (w1,w2) S`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    EXISTS_TAC `ring_0 k:A` THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_MUL; RING_SUB_RZERO; RING_MUL;
                 CURVE_EVAL_IN_CARRIER] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul k pw
        (curve_eval (k,l) (h:A->B) Q (ring_mul l (h c) t)) =
      ring_mul k (curve_eval (k,l) h Q (ring_mul l (h c) t)) pw`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      VALUATION_SUBRING_NONUNIT_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) pw) (ring_mul l (h c) t) IN P`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~((t:B) IN P)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z:A. z IN ring_carrier k ==> (h:A->B) z IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t:B =
    ring_mul l ((h:A->B) (ring_inv k (ring_mul k pw c)))
               (ring_mul l (h pw) (ring_mul l (h c) t))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r i a b t:B.
        i IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ t IN ring_carrier r /\
        ring_mul r i (ring_mul r a b) = ring_1 r
        ==> t = ring_mul r i (ring_mul r a (ring_mul r b t))`) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL;
      GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism(k,l) (h:A->B)`));
      MATCH_MP RING_HOMOMORPHISM_1
            (ASSUME `ring_homomorphism(k,l) (h:A->B)`);
      FIELD_MUL_LINV; FIELD_MUL_EQ_0];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[RING_INV; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The annulus pair of a tube with node coordinates                          *)
(* ------------------------------------------------------------------------- *)

(* A function regular on the tube whose inverse is regular on the tube: the  *)
(* first residue of the inverse is nonzero of order 0 at x1 (the residues of *)
(* the function and of its inverse are regular at x1 and multiply to 1).     *)
let CURVE_NODE_TUBE_INV_RESIDUE_FST = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S u.
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     u IN w1 /\ u IN w2 /\ (!P. P IN S ==> u IN P) /\ ~(u = ring_0 l) /\
     ring_inv l u IN w1 /\ ring_inv l u IN w2 /\
     (!P. P IN S ==> ring_inv l u IN P)
     ==> ~(r1 (ring_inv l u) = ring_0 fb1) /\
         curve_ord fb1 x1 (r1 (ring_inv l u)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_NODE_TUBE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_node_tube]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `fb1:C ring`; `s1:A->C`; `w1:B->bool`; `r1:B->C`]
    REGULAR_PROLONGATION_RESIDUE_OPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `field (fb1:C ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
                   `fb1:C ring`; `I:C->C`; `x1:C->bool`] CURVE_PLACE_IMP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fb1 ((r1:B->C) u) (r1 (ring_inv l u)) = ring_1 fb1`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul l (u:B) (ring_inv l u) = ring_1 l`
     (MP_TAC o AP_TERM `r1:B->C`)
    THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r1:B->C) u = ring_0 fb1) /\ ~(r1 (ring_inv l u) = ring_0 fb1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul fb1 ((r1:B->C) u) (r1 (ring_inv l u)) = ring_1 fb1` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
                 `fb1:C ring`; `I:C->C`; `x1:C->bool`;
                 `(r1:B->C) u`; `(r1:B->C) (ring_inv l u)`]
    CURVE_ORD_MUL) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`subfield_generated (fb1:C ring) (IMAGE (s1:A->C) v)`;
                 `fb1:C ring`; `I:C->C`; `x1:C->bool`] CURVE_ORD_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_inv l (u:B)`] CURVE_NODE_TUBE_REGULAR_FST) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `u:B`] CURVE_NODE_TUBE_REGULAR_FST) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* THE ANNULUS PAIR OF A NODE FROM THE SUM FORMULA. For a tube S between two *)
(* regular prolongations at rational places x1, x2 of the residue fields,    *)
(* a discrete valuation ring c0 inside v with uniformizer pw, v of rank one, *)
(* and node coordinates x, y, u regular on S (u a unit there, r1 x = 0, r2 y *)
(* = 0, the two other residues of order 1, x y = h(pw)^e0 u): (S,y,pw^e0)    *)
(* and (S,x / u,pw^e0) are annuli, attached to the first prolongation at x1  *)
(* and to the second at x2, and 1 <= e0. The annulus pair theorem of         *)
(* FLT/curvenodeannulus.ml, applied to the node ring of the tube and         *)
(* the coordinates x / u, y, 1.                                              *)
let CURVE_NODE_TUBE_ANNULUS_PAIR = prove
 (`!k l (h:A->B) v (fb1:C ring) s1 w1 r1 (fb2:D ring) s2 w2 r2 x1 x2 S
    c0 pw x y u e0.
     algebraically_closed_field k /\ curve_over (k,l) h /\
     finitely_generated_extension (k,l) h /\
     curve_node_tube (k,l) h v (fb1,s1) (w1,r1) (fb2,s2) (w2,r2) (x1,x2) S /\
     curve_place_degree (subfield_generated fb1 (IMAGE s1 v),fb1) I x1 = 1 /\
     curve_place_degree (subfield_generated fb2 (IMAGE s2 v),fb2) I x2 = 1 /\
     c0 subring_of k /\ c0 SUBSET v /\ pw IN c0 /\ ~(pw = ring_0 k) /\
     DVR(subring_generated k c0) /\
     (!d. d IN c0
          ==> ((d = ring_0 k \/ ~(ring_inv k d IN v)) <=>
               ?d'. d' IN c0 /\ d = ring_mul k pw d')) /\
     (!a b. a IN v /\ (a = ring_0 k \/ ~(ring_inv k a IN v)) /\
            b IN v /\ ~(b = ring_0 k)
            ==> ?n c. c IN v /\ ring_pow k a n = ring_mul k b c) /\
     x IN w1 /\ x IN w2 /\ (!P. P IN S ==> x IN P) /\
     y IN w1 /\ y IN w2 /\ (!P. P IN S ==> y IN P) /\
     u IN w1 /\ u IN w2 /\ (!P. P IN S ==> u IN P) /\ ~(u = ring_0 l) /\
     ring_inv l u IN w1 /\ ring_inv l u IN w2 /\
     (!P. P IN S ==> ring_inv l u IN P) /\
     r1 x = ring_0 fb1 /\ curve_ord fb2 x2 (r2 x) = &1 /\
     r2 y = ring_0 fb2 /\ curve_ord fb1 x1 (r1 y) = &1 /\
     ring_mul l x y = ring_mul l (ring_pow l (h pw) e0) u
     ==> curve_annulus (k,l) h v (S,y,ring_pow k pw e0) /\
         curve_annulus (k,l) h v
           (S,ring_mul l x (ring_inv l u),ring_pow k pw e0) /\
         ~(ring_pow k pw e0 = ring_0 k) /\ 1 <= e0 /\
         ring_mul l (ring_mul l x (ring_inv l u)) y =
         h(ring_pow k pw e0) /\
         (!cdom nodes pm.
            x1 IN nodes
            ==> curve_annulus_attached (k,l) h v (S,y,ring_pow k pw e0)
                  (fb1,s1) (w1,r1) (cdom,nodes,pm) x1) /\
         (!cdom nodes pm.
            x2 IN nodes
            ==> curve_annulus_attached (k,l) h v
                  (S,ring_mul l x (ring_inv l u),ring_pow k pw e0)
                  (fb2,s2) (w2,r2) (cdom,nodes,pm) x2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  SUBGOAL_THEN `(pw:A) IN v` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pw:A) IN ring_carrier k /\ ring_1 k IN (v:A->bool) /\
    ~(ring_1 k:A = ring_0 k) /\ ~(ring_1 l:B = ring_0 l) /\
    (h:A->B) pw IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (pw:A) IN v)` ASSUME_TAC THENL
   [MP_TAC(SPEC `pw:A` (ASSUME
     `!d. d IN c0
          ==> ((d = ring_0 (k:A ring) \/ ~(ring_inv k d IN v)) <=>
               ?d'. d' IN c0 /\ d = ring_mul k pw d')`)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [EXISTS_TAC `ring_1 k:A` THEN ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID];
      UNDISCH_TAC `~(pw:A = ring_0 k)` THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l x (ring_inv l u) IN w1 /\
    ring_mul l x (ring_inv l u) IN w2 /\
    (!P:B->bool. P IN S ==> ring_mul l x (ring_inv l u) IN P)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(r1:B->C) (ring_mul l x (ring_inv l u)) = ring_0 fb1`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r2:B->D) x = ring_0 fb2) /\ ~((r1:B->C) y = ring_0 fb1) /\
    ~(y:B = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb2 x2 ((r2:B->D) x) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      DISCH_TAC THEN UNDISCH_TAC `curve_ord fb1 x1 ((r1:B->C) y) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb2:D ring`;
    `s2:A->D`; `w2:B->bool`; `r2:B->D`; `fb1:C ring`; `s1:A->C`;
    `w1:B->bool`; `r1:B->C`; `x2:D->bool`; `x1:C->bool`;
    `S:(B->bool)->bool`; `u:B`] CURVE_NODE_TUBE_INV_RESIDUE_FST) THEN
  ASM_SIMP_TAC[CURVE_NODE_TUBE_SYM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_ord fb2 x2 ((r2:B->D) (ring_mul l x (ring_inv l u))) = &1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated (fb2:D ring) (IMAGE (s2:A->D) v)`;
                   `fb2:D ring`; `I:D->D`; `x2:D->bool`;
                   `(r2:B->D) x`; `(r2:B->D) (ring_inv l u)`]
      CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_mul l x (ring_inv l u)) y =
    ring_mul l (ring_pow l ((h:A->B) pw) e0) (ring_1 l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r x y u iu p:B.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        u IN ring_carrier r /\ iu IN ring_carrier r /\
        p IN ring_carrier r /\
        ring_mul r u iu = ring_1 r /\ ring_mul r x y = ring_mul r p u
        ==> ring_mul r (ring_mul r x iu) y = ring_mul r p (ring_1 r)`) THEN
    EXISTS_TAC `u:B` THEN ASM_SIMP_TAC[FIELD_MUL_RINV; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_mul l (x:B) (ring_inv l u)`; `y:B`]
   CURVE_NODE_TUBE_COORD_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cv") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`] CURVE_NODE_RING_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_1 l IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l x (ring_inv l u) IN curve_node_ring (k,l) (h:A->B) v (w1,w2) S
    /\ y IN curve_node_ring (k,l) h v (w1,w2) S`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[curve_node_ring; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN EXISTS_TAC `ring_0 k:A` THEN
    (CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC]) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SIMP_TAC[RING_SUB_RZERO; CURVE_EVAL_IN_CARRIER] THEN
    REMOVE_THEN "cv" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN c0 ==> (h:A->B) c IN curve_node_ring (k,l) h v (w1,w2) S`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
      `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
      `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
      `S:(B->bool)->bool`; `c:A`] CURVE_NODE_RING_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_mul l (x:B) (ring_inv l u)`; `y:B`]
   CURVE_NODE_RING_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `nn = {f:B | f IN w1 /\ f IN w2 /\ !P:B->bool. P IN S ==> f IN P}` THEN
  SUBGOAL_THEN
   `(!f P. f IN nn /\ P IN S ==> curve_eval (k,l) (h:A->B) P f IN v) /\
    (!f. f IN nn
         ==> (~((r1:B->C) f = ring_0 fb1)
              ==> &0 <= curve_ord fb1 x1 (r1 f)) /\
             (~((r2:B->D) f = ring_0 fb2)
              ==> &0 <= curve_ord fb2 x2 (r2 f))) /\
    curve_node_ring (k,l) h v (w1,w2) S SUBSET nn /\
    (!P:B->bool. P IN S ==> curve_place_degree (k,l) h P = 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN
    REWRITE_TAC[SUBSET; curve_node_ring; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
        `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
        `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
        `S:(B->bool)->bool`; `f:B`] CURVE_NODE_TUBE_REGULAR) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `ring_mul l (x:B) (ring_inv l u)`; `y:B`; `pw:A`]
   CURVE_NODE_RING_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "schar") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb1:C ring`;
    `s1:A->C`; `w1:B->bool`; `r1:B->C`; `fb2:D ring`; `s2:A->D`;
    `w2:B->bool`; `r2:B->D`; `x1:C->bool`; `x2:D->bool`;
    `S:(B->bool)->bool`; `nn:B->bool`;
    `curve_node_ring (k,l) (h:A->B) v (w1,w2) S`; `c0:A->bool`; `pw:A`;
    `ring_mul l (x:B) (ring_inv l u)`; `y:B`; `ring_1 l:B`; `e0:num`]
   CURVE_NODE_EXISTS_ANNULUS_PAIR_ATTACHED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (REWRITE_TAC[RING_INV_1] THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
     (EXPAND_TAC "nn" THEN REWRITE_TAC[IN_ELIM_THM]));
    ALL_TAC] THEN
  REMOVE_THEN "schar" (K ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `t:B = ring_mul l x (ring_inv l u)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r t z y iy:B.
        t IN ring_carrier r /\ z IN ring_carrier r /\
        y IN ring_carrier r /\ iy IN ring_carrier r /\
        ring_mul r t y = ring_mul r z y /\ ring_mul r y iy = ring_1 r
        ==> t = z`) THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `y:B`; `ring_inv l (y:B)`] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_MUL_RID; RING_POW;
      MATCH_MP RING_HOMOMORPHISM_POW
       (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= e0` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `curve_annulus (k,l) (h:A->B) v (S,y,ring_pow k pw e0)` THEN
    ASM_REWRITE_TAC[curve_annulus; ring_pow; RING_INV_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_annulus_attached] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_POW;
    MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_node_annulus_saved_interface;;
type_invention_error := mg_node_annulus_saved_tie;;
