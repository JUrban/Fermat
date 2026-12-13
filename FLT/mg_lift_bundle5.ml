(* ========================================================================= *)
(* Lifting torsion line bundles on a two-chart model, part 5: the ideal of   *)
(* a good point (the Hensel step).                                           *)
(*                                                                           *)
(* lift_charts is the part of a lift_datum that is symmetric in the two      *)
(* charts (its first 21 clauses). On it, for r local with maximal ideal      *)
(* (pu), a maximal ideal x of the first chart a1 that contains p = h pu and  *)
(* an element z with x = (p,z) at x and z regular modulo p at x (a good      *)
(* point of the special fibre with a lift z of a local parameter) has the    *)
(* ideal il = {a in a1 | t a in z a1 for a t in a1 outside x} of its         *)
(* "Hensel lift": a1 / il is finite over r, x = il + p a1, and il with       *)
(* {y in a2 | some j^e y in il} on the second chart is a bundle.             *)
(*                                                                           *)
(* Main theorems: LIFT_POINT_IDEAL_BUNDLE (the bundle, with its four sets    *)
(* written out), LIFT_GOOD_IDEAL_CHARTS (on lift_charts, the point given by  *)
(* lift_good_point), LIFT_GOOD_IDEAL (on a lift_datum, the conditions on     *)
(* the point written out) and LIFT_GOOD_IDEAL_MIRROR (a point of the         *)
(* second chart). No completed or localized ring is formed: the local ring   *)
(* at x is the set lift_point_local of fractions inside the field f.         *)
(*                                                                           *)
(* Not covered: one point only (the bundle of a divisor with several points  *)
(* is a product of these, which is not formed here); no trivialization of    *)
(* the bundle modulo p (lift_triv) is given; a point where r is not local    *)
(* with maximal ideal (pu), or where no z as above exists, is outside.       *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 31 theorems of this file are kept.  *)

let mg_lift_bundle5_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lift_bundle3.ml";;

let mg_lift_bundle5_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The symmetric part of a lift datum.                                       *)
(* ------------------------------------------------------------------------- *)

let lift_charts = new_definition
 `lift_charts (r:A ring,f:B ring) (h:A->B) (pu:A) (j:B,w:B)
              (a1:B->bool,a2:B->bool,a12:B->bool) <=>
        field f /\ ring_homomorphism (r,f) h /\ noetherian_ring r /\
        pu IN ring_carrier r /\ ~(h pu = ring_0 f) /\
        a1 subring_of f /\ a2 subring_of f /\ a12 subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a1) /\
        (!c. c IN ring_carrier r ==> h c IN a2) /\
        (!x. x IN a1 ==> x IN a12) /\ (!x. x IN a2 ==> x IN a12) /\
        j IN a1 /\ w IN a2 /\ ring_mul f j w = ring_1 f /\
        (!y. y IN a12 ==> ?k. ring_mul f (ring_pow f j k) y IN a1) /\
        (!y. y IN a12 ==> ?k. ring_mul f (ring_pow f w k) y IN a2) /\
        (?gj. FINITE gj /\ gj SUBSET a1 /\
              ring_span (subring_generated f
                          (IMAGE h (ring_carrier r) UNION {j}),f) I gj = a1) /\
        (?gw. FINITE gw /\ gw SUBSET a2 /\
              ring_span (subring_generated f
                          (IMAGE h (ring_carrier r) UNION {w}),f) I gw = a2) /\
        ring_adic_limits r pu /\
        (!c. c IN ring_carrier r
             ==> ring_unit r (ring_add r (ring_1 r) (ring_mul r pu c)))`;;

let LIFT_DATUM_IMP_CHARTS = prove
 (`!r f (h:A->B) pu j w a1 a2 a12.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12)
        ==> lift_charts (r,f) h pu (j,w) (a1,a2,a12)`,
  REWRITE_TAC[lift_datum; lift_charts] THEN SIMP_TAC[]);;

let LIFT_CHARTS_SYM = prove
 (`!r f (h:A->B) pu j w a1 a2 a12.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12)
        ==> lift_charts (r,f) h pu (w,j) (a2,a1,a12)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lift_charts] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THEN ASM_SMT_TAC[]] THEN
  ASM_SMT_TAC[RING_MUL_SYM; subring_of; SUBSET]);;

let LFT_CHARTS_TAC : tactic =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_charts]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(j:B) IN ring_carrier f /\ (w:B) IN ring_carrier f /\
                (h:A->B) pu IN ring_carrier f /\
                (h:A->B) pu IN a1 /\ (h:A->B) pu IN a2 /\ h pu IN a12`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_mul f (ring_pow f (j:B) k) (ring_pow f w k) = ring_1 f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* A maximal ideal of a subring of f, elementwise.                           *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_IDEAL_SUBRING_RULES = prove
 (`!(f:B ring) a x.
        a subring_of f /\ maximal_ideal (subring_generated f a) x
        ==> (!y. y IN x ==> y IN a) /\ ring_0 f IN x /\
            (!y z. y IN x /\ z IN x ==> ring_add f y z IN x) /\
            (!y. y IN x ==> ring_neg f y IN x) /\
            (!y z. y IN x /\ z IN x ==> ring_sub f y z IN x) /\
            (!c y. c IN a /\ y IN x ==> ring_mul f c y IN x) /\
            ~(ring_1 f IN x) /\
            (!s t. s IN a /\ t IN a /\ ring_mul f s t IN x
                   ==> s IN x \/ t IN x) /\
            (!t. t IN a /\ ~(t IN x)
                 ==> ?u m. u IN a /\ m IN x /\
                           ring_mul f t u = ring_add f (ring_1 f) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime_ideal]) THEN
  ASM_SIMP_TAC[proper_ideal; ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; PSUBSET; SUBSET] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!y z:B. y IN x /\ z IN x ==> ring_sub f y z IN x`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_1 f:B IN x)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(x:B->bool = a)` THEN
    REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `y:B` THEN EQ_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `y:B = ring_mul f y (ring_1 f)` SUBST1_TAC THENL
     [LFT_RING_WITH []; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:B` THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_THEN(LABEL_TAC "no") THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{y:B | ?m u. m IN x /\ u IN a /\
                 y = ring_add f m (ring_mul f t u)}` o
   REWRITE_RULE[NOT_EXISTS_THM] o CONJUNCT2 o
   GEN_REWRITE_RULE I [maximal_ideal]) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[proper_ideal; ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; PSUBSET; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
    MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
    ASM_REWRITE_TAC[] THEN LFT_RING_WITH [];
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B` (X_CHOOSE_THEN `u:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`ring_neg f m:B`; `ring_neg f u:B`] THEN
    ASM_SIMP_TAC[] THEN LFT_RING_WITH [];
    MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `m1:B` (X_CHOOSE_THEN `u1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
     (X_CHOOSE_THEN `m2:B` (X_CHOOSE_THEN `u2:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))
    THEN
    MAP_EVERY EXISTS_TAC [`ring_add f m1 m2:B`; `ring_add f u1 u2:B`] THEN
    ASM_SIMP_TAC[] THEN LFT_RING_WITH [];
    MAP_EVERY X_GEN_TAC [`c:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `m:B` (X_CHOOSE_THEN `u:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))
    THEN
    MAP_EVERY EXISTS_TAC [`ring_mul f c m:B`; `ring_mul f c u:B`] THEN
    ASM_SIMP_TAC[] THEN LFT_RING_WITH [];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B` (X_CHOOSE_THEN `u:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1" o SYM))))) THEN
    REMOVE_THEN "no" MP_TAC THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`u:B`; `ring_neg f m:B`] THEN
    ASM_SIMP_TAC[] THEN LFT_RING_LABELS ["e1"] [];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`y:B`; `ring_0 f:B`] THEN
    ASM_REWRITE_TAC[] THEN LFT_RING_WITH [];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_1 f:B`] THEN
    ASM_REWRITE_TAC[] THEN LFT_RING_WITH []]);;

(* ------------------------------------------------------------------------- *)
(* The charts are noetherian: finite generation of ideals and the ascending  *)
(* chain condition, elementwise.                                             *)
(* ------------------------------------------------------------------------- *)

let LIFT_CHARTS_NOETHERIAN = prove
 (`!r f (h:A->B) pu j w a1 a2 a12.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12)
        ==> noetherian_ring (subring_generated f a1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lift_charts] THEN STRIP_TAC THEN
  ABBREV_TAC `xs = IMAGE (h:A->B) (ring_carrier r) UNION {j}` THEN
  SUBGOAL_THEN `(xs:B->bool) SUBSET a1 /\ (j:B) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "xs" THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_SING] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `noetherian_ring (subring_generated f (xs:B->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NOETHERIAN_RING_FINITELY_GENERATED_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `{j:B}`] THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "xs" THEN SET_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBRING_GENERATED_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN EXPAND_TAC "xs" THEN SET_TAC[];
      MATCH_MP_TAC SUBRING_GENERATED_IDEMPOT THEN REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated f (xs:B->bool)`; `subring_generated f (a1:B->bool)`;
    `I:B->B`; `gj:B->bool`] NOETHERIAN_RING_FINITE_ALGEBRA) THEN
  ASM_SIMP_TAC[ring_spanning; CARRIER_SUBRING_GENERATED_SUBRING;
               RING_HOMOMORPHISM_INTO_SUBRING_EQ; IMAGE_I] THEN
  REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  SUBGOAL_THEN
   `ring_carrier (subring_generated f (xs:B->bool)) SUBSET a1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `a1:B->bool`
    then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
  MATCH_MP_TAC RING_SPAN_IN_SUBRING_GENERATED THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM] THEN
  ASM_REWRITE_TAC[GSYM SUBSET]);;

let SUBRING_IDEAL_FINITE_GENERATORS = prove
 (`!(f:B ring) a q.
        a subring_of f /\ noetherian_ring (subring_generated f a) /\
        ring_submodule f a q /\ (!y. y IN q ==> y IN a)
        ==> ?s. FINITE s /\ s SUBSET q /\
                !t. ring_submodule f a t /\ s SUBSET t ==> q SUBSET t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:B->bool` o
    GEN_REWRITE_RULE I [noetherian_ring]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[finitely_generated_ideal;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ig"))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "ig" (SUBST1_TAC o SYM) THEN REWRITE_TAC[SUBSET] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  X_GEN_TAC `t:B->bool` THEN STRIP_TAC THEN
  LFT_SUBMODULE_FOR `t:B->bool` THEN
  REMOVE_THEN "ig" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(SET_RULE
   `!a. s SUBSET t INTER a ==> s SUBSET (t:B->bool)`) THEN
  EXISTS_TAC `a:B->bool` THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
               CONJUNCT2 SUBRING_GENERATED; IN_INTER]);;

let SUBRING_IDEAL_CHAIN_STABLE = prove
 (`!(f:B ring) a cn.
        a subring_of f /\ noetherian_ring (subring_generated f a) /\
        (!n. ring_submodule f a (cn n)) /\ (!n y. y IN cn n ==> y IN a) /\
        (!n. cn n SUBSET cn (SUC n))
        ==> ?n. cn (SUC n) SUBSET cn n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 3 l; el 4 l] THEN
    LABEL_TAC "sm" (el 2 l) THEN MP_TAC(el 1 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  GEN_REWRITE_TAC LAND_CONV [NOETHERIAN_RING_EQ_ACC] THEN
  ONCE_REWRITE_TAC[TAUT `~p ==> q <=> ~q ==> p`] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  EXISTS_TAC `cn:num->B->bool` THEN
  ASM_REWRITE_TAC[PSUBSET; GSYM ADD1] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    USE_THEN "sm" (ASSUME_TAC o SPEC `n:num`) THEN
    LFT_SUBMODULE_FOR `(cn:num->B->bool) n` THEN
    ASM_SIMP_TAC[ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* A good point (x,z) of a subring a of f for the element p: x a maximal     *)
(* ideal with p and z in it, x = (p,z) at x, z regular modulo p at x. Its    *)
(* local ring inside f and its ideal z (local ring) INTER a.                 *)
(* ------------------------------------------------------------------------- *)

let lift_good_point = new_definition
 `lift_good_point (f:B ring) (p:B) (a:B->bool) (x:B->bool,z:B) <=>
        maximal_ideal (subring_generated f a) x /\ p IN x /\ z IN x /\
        (!y. y IN x
             ==> ?t c b. t IN a /\ ~(t IN x) /\ c IN a /\ b IN a /\
                         ring_mul f t y =
                         ring_add f (ring_mul f c p) (ring_mul f b z)) /\
        (!c b. c IN a /\ b IN a /\ ring_mul f z c = ring_mul f p b
               ==> ?t d. t IN a /\ ~(t IN x) /\ d IN a /\
                         ring_mul f t c = ring_mul f p d)`;;

let lift_point_local = new_definition
 `lift_point_local (f:B ring) (a:B->bool) (x:B->bool) =
        {al | al IN ring_carrier f /\
              ?t. t IN a /\ ~(t IN x) /\ ring_mul f t al IN a}`;;

let lift_point_ideal = new_definition
 `lift_point_ideal (f:B ring) (a:B->bool) (x:B->bool,z:B) =
        {c | c IN a /\
             ?t b. t IN a /\ ~(t IN x) /\ b IN a /\
                   ring_mul f t c = ring_mul f b z}`;;

let LIFT_POINT_LOCAL = prove
 (`!(f:B ring) a x.
        field f /\ a subring_of f /\ maximal_ideal (subring_generated f a) x
        ==> lift_point_local f a x subring_of f /\
            (!c. c IN a ==> c IN lift_point_local f a x) /\
            (!t. t IN a /\ ~(t IN x)
                 ==> ring_inv f t IN lift_point_local f a x /\
                     ring_mul f t (ring_inv f t) = ring_1 f)`,
  let mem_tac (tm:term) (alt:term) : tactic =
    CONJ_TAC THENL
     [LFT_MEM_TAC;
      EXISTS_TAC tm THEN REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; ASM_SMT_TAC[]; LFT_MEM_AS alt]] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[subring_of; lift_point_local; IN_ELIM_THM; SUBSET] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [mem_tac `ring_1 f:B` `ring_0 f:B`; ALL_TAC] THEN
    CONJ_TAC THENL [mem_tac `ring_1 f:B` `ring_1 f:B`; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `al:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)) THEN
      mem_tac `t:B` `ring_neg f (ring_mul f t al):B`;
      ALL_TAC] THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`al:B`; `be:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t1:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t2:B` STRIP_ASSUME_TAC)))
    THENL
     [mem_tac `ring_mul f t1 t2:B`
       `ring_add f (ring_mul f t2 (ring_mul f t1 al))
                   (ring_mul f t1 (ring_mul f t2 be)):B`;
      mem_tac `ring_mul f t1 t2:B`
       `ring_mul f (ring_mul f t1 al) (ring_mul f t2 be):B`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN mem_tac `ring_1 f:B` `c:B`;
    ALL_TAC] THEN
  X_GEN_TAC `t:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(t:B = ring_0 f)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f t (ring_inv f t):B = ring_1 f` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV] THEN EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[]);;

let LIFT_POINT_IDEAL = prove
 (`!(f:B ring) p a x z.
        field f /\ a subring_of f /\ p IN a /\ ~(p = ring_0 f) /\
        lift_good_point f p a (x,z)
        ==> ring_submodule f a (lift_point_ideal f a (x,z)) /\
            (!c. c IN lift_point_ideal f a (x,z) ==> c IN x) /\
            z IN lift_point_ideal f a (x,z) /\ ~(z = ring_0 f) /\
            (!c. c IN a /\ ring_mul f p c IN lift_point_ideal f a (x,z)
                 ==> c IN lift_point_ideal f a (x,z)) /\
            (!c. c IN lift_point_ideal f a (x,z) <=>
                 c IN a /\
                 ?al. al IN lift_point_local f a x /\ c = ring_mul f z al)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lift_good_point] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 5; 6]) THEN
    LABEL_TAC "h3" (el 7 l) THEN LABEL_TAC "h4" (el 8 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`] LIFT_POINT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv"))) THEN
  SUBGOAL_THEN `(z:B) IN a` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t:B. s IN a /\ ~(s IN x) /\ t IN a /\ ~(t IN x)
            ==> ~(ring_mul f s t IN x)`
  (LABEL_TAC "pr") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:B = ring_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "h4" (MP_TAC o SPECL [`ring_1 f:B`; `ring_0 f:B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `d:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "te")))))) THEN
    SUBGOAL_THEN `(t:B) IN x` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `t:B = ring_mul f d p` SUBST1_TAC THENL
     [LFT_RING_LABELS ["te"] []; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_submodule; lift_point_ideal; IN_ELIM_THM; SUBSET] THEN
  ASM_REWRITE_TAC[] THEN
  let ex_tac (tm:term) (bm:term) (ls:string list) : tactic =
    MAP_EVERY EXISTS_TAC [tm; bm] THEN REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      FIRST_ASSUM ACCEPT_TAC ORELSE
      (USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
      LFT_MEM_TAC;
      LFT_RING_LABELS ls []]
  and pick (t:term) (b:term) (l:string) : thm_tactic =
    X_CHOOSE_THEN t (X_CHOOSE_THEN b
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC l))))) in
  CONJ_TAC THENL
   [CONJ_TAC THENL [REPEAT STRIP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ex_tac `ring_1 f:B` `ring_0 f:B` []; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (pick `t1:B` `b1:B` "q1"))
       (CONJUNCTS_THEN2 ASSUME_TAC (pick `t2:B` `b2:B` "q2"))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      ex_tac `ring_mul f t1 t2:B`
       `ring_add f (ring_mul f t2 b1) (ring_mul f t1 b2):B` ["q1"; "q2"];
      MAP_EVERY X_GEN_TAC [`c:B`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (pick `t1:B` `b1:B` "q1"))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      ex_tac `t1:B` `ring_mul f c b1:B` ["q1"]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (pick `t:B` `b:B` "q1")) THEN
    SUBGOAL_THEN `ring_mul f t c:B IN x` ASSUME_TAC THENL
     [USE_THEN "q1" SUBST1_TAC THEN ASM_SIMP_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ex_tac `ring_1 f:B` `ring_1 f:B` []; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (pick `t:B` `b:B` "q1"))) THEN
    USE_THEN "h4" (MP_TAC o SPECL [`b:B`; `ring_mul f t c:B`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []];
      ALL_TAC] THEN
    DISCH_THEN(pick `t2:B` `d:B` "q2") THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul f t2 t:B`; `d:B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC(ISPECL
       [`f:B ring`; `p:B`; `ring_mul f (ring_mul f t2 t) c:B`;
        `ring_mul f d z:B`] INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_MEM_TAC;
        LFT_RING_LABELS ["q1"; "q2"] []]];
    ALL_TAC] THEN
  X_GEN_TAC `c:B` THEN ASM_CASES_TAC `(c:B) IN a` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(pick `t:B` `b:B` "q1") THEN
    USE_THEN "inv" (MP_TAC o SPEC `t:B`) THEN
    (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ti")) THEN
    EXISTS_TAC `ring_mul f b (ring_inv f t):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "ti"] []];
    REWRITE_TAC[lift_point_local; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:B` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC))
     (LABEL_TAC "ce"))) THEN
    ex_tac `t:B` `ring_mul f t al:B` ["ce"]]);;

(* ------------------------------------------------------------------------- *)
(* The residue field of a good point is finite over r: a1 = span tb + x.     *)
(* ------------------------------------------------------------------------- *)

let SUBRING_GENERATED_POWER_SPAN = prove
 (`!r f (h:A->B) j q.
        ring_homomorphism (r,f) h /\ j IN ring_carrier f /\
        q IN ring_carrier
              (subring_generated f (IMAGE h (ring_carrier r) UNION {j}))
        ==> ?d. q IN ring_span (r,f) h {ring_pow f j i | i <= d}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN
   `!d e. d <= e
          ==> ring_span (r,f) (h:A->B) {ring_pow f j i | i <= d} SUBSET
              ring_span (r,f) h {ring_pow f j i | i <= e}`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[LE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`;
    `{y:B | ?d. y IN ring_span (r,f) (h:A->B) {ring_pow f j i | i <= d}}`;
    `ring_1 f:B`; `q:B`] SUBRING_GENERATED_ACTS) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MESON_TAC[RING_SPAN_SUBSET; SUBSET];
      MESON_TAC[RING_SPAN_0];
      MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `d1:num`)
        (X_CHOOSE_TAC `d2:num`)) THEN
      EXISTS_TAC `d1 + d2:num` THEN MATCH_MP_TAC RING_SPAN_ADD THEN
      CONJ_TAC THENL
       [USE_THEN "mono" (MP_TAC o SPECL [`d1:num`; `d1 + d2:num`]);
        USE_THEN "mono" (MP_TAC o SPECL [`d2:num`; `d1 + d2:num`])] THEN
      REWRITE_TAC[LE_ADD; LE_ADDR; SUBSET] THEN ASM_SMT_TAC[];
      ASM_MESON_TAC[RING_SPAN_NEG];
      ASM_MESON_TAC[RING_SPAN_MUL];
      X_GEN_TAC `y:B` THEN DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
      EXISTS_TAC `SUC d` THEN
      MP_TAC(ISPECL
       [`r:A ring`; `f:B ring`; `h:A->B`; `{j:B}`;
        `{ring_pow f (j:B) i | i <= d}`; `j:B`; `y:B`]
       RING_SPAN_SETMUL_LEFT) THEN
      ASM_REWRITE_TAC[IN_SING] THEN
      MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
      MATCH_MP_TAC RING_SPAN_MONO THEN
      REWRITE_TAC[SUBSET; ring_setmul; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `v:B` THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x2:B`
       (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[LE_SUC; ring_pow];
      EXISTS_TAC `0` THEN MATCH_MP_TAC RING_SPAN_INC THEN
      REWRITE_TAC[RING_1; IN_ELIM_THM] THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[LE_REFL; ring_pow]];
    ASM_SIMP_TAC[RING_MUL_RID;
      REWRITE_RULE[SUBSET] RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
    SUBGOAL_THEN `(q:B) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
      ASM_SIMP_TAC[RING_MUL_RID]]]);;

let LIFT_POINT_MONIC_STEP = prove
 (`!r f (h:A->B) pu a x j.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\ j IN a /\
        maximal_ideal (subring_generated f a) x /\
        pu IN ring_carrier r /\ h pu IN x /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d)
        ==> !n y. y IN ring_span (r,f) h {ring_pow f j (SUC i) | i < n} /\
                  ring_add f (ring_1 f) y IN x
                  ==> ?e c m. c IN ring_span (r,f) h
                                   {ring_pow f j i | i <= e} /\
                              m IN x /\
                              ring_pow f j (SUC e) = ring_add f c m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 5; 6]) THEN
    LABEL_TAC "h2" (el 7 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `y:B` THEN
    REWRITE_TAC[LT; SET_RULE `{gx (i:num) | i | F} = ({}:B->bool)`;
                RING_SPAN_EMPTY; IN_SING; IMP_CONJ] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_1];
    POP_ASSUM(LABEL_TAC "ih")] THEN
  X_GEN_TAC `y:B` THEN
  SUBGOAL_THEN
   `{ring_pow f (j:B) (SUC i) | i < SUC n} =
    ring_pow f j (SUC n) INSERT {ring_pow f j (SUC i) | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f (j:B) (SUC n) IN ring_carrier f` ASSUME_TAC THENL
   [LFT_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th ->
      ASSUME_TAC(MATCH_MP (REWRITE_RULE[SUBSET] RING_SPAN_SUBSET) th) THEN
      MP_TAC th)
   ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_SPAN_INSERT_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `y1:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ye"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[SUBSET] RING_SPAN_SUBSET)) THEN
  USE_THEN "h2" (MP_TAC o SPEC `c:A`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd"))))
  THENL
   [ALL_TAC;
    USE_THEN "ih" (MP_TAC o SPEC `y1:B`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add f (ring_1 f) y1:B =
      ring_sub f (ring_add f (ring_1 f) y)
       (ring_mul f (ring_mul f ((h:A->B) d) (ring_pow f j (SUC n)))
                   (h pu))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(h:A->B) (ring_mul r pu d) = ring_mul f (h pu) (h d)`
      (LABEL_TAC "hm") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "cd" (fun th -> USE_THEN "ye" (fun ye ->
        USE_THEN "hm" (fun hm ->
          LFT_RING_WITH [ye; AP_TERM `h:A->B` th; hm])));
      LFT_MEM_TAC]] THEN
  SUBGOAL_THEN
   `ring_inv r (c:A) IN ring_carrier r /\
    ring_neg r (ring_inv r c) IN ring_carrier r /\
    ring_mul r c (ring_inv r c) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_NEG; RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f ((h:A->B) c) (h (ring_inv r c)) = ring_1 f`
  (LABEL_TAC "hu") THENL
   [MP_TAC(MP (ISPECL [`c:A`; `ring_inv r c:A`] (ASSUME
     `!x y. x IN ring_carrier r /\ y IN ring_carrier r
            ==> (h:A->B) (ring_mul r x y) = ring_mul f (h x) (h y)`))
     (CONJ (ASSUME `(c:A) IN ring_carrier r`)
           (ASSUME `ring_inv r (c:A) IN ring_carrier r`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_neg r (ring_inv r c)) = ring_neg f (h (ring_inv r c))`
  (LABEL_TAC "hn") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 f IN ring_span (r,f) (h:A->B) {ring_pow f j i | i <= n} /\
    y1 IN ring_span (r,f) h {ring_pow f j i | i <= n}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN REWRITE_TAC[RING_1; IN_ELIM_THM] THEN
      EXISTS_TAC `0` THEN REWRITE_TAC[LE_0; ring_pow];
      UNDISCH_TAC
       `(y1:B) IN ring_span (r,f) (h:A->B)
                   {ring_pow f j (SUC i) | i < n}` THEN
      MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
      MATCH_MP_TAC RING_SPAN_MONO THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[LE_SUC_LT]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `ring_mul f ((h:A->B) (ring_neg r (ring_inv r c)))
                (ring_add f (ring_1 f) y1)`;
    `ring_mul f ((h:A->B) (ring_inv r c)) (ring_add f (ring_1 f) y)`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["ye"; "hu"; "hn"] []]);;

let LIFT_CHARTS_COMAXIMAL_J = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 b.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_submodule f a1 b /\
        (!c. c IN a1
             ==> ?y d. y IN b /\ d IN a1 /\
                       c = ring_add f y (ring_mul f j d))
        ==> ?q. q IN ring_carrier
                      (subring_generated f
                        (IMAGE h (ring_carrier r) UNION {j})) /\
                ring_add f (ring_1 f) (ring_mul f j q) IN b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec"))) THEN
  LFT_CHARTS_TAC THEN LFT_SUBMODULE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ABBREV_TAC
   `rj = subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})` THEN
  SUBGOAL_THEN `ring_homomorphism (rj,f) (I:B->B)` ASSUME_TAC THENL
   [EXPAND_TAC "rj" THEN
    REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:B. c IN ring_carrier rj ==> c IN a1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN EXPAND_TAC "rj" THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_SING] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B) IN ring_carrier rj` ASSUME_TAC THENL
   [EXPAND_TAC "rj" THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE; IN_SING] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rj:B ring`; `f:B ring`; `I:B->B`; `ideal_generated rj {j:B}`;
    `gj:B->bool`; `b:B->bool`] RING_SPAN_DETERMINANT_TRICK) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; I_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "dec" (MP_TAC o SPEC `x:B`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `d:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))))) THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `ring_mul f j d:B`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC [`j:B`; `d:B`] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC IDEAL_GENERATED_INC THEN
            ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
            FIRST_ASSUM ACCEPT_TAC;
            REFL_TAC];
          LFT_MEM_TAC];
        USE_THEN "xe" ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?q. q IN ring_carrier rj /\
        ring_sub rj a (ring_1 rj) = ring_mul rj (j:B) q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub rj a (ring_1 rj) IN ideal_generated rj {j:B}` THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `q:B` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_sub rj a (ring_1 rj) = ring_mul rj (j:B) q` THEN
  SUBGOAL_THEN
   `ring_1 rj = ring_1 (f:B ring) /\ ring_mul rj = ring_mul f /\
    ring_add rj = ring_add f /\ ring_neg rj = ring_neg f`
   (fun th -> REWRITE_TAC[th; ring_sub]) THENL
   [EXPAND_TAC "rj" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  DISCH_TAC THEN LFT_MEM_AS `ring_mul f a (ring_1 f):B`);;

let LIFT_POINT_MONIC = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        maximal_ideal (subring_generated f a1) x /\ h pu IN x
        ==> ?e c m. c IN ring_span (r,f) h {ring_pow f j i | i <= e} /\
                    m IN x /\ ring_pow f j (SUC e) = ring_add f c m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 0 l; el 2 l; el 3 l] THEN
    LABEL_TAC "h2" (el 1 l)) THEN
  LFT_CHARTS_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "un" (last l)) THEN
  ASM_CASES_TAC `(j:B) IN x` THENL
   [MAP_EVERY EXISTS_TAC [`0`; `ring_0 f:B`; `j:B`] THEN
    ASM_REWRITE_TAC[RING_SPAN_0; ring_pow] THEN LFT_RING_WITH [];
    ALL_TAC] THEN
  USE_THEN "un" (MP_TAC o SPEC `j:B`) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `m0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ju"))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `x:B->bool`] LIFT_CHARTS_COMAXIMAL_J) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ring_submodule; SUBSET] THEN
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`ring_neg f (ring_mul f c m0):B`; `ring_mul f u c:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["ju"] []]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`; `q:B`]
    SUBRING_GENERATED_POWER_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d0:num`) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `a1:B->bool`; `x:B->bool`;
    `j:B`] LIFT_POINT_MONIC_STEP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "h2" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`SUC d0`; `ring_mul f j q:B`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `{j:B}`;
    `{ring_pow f (j:B) i | i <= d0}`; `j:B`; `q:B`]
   RING_SPAN_SETMUL_LEFT) THEN
  ASM_REWRITE_TAC[IN_SING] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
  MATCH_MP_TAC RING_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; ring_setmul; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `v:B` THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:B` (X_CHOOSE_THEN `x2:B`
   (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LT_SUC_LE; ring_pow]);;

let LIFT_POINT_RESIDUE_FINITE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        maximal_ideal (subring_generated f a1) x /\ h pu IN x
        ==> ?tb. FINITE tb /\ tb SUBSET a1 /\
                 !c. c IN a1
                     ==> ?e m. e IN ring_span (r,f) h tb /\ m IN x /\
                               c = ring_add f e m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_MONIC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `c0:B`
   (X_CHOOSE_THEN `m0:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "me")))))) THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 2 l; el 3 l]) THEN
  LFT_CHARTS_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  ABBREV_TAC `tb = ring_setmul f gj {ring_pow f (j:B) i | i <= e}` THEN
  SUBGOAL_THEN
   `!v:B. v IN tb <=> ?gx i. gx IN gj /\ i <= e /\
                            v = ring_mul f gx (ring_pow f j i)`
  (LABEL_TAC "tb") THENL
   [EXPAND_TAC "tb" THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:B. v IN tb ==> v IN a1` ASSUME_TAC THENL
   [USE_THEN "tb" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN ring_span (r,f) (h:A->B) tb ==> v IN a1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `tb:B->bool` THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "tb" THEN REWRITE_TAC[ring_setmul] THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LE];
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = {v:B | v IN a1 /\
                ?e' m. e' IN ring_span (r,f) (h:A->B) tb /\ m IN x /\
                       v = ring_add f e' m}` THEN
  SUBGOAL_THEN
   `!v:B. v IN tt <=>
          v IN a1 /\
          ?e' m. e' IN ring_span (r,f) (h:A->B) tb /\ m IN x /\
                 v = ring_add f e' m`
  (LABEL_TAC "tt") THENL
   [EXPAND_TAC "tt" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN ring_span (r,f) (h:A->B) tb ==> ring_mul f j v IN tt`
  (LABEL_TAC "js") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `tb:B->bool`;
      `{v:B | v IN ring_carrier f /\ ring_mul f j v IN tt}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN
    USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_TAC;
        MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
        REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
        MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `ea:B` (X_CHOOSE_THEN `m1:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))))))
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `eb:B` (X_CHOOSE_THEN `m2:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2")))))))) THEN
        MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
          [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC])
         [`(ea:B) IN a1`; `(eb:B) IN a1`] THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        CONJ_TAC THENL
         [LFT_MEM_AS
           `ring_add f (ring_mul f j v1) (ring_mul f j v2):B`;
          ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`ring_add f ea eb:B`; `ring_add f m1 m2:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "q2"] []];
        MAP_EVERY X_GEN_TAC [`c:A`; `v1:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `ea:B` (X_CHOOSE_THEN `m1:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))))))) THEN
        SUBGOAL_THEN `(ea:B) IN a1` ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        CONJ_TAC THENL
         [LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f j v1)`;
          ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_mul f ((h:A->B) c) ea`; `ring_mul f ((h:A->B) c) m1`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []];
        X_GEN_TAC `v:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        USE_THEN "tb" (fun th -> REWRITE_TAC[th]) THEN
        DISCH_THEN(X_CHOOSE_THEN `g0:B` (X_CHOOSE_THEN `i:num`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
        SUBGOAL_THEN `(c0:B) IN ring_carrier f` ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        ASM_CASES_TAC `i:num = e` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN
          MAP_EVERY EXISTS_TAC
           [`ring_mul f g0 c0:B`; `ring_mul f g0 m0:B`] THEN
          REPEAT CONJ_TAC THENL
           [MP_TAC(ISPECL
             [`r:A ring`; `f:B ring`; `h:A->B`; `gj:B->bool`;
              `{ring_pow f (j:B) i | i <= e}`; `g0:B`; `c0:B`]
             RING_SPAN_SETMUL_LEFT) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
            LFT_MEM_TAC;
            LFT_MEM_TAC;
            USE_THEN "me" (fun th ->
              LFT_RING_WITH [REWRITE_RULE[ring_pow] th])];
          MAP_EVERY EXISTS_TAC
           [`ring_mul f g0 (ring_pow f j (SUC i)):B`; `ring_0 f:B`] THEN
          REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
             [USE_THEN "tb" (fun th -> REWRITE_TAC[th]) THEN
              MAP_EVERY EXISTS_TAC [`g0:B`; `SUC i`] THEN
              ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
              LFT_MEM_TAC];
            LFT_MEM_TAC;
            REWRITE_TAC[ring_pow] THEN LFT_RING_WITH []]]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 f IN tt /\
    (!v1 v2:B. v1 IN tt /\ v2 IN tt ==> ring_add f v1 v2 IN tt) /\
    (!v:B. v IN tt ==> ring_neg f v IN tt) /\
    (!c v. c IN ring_carrier r /\ v IN tt
           ==> ring_mul f ((h:A->B) c) v IN tt) /\
    (!v:B. v IN tt ==> ring_mul f j v IN tt)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `ea:B` (X_CHOOSE_THEN `m1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `eb:B` (X_CHOOSE_THEN `m2:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_add f ea eb:B`; `ring_add f m1 m2:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "q2"] []];
      USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN X_GEN_TAC `v:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ea:B` (X_CHOOSE_THEN `m1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_neg f ea:B`; `ring_neg f m1:B`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_NEG THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []];
      USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY X_GEN_TAC [`c:A`; `v:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ea:B` (X_CHOOSE_THEN `m1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f ((h:A->B) c) ea`; `ring_mul f ((h:A->B) c) m1`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []];
      X_GEN_TAC `v:B` THEN
      USE_THEN "tt" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ea:B` (X_CHOOSE_THEN `m1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))))) THEN
      USE_THEN "js" (MP_TAC o SPEC `ea:B`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `eb:B` (X_CHOOSE_THEN `m2:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2")))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`eb:B`; `ring_add f m2 (ring_mul f j m1):B`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC;
        LFT_RING_LABELS ["q1"; "q2"] []]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`;
    `subring_generated f (IMAGE (h:A->B) (ring_carrier r) UNION {j})`;
    `f:B ring`; `gj:B->bool`; `tt:B->bool`] RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[I_THM] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `a1:B->bool`
    then REWRITE_TAC[th] else NO_TAC) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:B`; `v:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_ACTS THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `j:B`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[SUBSET] THEN
      USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `g0:B` THEN STRIP_TAC THEN
      USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`g0:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [USE_THEN "tb" (fun th -> REWRITE_TAC[th]) THEN
          MAP_EVERY EXISTS_TAC [`g0:B`; `0`] THEN
          ASM_REWRITE_TAC[LE_0; ring_pow] THEN LFT_RING_WITH [];
          FIRST_ASSUM ACCEPT_TAC];
        LFT_MEM_TAC;
        LFT_RING_WITH []]];
    REWRITE_TAC[SUBSET] THEN USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th ->
      X_GEN_TAC `c:B` THEN DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The local ring at a good point: ol = span tb + z ol (the quotient of a1   *)
(* by the ideal of the point is finite over r).                              *)
(* ------------------------------------------------------------------------- *)

let LIFT_POINT_LOCAL_MAXIMAL = prove
 (`!(f:B ring) p a x z m.
        field f /\ a subring_of f /\ p IN a /\ lift_good_point f p a (x,z) /\
        m IN x
        ==> ?be ga. be IN lift_point_local f a x /\
                    ga IN lift_point_local f a x /\
                    m = ring_add f (ring_mul f p be) (ring_mul f z ga)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lift_good_point] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 5; 8]) THEN
    LABEL_TAC "h3" (el 6 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`] LIFT_POINT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv"))) THEN
  USE_THEN "h3" (MP_TAC o SPEC `m:B`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `b:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "q1")))))))) THEN
  USE_THEN "inv" (MP_TAC o SPEC `t:B`) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ti")) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f c (ring_inv f t):B`; `ring_mul f b (ring_inv f t):B`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "ti"] []]);;

let LIFT_POINT_LOCAL_SPLIT = prove
 (`!r (f:B ring) (h:A->B) p a x z tb al.
        field f /\ a subring_of f /\ p IN a /\ lift_good_point f p a (x,z) /\
        (!c. c IN a
             ==> ?e m. e IN ring_span (r,f) h tb /\ m IN x /\
                       c = ring_add f e m) /\
        al IN lift_point_local f a x
        ==> ?e be ga. e IN ring_span (r,f) h tb /\
                      be IN lift_point_local f a x /\
                      ga IN lift_point_local f a x /\
                      al = ring_add f e
                            (ring_add f (ring_mul f p be) (ring_mul f z ga))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l; el 5 l] THEN
    LABEL_TAC "f0" (el 4 l)) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "un" (last l)) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`] LIFT_POINT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th))
   (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [lift_point_local] o
    check (fun th -> concl th = `(al:B) IN lift_point_local f a x`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)) THEN
  USE_THEN "un" (MP_TAC o SPEC `t:B`) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `m:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tu"))))) THEN
  USE_THEN "f0" (MP_TAC o SPEC `ring_mul f u (ring_mul f t al):B`) THEN
  (ANTS_TAC THENL [LFT_MEM_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (X_CHOOSE_THEN `m':B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ae"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[SUBSET] RING_SPAN_SUBSET)) THEN
  MP_TAC(ISPECL [`f:B ring`; `p:B`; `a:B->bool`; `x:B->bool`; `z:B`; `m':B`]
    LIFT_POINT_LOCAL_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `be1:B` (X_CHOOSE_THEN `ga1:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m1"))))) THEN
  MP_TAC(ISPECL [`f:B ring`; `p:B`; `a:B->bool`; `x:B->bool`; `z:B`; `m:B`]
    LIFT_POINT_LOCAL_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `be2:B` (X_CHOOSE_THEN `ga2:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m2"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`e:B`; `ring_sub f be1 (ring_mul f be2 al):B`;
    `ring_sub f ga1 (ring_mul f ga2 al):B`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_MEM_TAC;
    LFT_RING_LABELS ["tu"; "ae"; "m1"; "m2"] []]);;

let LIFT_POINT_LOCAL_KRULL = prove
 (`!(f:B ring) p a x z de.
        field f /\ a subring_of f /\ p IN a /\ ~(p = ring_0 f) /\
        lift_good_point f p a (x,z) /\
        noetherian_ring (subring_generated f a) /\ de IN a /\
        (!n. ?be ga. be IN lift_point_local f a x /\
                     ga IN lift_point_local f a x /\
                     de = ring_add f (ring_mul f (ring_pow f p n) be)
                                     (ring_mul f z ga))
        ==> de IN lift_point_ideal f a (x,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 5; 6]) THEN
    LABEL_TAC "dn" (el 7 l)) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`] LIFT_POINT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv"))) THEN
  MP_TAC(ISPECL [`f:B ring`; `p:B`; `a:B->bool`; `x:B->bool`; `z:B`]
    LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ilc" o last o CONJUNCTS) THEN
  ABBREV_TAC `ol = lift_point_local (f:B ring) a x` THEN
  ABBREV_TAC
   `cn = \n. {b:B | b IN a /\
                    ?mv nu. mv IN ol /\ nu IN ol /\
                            ring_mul f (ring_pow f p n) b =
                            ring_add f (ring_mul f de mv)
                                       (ring_mul f z nu)}` THEN
  SUBGOAL_THEN
   `!n b:B. b IN cn n <=>
            b IN a /\
            ?mv nu. mv IN ol /\ nu IN ol /\
                    ring_mul f (ring_pow f p n) b =
                    ring_add f (ring_mul f de mv) (ring_mul f z nu)`
  (LABEL_TAC "cn") THENL
   [EXPAND_TAC "cn" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN a` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `cn:num->B->bool`]
    SUBRING_IDEAL_CHAIN_STABLE) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[ring_submodule; SUBSET] THEN
    USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
        LFT_MEM_TAC;
        MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
        REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
        MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `mu1:B` (X_CHOOSE_THEN `nu1:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `mu2:B` (X_CHOOSE_THEN `nu2:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))))))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_add f mu1 mu2:B`; `ring_add f nu1 nu2:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "q2"] []];
        MAP_EVERY X_GEN_TAC [`c:B`; `x1:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `mu1:B` (X_CHOOSE_THEN `nu1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_mul f c mu1:B`; `ring_mul f c nu1:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []]];
      ALL_TAC] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `b:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `mu1:B` (X_CHOOSE_THEN `nu1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul f p mu1:B`; `ring_mul f p nu1:B`] THEN
    REWRITE_TAC[ring_pow] THEN REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num`
    (LABEL_TAC "st" o REWRITE_RULE[SUBSET])) THEN
  USE_THEN "dn" (MP_TAC o SPEC `SUC n0`) THEN
  DISCH_THEN(X_CHOOSE_THEN `be:B` (X_CHOOSE_THEN `ga:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "beo")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dq"))))) THEN
  USE_THEN "beo" MP_TAC THEN EXPAND_TAC "ol" THEN
  REWRITE_TAC[lift_point_local; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)) THEN
  USE_THEN "st" (MP_TAC o SPEC `ring_mul f s be:B`) THEN
  USE_THEN "cn" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`s:B`; `ring_neg f (ring_mul f s ga):B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["dq"] []];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mv:B` (X_CHOOSE_THEN `nu:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "muo")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bq")))) o CONJUNCT2) THEN
  USE_THEN "muo" MP_TAC THEN EXPAND_TAC "ol" THEN
  REWRITE_TAC[lift_point_local; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `ta = ring_sub f (ring_mul f t s)
                    (ring_mul f (ring_mul f t mv) p):B` THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `ta:B`
    then LABEL_TAC "tad" th else NO_TAC) THEN
  SUBGOAL_THEN `(ta:B) IN a /\ ~(ta IN x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "ta" THEN LFT_MEM_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul f t s:B IN x` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul f t s:B =
        ring_add f ta (ring_mul f (ring_mul f t mv) p)`
      SUBST1_TAC THENL
       [LFT_RING_LABELS ["tad"] []; LFT_MEM_TAC];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPEC `ta:B`) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ti")) THEN
  USE_THEN "ilc" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul f (ring_inv f ta)
     (ring_mul f t (ring_add f (ring_mul f p nu) (ring_mul f s ga))):B` THEN
  CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  LFT_RING_LABELS ["dq"; "bq"; "ti"; "tad"]
   [GEN_REWRITE_CONV I [CONJUNCT2 ring_pow] `ring_pow f (p:B) (SUC n0)`]);;

let LIFT_POINT_LOCAL_SPAN = prove
 (`!r (f:B ring) (h:A->B) pu a x z tb al.
        field f /\ ring_homomorphism (r,f) h /\ a subring_of f /\
        pu IN ring_carrier r /\ ~(h pu = ring_0 f) /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        ring_adic_limits r pu /\
        lift_good_point f (h pu) a (x,z) /\
        noetherian_ring (subring_generated f a) /\
        FINITE tb /\ tb SUBSET a /\
        (!c. c IN a
             ==> ?e m. e IN ring_span (r,f) h tb /\ m IN x /\
                       c = ring_add f e m) /\
        al IN lift_point_local f a x
        ==> ?s ga. s IN ring_span (r,f) h tb /\
                   ga IN lift_point_local f a x /\
                   al = ring_add f s (ring_mul f z ga)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12]) THEN
    LABEL_TAC "f0" (el 11 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l]) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`] LIFT_POINT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv"))) THEN
  SUBGOAL_THEN `(h:A->B) pu IN a /\ (z:B) IN a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ilc" o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!v. v IN ring_span (r,f) (h:A->B) tb ==> v IN a`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN lift_point_local f a x
        ==> ?e be ga. e IN ring_span (r,f) (h:A->B) tb /\
                      be IN lift_point_local f a x /\
                      ga IN lift_point_local f a x /\
                      v = ring_add f e
                           (ring_add f (ring_mul f (h pu) be)
                                       (ring_mul f z ga))`
  (LABEL_TAC "sp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LIFT_POINT_LOCAL_SPLIT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ol = lift_point_local (f:B ring) a x` THEN
  ABBREV_TAC `p = (h:A->B) pu` THEN
  MP_TAC(ISPECL
   [`\(n:num) (v:B). v IN ol`;
    `\(n:num) (v:B) (v':B).
        ?e ga. e IN ring_span (r,f) (h:A->B) tb /\ ga IN ol /\
               v = ring_add f e
                    (ring_add f (ring_mul f p v') (ring_mul f z ga))`;
    `al:B`] DEPENDENT_CHOICE_FIXED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    USE_THEN "sp" (MP_TAC o SPEC `v:B`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B` (X_CHOOSE_THEN `be:B`
     (X_CHOOSE_THEN `ga:B` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `be:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`e:B`; `ga:B`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `aq:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "a0")
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `eq:num->B` (X_CHOOSE_THEN `gq:num->B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec"))))) THEN
  MP_TAC(ISPECL
   [`(eq:num->B) 0`;
    `\(v:B) (k:num).
        ring_add f v
         (ring_mul f (ring_pow f p (SUC k)) ((eq:num->B) (SUC k)))`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xq:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "x0") (LABEL_TAC "xs"))) THEN
  SUBGOAL_THEN `!k. (xq:num->B) k IN ring_span (r,f) (h:A->B) tb`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_ADD THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "p" THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ?gk. gk IN ol /\
             al = ring_add f ((xq:num->B) k)
                   (ring_add f
                     (ring_mul f (ring_pow f p (SUC k)) (aq (SUC k)))
                     (ring_mul f z gk))`
  (LABEL_TAC "iv") THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `(gq:num->B) 0` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "rec" (fun rc -> USE_THEN "a0" (fun a0 ->
        USE_THEN "x0" (fun x0 ->
          LFT_RING_WITH
           [SPEC `0` rc; a0; x0;
            GEN_REWRITE_CONV I [CONJUNCT2 ring_pow]
             `ring_pow f (p:B) (SUC 0)`])));
      FIRST_X_ASSUM(X_CHOOSE_THEN `gk:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ik"))) THEN
      EXISTS_TAC
       `ring_add f gk
         (ring_mul f (ring_pow f p (SUC k)) ((gq:num->B) (SUC k))):B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      USE_THEN "rec" (fun rc -> USE_THEN "xs" (fun xs ->
        LFT_RING_LABELS ["ik"]
         [SPEC `SUC k` rc; SPEC `k:num` xs;
          GEN_REWRITE_CONV I [CONJUNCT2 ring_pow]
           `ring_pow f (p:B) (SUC(SUC k))`]))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `tb:B->bool`]
   RING_SPAN_ADIC_LIMIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `xq:num->B`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN EXISTS_TAC `(eq:num->B) (SUC k)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim"))) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `(al:B) IN ol` then
      FIRST_ASSUM(fun ab ->
        if is_eq(concl ab) && rand(concl ab) = `ol:B->bool`
        then MP_TAC(REWRITE_RULE[lift_point_local; IN_ELIM_THM]
                     (SUBS[SYM ab] th))
        else NO_TAC)
    else NO_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_mul f t0 (ring_sub f al s):B IN lift_point_ideal f a (x,z)`
  MP_TAC THENL
   [MATCH_MP_TAC LIFT_POINT_LOCAL_KRULL THEN EXISTS_TAC `p:B` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [LFT_MEM_AS `ring_sub f (ring_mul f t0 al) (ring_mul f t0 s):B`;
      ALL_TAC] THEN
    INDUCT_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_mul f t0 (ring_sub f al s):B`; `ring_0 f:B`] THEN
      REWRITE_TAC[ring_pow] THEN REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      USE_THEN "iv" (X_CHOOSE_THEN `gk:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ik")) o SPEC `n:num`) THEN
      USE_THEN "lim" (X_CHOOSE_THEN `y:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sk")) o SPEC `n:num`) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f t0 (ring_sub f ((aq:num->B) (SUC n)) y):B`;
        `ring_mul f t0 gk:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["ik"; "sk"] []]];
    ALL_TAC] THEN
  USE_THEN "ilc" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `al':B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dz")) o CONJUNCT2) THEN
  USE_THEN "inv" (MP_TAC o SPEC `t0:B`) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ti")) THEN
  MAP_EVERY EXISTS_TAC [`s:B`; `ring_mul f (ring_inv f t0) al':B`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["dz"; "ti"] []]);;

let LIFT_POINT_QUOTIENT = prove
 (`!r (f:B ring) (h:A->B) pu a x z tb.
        field f /\ ring_homomorphism (r,f) h /\ a subring_of f /\
        pu IN ring_carrier r /\ ~(h pu = ring_0 f) /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        ring_adic_limits r pu /\
        lift_good_point f (h pu) a (x,z) /\
        noetherian_ring (subring_generated f a) /\
        FINITE tb /\ tb SUBSET a /\
        (!c. c IN a
             ==> ?e m. e IN ring_span (r,f) h tb /\ m IN x /\
                       c = ring_add f e m)
        ==> (!c. c IN a
                 ==> ?s i. s IN ring_span (r,f) h tb /\
                           i IN lift_point_ideal f a (x,z) /\
                           c = ring_add f s i) /\
            (!y. y IN x
                 ==> ?i b. i IN lift_point_ideal f a (x,z) /\ b IN a /\
                           y = ring_add f i (ring_mul f (h pu) b)) /\
            (!t. t IN a /\ ~(t IN x)
                 ==> ?u i. u IN a /\ i IN lift_point_ideal f a (x,z) /\
                           ring_mul f t u = ring_add f (ring_1 f) i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!al. al IN lift_point_local f a x
         ==> ?s ga. s IN ring_span (r,f) (h:A->B) tb /\
                    ga IN lift_point_local f a x /\
                    al = ring_add f s (ring_mul f z ga)`
  (LABEL_TAC "ls") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LIFT_POINT_LOCAL_SPAN THEN
    EXISTS_TAC `pu:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i l) [0; 1; 2; 3; 4; 5; 7; 10])) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l] THEN
    LABEL_TAC "h3" (el 3 l)) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`] LIFT_POINT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th))
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv"))) THEN
  SUBGOAL_THEN `(h:A->B) pu IN a /\ (z:B) IN a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ilc" o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!v. v IN ring_span (r,f) (h:A->B) tb ==> v IN a`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ilc" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    USE_THEN "ls" (MP_TAC o SPEC `c:B`) THEN
    (ANTS_TAC THENL [LFT_MEM_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `ga:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ce"))))) THEN
    MAP_EVERY EXISTS_TAC [`s:B`; `ring_mul f z ga:B`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN `ring_mul f z ga:B = ring_sub f c s` SUBST1_TAC THENL
       [LFT_RING_LABELS ["ce"] []; LFT_MEM_TAC];
      EXISTS_TAC `ga:B` THEN ASM_REWRITE_TAC[];
      USE_THEN "ce" ACCEPT_TAC];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "h3" (MP_TAC o SPEC `y:B`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `c:B`
     (X_CHOOSE_THEN `b:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "q1")))))))) THEN
    USE_THEN "inv" (MP_TAC o SPEC `t:B`) THEN
    (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ti")) THEN
    USE_THEN "ls" (MP_TAC o SPEC `ring_mul f c (ring_inv f t):B`) THEN
    (ANTS_TAC THENL [LFT_MEM_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `ga:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ae"))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_sub f y (ring_mul f ((h:A->B) pu) s):B`; `s:B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      EXISTS_TAC
       `ring_add f (ring_mul f ((h:A->B) pu) ga)
                   (ring_mul f b (ring_inv f t)):B` THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "ti"; "ae"] []];
      LFT_MEM_TAC;
      LFT_RING_WITH []];
    X_GEN_TAC `t:B` THEN STRIP_TAC THEN
    USE_THEN "inv" (MP_TAC o SPEC `t:B`) THEN
    (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ti")) THEN
    USE_THEN "ls" (MP_TAC o SPEC `ring_inv f t:B`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `ga:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ie"))))) THEN
    MAP_EVERY EXISTS_TAC
     [`s:B`; `ring_sub f (ring_mul f t s) (ring_1 f):B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_TAC;
      EXISTS_TAC `ring_neg f (ring_mul f t ga):B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["ti"; "ie"] []];
      LFT_RING_WITH []]]);;

(* ------------------------------------------------------------------------- *)
(* Invertibility from one local generator: q an ideal of a, ze in q, v in    *)
(* the dual of q and ze v a unit modulo q.                                   *)
(* ------------------------------------------------------------------------- *)

let INVERTIBLE_DUAL_WITNESS = prove
 (`!r f (h:A->B) a q ze v ta i.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        ring_submodule f a q /\ (!y. y IN q ==> y IN a) /\
        ze IN q /\ v IN ring_carrier f /\
        (!y. y IN q ==> ring_mul f v y IN a) /\
        ta IN a /\ i IN q /\
        ring_mul f (ring_mul f ze v) ta = ring_add f (ring_1 f) i
        ==> chart_invertible (r,f) h a
             (q,{v | v IN ring_carrier f /\
                     !y. y IN q ==> ring_mul f v y IN a})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 5; 6; 7; 8])
    THEN LABEL_TAC "un" (el 9 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  ABBREV_TAC
   `qv = {v:B | v IN ring_carrier f /\
                !y. y IN q ==> ring_mul f v y IN a}` THEN
  SUBGOAL_THEN
   `!v:B. v IN qv <=>
          v IN ring_carrier f /\ !y. y IN q ==> ring_mul f v y IN a`
  (LABEL_TAC "qv") THENL
   [EXPAND_TAC "qv" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!v y:B. v IN qv /\ y IN q ==> ring_mul f v y IN a`
  ASSUME_TAC THENL
   [USE_THEN "qv" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:B. v IN qv ==> v IN ring_carrier f` ASSUME_TAC THENL
   [USE_THEN "qv" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `(v:B) IN qv /\ ring_1 f IN qv` STRIP_ASSUME_TAC THENL
   [USE_THEN "qv" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC;
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN LFT_MEM_AS `y:B`];
    ALL_TAC] THEN
  REWRITE_TAC[chart_invertible] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_submodule f a (qv:B->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_submodule; SUBSET] THEN
    USE_THEN "qv" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      LFT_MEM_TAC;
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      LFT_MEM_AS `ring_add f (ring_mul f v1 y) (ring_mul f v2 y):B`;
      MAP_EVERY X_GEN_TAC [`c:B`; `v1:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      LFT_MEM_AS `ring_mul f c (ring_mul f v1 y):B`];
    ALL_TAC] THEN
  LFT_SUBMODULE_FOR `qv:B->bool` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `v1:B`] THEN STRIP_TAC THEN
    LFT_MEM_AS `ring_mul f v1 y:B`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 f:B =
    ring_add f (ring_mul f ze (ring_mul f ta v))
               (ring_mul f (ring_neg f i) (ring_1 f))`
  SUBST1_TAC THENL [LFT_RING_LABELS ["un"] []; ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_SPAN_INC THEN
  (CONJ_TAC THENL [ALL_TAC; LFT_MEM_TAC]) THEN
  REWRITE_TAC[ring_setmul; IN_ELIM_THM] THENL
   [MAP_EVERY EXISTS_TAC [`ze:B`; `ring_mul f ta v:B`];
    MAP_EVERY EXISTS_TAC [`ring_neg f i:B`; `ring_1 f:B`]] THEN
  REWRITE_TAC[] THEN CONJ_TAC THEN LFT_MEM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The ideal of a good point is invertible on its chart.                     *)
(* ------------------------------------------------------------------------- *)

let LIFT_POINT_IDEAL_UNIFORM = prove
 (`!(f:B ring) p a x z.
        field f /\ a subring_of f /\ p IN a /\ ~(p = ring_0 f) /\
        lift_good_point f p a (x,z) /\
        noetherian_ring (subring_generated f a)
        ==> ?t0. t0 IN a /\ ~(t0 IN x) /\
                 !y. y IN lift_point_ideal f a (x,z)
                     ==> ?b. b IN a /\ ring_mul f t0 y = ring_mul f b z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `p:B`; `a:B->bool`; `x:B->bool`; `z:B`]
    LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l]) THEN
  MP_TAC(ISPECL [`f:B ring`; `a:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!s t:B. s IN a /\ ~(s IN x) /\ t IN a /\ ~(t IN x)
            ==> ~(ring_mul f s t IN x)`
  (LABEL_TAC "pr") THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN a` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a:B->bool`; `lift_point_ideal (f:B ring) a (x,z)`]
   SUBRING_IDEAL_FINITE_GENERATORS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->bool`
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "min")))) THEN
  SUBGOAL_THEN
   `!s'. FINITE s'
         ==> s' SUBSET lift_point_ideal (f:B ring) a (x,z)
             ==> ?t0. t0 IN a /\ ~(t0 IN x) /\
                      !y. y IN s'
                          ==> ?b. b IN a /\
                                  ring_mul f t0 y = ring_mul f b z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_1 f:B` THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y0:B`; `s':B->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") (K ALL_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[lift_point_ideal; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `b0:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q0"))))))) THEN
    REMOVE_THEN "ih" MP_TAC THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t1:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1")))) THEN
    EXISTS_TAC `ring_mul f t1 t:B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "pr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [EXISTS_TAC `ring_mul f t1 b0:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["q0"] []];
      USE_THEN "t1" (MP_TAC o SPEC `y:B`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))) THEN
      SUBGOAL_THEN `(y:B) IN a` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      EXISTS_TAC `ring_mul f t b:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []]];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sg:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t0")))) THEN
  EXISTS_TAC `t0:B` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "min" (MP_TAC o SPEC
   `{y:B | y IN a /\ ?b. b IN a /\ ring_mul f t0 y = ring_mul f b z}`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      USE_THEN "t0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]] THEN
  REWRITE_TAC[ring_submodule; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
    LFT_MEM_TAC;
    EXISTS_TAC `ring_0 f:B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH []];
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b2:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_add f b1 b2:B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "q2"] []];
    MAP_EVERY X_GEN_TAC [`c:B`; `x1:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    EXISTS_TAC `ring_mul f c b1:B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []]]);;

let LIFT_POINT_FACTS = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z)
        ==> noetherian_ring (subring_generated f a1) /\
            (?tb. FINITE tb /\ tb SUBSET a1 /\
                  !c. c IN a1
                      ==> ?s i. s IN ring_span (r,f) h tb /\
                                i IN lift_point_ideal f a1 (x,z) /\
                                c = ring_add f s i) /\
            (!y. y IN x
                 ==> ?i b. i IN lift_point_ideal f a1 (x,z) /\ b IN a1 /\
                           y = ring_add f i (ring_mul f (h pu) b)) /\
            (!t. t IN a1 /\ ~(t IN x)
                 ==> ?u i. u IN a1 /\ i IN lift_point_ideal f a1 (x,z) /\
                           ring_mul f t u = ring_add f (ring_1 f) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LIFT_CHARTS_NOETHERIAN) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `x:B->bool`] LIFT_POINT_RESIDUE_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `a1:B->bool`; `x:B->bool`;
    `z:B`; `tb:B->bool`] LIFT_POINT_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lift_charts]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `tb:B->bool` THEN ASM_REWRITE_TAC[]);;

let LIFT_POINT_IDEAL_INVERTIBLE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z)
        ==> chart_invertible (r,f) h a1
             (lift_point_ideal f a1 (x,z),
              {v | v IN ring_carrier f /\
                   !y. y IN lift_point_ideal f a1 (x,z)
                       ==> ring_mul f v y IN a1})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f3" o last o CONJUNCTS))
  THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 2 l]) THEN
  LFT_CHARTS_TAC THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    ASSUME_TAC(el 0 l)) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l]) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t0")))) THEN
  USE_THEN "f3" (MP_TAC o SPEC `t0:B`) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `i:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tu"))))) THEN
  SUBGOAL_THEN
   `!y:B. y IN lift_point_ideal f a1 (x,z) ==> y IN a1`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier f /\ ring_inv f z IN ring_carrier f /\
    ring_mul f z (ring_inv f z) = ring_1 f`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "zi"))) THENL
   [SUBGOAL_THEN `(z:B) IN ring_carrier f` ASSUME_TAC THENL
     [LFT_MEM_TAC; ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]];
    ALL_TAC] THEN
  MATCH_MP_TAC INVERTIBLE_DUAL_WITNESS THEN
  MAP_EVERY EXISTS_TAC
   [`z:B`; `ring_mul f t0 (ring_inv f z):B`; `u:B`; `i:B`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "t0" (MP_TAC o SPEC `y:B`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))) THEN
    SUBGOAL_THEN
     `ring_mul f (ring_mul f t0 (ring_inv f z)) y:B = b`
    SUBST1_TAC THENL
     [LFT_RING_LABELS ["q1"; "zi"] []; FIRST_ASSUM ACCEPT_TAC];
    LFT_RING_LABELS ["tu"; "zi"] []]);;

(* ------------------------------------------------------------------------- *)
(* The second chart: a monic relation for j modulo the ideal of the point,   *)
(* and a12 = a2 + (ideal of the point) a12.                                  *)
(* ------------------------------------------------------------------------- *)

let LIFT_POINT_MONIC_IDEAL = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z)
        ==> ?n c i. c IN ring_span (r,f) h {ring_pow f j m | m <= n} /\
                    i IN lift_point_ideal f a1 (x,z) /\
                    ring_pow f j (SUC n) = ring_add f c i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_FACTS) THEN
  DISCH_THEN(fun th ->
    X_CHOOSE_THEN `tb:B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1")))
     (el 1 (CONJUNCTS th))) THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 2 l]) THEN
  LFT_CHARTS_TAC THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    ASSUME_TAC(el 0 l)) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 1 l]) THEN
  ABBREV_TAC `il = lift_point_ideal (f:B ring) a1 (x,z)` THEN
  LFT_SUBMODULE_FOR `il:B->bool` THEN
  SUBGOAL_THEN `!y:B. y IN il ==> y IN a1` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k l. k <= l
          ==> ring_span (r,f) (h:A->B) {ring_pow f j m | m <= k} SUBSET
              ring_span (r,f) h {ring_pow f j m | m <= l}`
  (LABEL_TAC "mono") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k v. v IN ring_span (r,f) (h:A->B) {ring_pow f j m | m <= k}
          ==> v IN a1`
  (LABEL_TAC "plr") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC RING_SPAN_MINIMAL THEN REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN ring_span (r,f) (h:A->B) tb ==> v IN a1`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `pw = \k (e:B). ?q i. q IN ring_span (r,f) (h:A->B)
                               {ring_pow f j m | m <= k} /\
                         i IN il /\ e = ring_add f q i` THEN
  SUBGOAL_THEN
   `!k l (e:B). k <= l /\ pw k e ==> pw l e`
  (LABEL_TAC "pm") THENL
   [EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`q:B`; `i:B`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `nn = {e:B | e IN ring_span (r,f) (h:A->B) tb /\
                ?k. (pw:num->B->bool) k e}` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `tb:B->bool`; `nn:B->bool`]
   NOETHERIAN_RING_SPAN_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "nn" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      SIMP_TAC[];
      REWRITE_TAC[RING_SPAN_0];
      EXISTS_TAC `0` THEN EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k2:num`))) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `k1 + k2:num` THEN
      SUBGOAL_THEN
       `(pw:num->B->bool) (k1 + k2) x1 /\ pw (k1 + k2) x2`
      MP_TAC THENL
       [CONJ_TAC THEN USE_THEN "pm" MATCH_MP_TAC THENL
         [EXISTS_TAC `k1:num`; EXISTS_TAC `k2:num`] THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        ALL_TAC] THEN
      EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q1:B` (X_CHOOSE_THEN `i1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")))))
       (X_CHOOSE_THEN `q2:B` (X_CHOOSE_THEN `i2:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")))))) THEN
      USE_THEN "plr" (fun plr -> EVERY_ASSUM(fun th ->
        try ASSUME_TAC(MATCH_MP plr th) with Failure _ -> ALL_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`ring_add f q1 q2:B`; `ring_add f i1 i2:B`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC; LFT_RING_LABELS ["e1"; "e2"] []];
      MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `k1:num` (LABEL_TAC "p1")))) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `k1:num` THEN REMOVE_THEN "p1" MP_TAC THEN
      EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `q1:B` (X_CHOOSE_THEN `i1:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))))) THEN
      USE_THEN "plr" (fun plr -> EVERY_ASSUM(fun th ->
        try ASSUME_TAC(MATCH_MP plr th) with Failure _ -> ALL_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f ((h:A->B) c) q1`; `ring_mul f ((h:A->B) c) i1`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[];
        LFT_MEM_TAC; LFT_RING_LABELS ["e1"] []]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tg:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tn") (LABEL_TAC "sn" o SYM)))) THEN
  MP_TAC(ISPECL
   [`\(e:B) (k:num). (pw:num->B->bool) k e`; `tg:B->bool`]
   FINITE_UNIFORM_EXPONENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:B` THEN DISCH_TAC THEN
      USE_THEN "tn" (MP_TAC o SPEC `e:B` o REWRITE_RULE[SUBSET]) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      EXPAND_TAC "nn" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "pm" MATCH_MP_TAC THEN
      EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `n0:num` (LABEL_TAC "un"))] THEN
  SUBGOAL_THEN `!e:B. e IN nn ==> (pw:num->B->bool) n0 e`
  (LABEL_TAC "nm") THENL
   [USE_THEN "sn" SUBST1_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET {e:B | P e} ==> !e. e IN s ==> P e`) THEN
    MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q1:B` (X_CHOOSE_THEN `i1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
       (X_CHOOSE_THEN `q2:B` (X_CHOOSE_THEN `i2:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      USE_THEN "plr" (fun plr -> EVERY_ASSUM(fun th ->
        try ASSUME_TAC(MATCH_MP plr th) with Failure _ -> ALL_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`ring_add f q1 q2:B`; `ring_add f i1 i2:B`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC; LFT_RING_WITH []];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `q1:B` (X_CHOOSE_THEN `i1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      USE_THEN "plr" (fun plr -> EVERY_ASSUM(fun th ->
        try ASSUME_TAC(MATCH_MP plr th) with Failure _ -> ALL_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f ((h:A->B) c) q1`; `ring_mul f ((h:A->B) c) i1`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[];
        LFT_MEM_TAC; LFT_RING_WITH []];
      X_GEN_TAC `e:B` THEN STRIP_TAC THEN
      USE_THEN "un" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "f1" (MP_TAC o SPEC `ring_pow f j (SUC n0):B`) THEN
  (ANTS_TAC THENL [LFT_MEM_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (X_CHOOSE_THEN `i0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "je"))))) THEN
  SUBGOAL_THEN `(e:B) IN a1` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "nm" (MP_TAC o SPEC `e:B`) THEN ANTS_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `SUC n0` THEN EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_pow f j (SUC n0):B`; `ring_neg f i0:B`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `SUC n0` THEN
        REWRITE_TAC[LE_REFL];
        LFT_MEM_TAC];
      LFT_MEM_TAC;
      LFT_RING_LABELS ["je"] []];
    ALL_TAC] THEN
  EXPAND_TAC "pw" THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B` (X_CHOOSE_THEN `i:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))))) THEN
  USE_THEN "plr" (fun plr -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP plr)) THEN
  MAP_EVERY EXISTS_TAC [`n0:num`; `q:B`; `ring_add f i i0:B`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["je"; "eq"] []]);;

let LIFT_CHARTS_EXTEND_IDEAL = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 q.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_submodule f a1 q /\ (!y. y IN q ==> y IN a1)
        ==> ring_submodule f a12
             {v | v IN a12 /\ ?e. ring_mul f (ring_pow f j e) v IN q} /\
            (!y. y IN q
                 ==> y IN {v | v IN a12 /\
                               ?e. ring_mul f (ring_pow f j e) v IN q}) /\
            ring_submodule f a2
             {v | v IN a2 /\ ?e. ring_mul f (ring_pow f j e) v IN q} /\
            (!y. y IN q
                 ==> ?k. ring_mul f (ring_pow f w k) y IN
                         {v | v IN a2 /\
                              ?e. ring_mul f (ring_pow f j e) v IN q})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LFT_CHARTS_TAC THEN
  LFT_SUBMODULE_TAC THEN
  REWRITE_TAC[ring_submodule; SUBSET; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!c v e. c IN a12 /\ v IN a12 /\ ring_mul f (ring_pow f j e) v IN q
            ==> ?e'. ring_mul f (ring_pow f j e') (ring_mul f c v):B IN q`
  (LABEL_TAC "mu") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?k. ring_mul f (ring_pow f j k) (c:B) IN a1`
    (X_CHOOSE_TAC `k:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `k + e:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f j (k + e)) (ring_mul f c v):B =
      ring_mul f (ring_mul f (ring_pow f j k) c)
                 (ring_mul f (ring_pow f j e) v)`
    SUBST1_TAC THENL
     [LFT_RING_WITH [LFT_POW_ADD_THM `j:B` `k:num` `e:num`]; LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v1 v2 ea eb.
        v1 IN a12 /\ v2 IN a12 /\
        ring_mul f (ring_pow f j ea) v1 IN q /\
        ring_mul f (ring_pow f j eb) v2 IN q
        ==> ?e'. ring_mul f (ring_pow f j e') (ring_add f v1 v2):B IN q`
  (LABEL_TAC "ad") THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `ea + eb:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f j (ea + eb)) (ring_add f v1 v2):B =
      ring_add f
       (ring_mul f (ring_pow f j eb) (ring_mul f (ring_pow f j ea) v1))
       (ring_mul f (ring_pow f j ea) (ring_mul f (ring_pow f j eb) v2))`
    SUBST1_TAC THENL
     [LFT_RING_WITH [LFT_POW_ADD_THM `j:B` `ea:num` `eb:num`];
      LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `?e. ring_mul f (ring_pow f j e) (ring_0 f):B IN q`
  (LABEL_TAC "ze") THENL
   [EXISTS_TAC `0` THEN LFT_MEM_AS `ring_0 f:B`; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
    LFT_MEM_TAC;
    USE_THEN "ze" ACCEPT_TAC;
    REPEAT STRIP_TAC THENL
     [LFT_MEM_TAC; USE_THEN "ad" MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    REPEAT STRIP_TAC THENL
     [LFT_MEM_TAC; USE_THEN "mu" MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    EXISTS_TAC `0` THEN LFT_MEM_AS `y:B`;
    REPEAT STRIP_TAC THEN LFT_MEM_TAC;
    LFT_MEM_TAC;
    USE_THEN "ze" ACCEPT_TAC;
    REPEAT STRIP_TAC THENL
     [LFT_MEM_TAC;
      USE_THEN "ad" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`e:num`; `e':num`] THEN
      REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC)];
    REPEAT STRIP_TAC THENL
     [LFT_MEM_TAC;
      USE_THEN "mu" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
      REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC)];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?k. ring_mul f (ring_pow f w k) (y:B) IN a2`
    (X_CHOOSE_TAC `k:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
    EXISTS_TAC `k:num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `k:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f j k) (ring_mul f (ring_pow f w k) y):B = y`
    SUBST1_TAC THENL
     [LFT_RING_WITH [LFT_JW_THM `k:num`]; FIRST_ASSUM ACCEPT_TAC]]);;

let LIFT_POINT_OVERLAP = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z al.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z) /\ al IN a12
        ==> ?y io. y IN a2 /\
                   io IN {v | v IN a12 /\
                              ?e. ring_mul f (ring_pow f j e) v IN
                                  lift_point_ideal f a1 (x,z)} /\
                   al = ring_add f y io`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 3 l) THEN
    ASSUME_TAC(CONJ (el 0 l) (CONJ (el 1 l) (el 2 l)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_FACTS) THEN
  DISCH_THEN(fun th ->
    X_CHOOSE_THEN `tb:B->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f1")))
     (el 1 (CONJUNCTS th))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_MONIC_IDEAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c0:B`
   (X_CHOOSE_THEN `i0:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mo")))))) THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in
    if length l = 3 then MAP_EVERY ASSUME_TAC [el 0 l; el 0 l; el 2 l]
    else NO_TAC) THEN
  LFT_CHARTS_TAC THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    ASSUME_TAC(el 0 l)) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 1 l]) THEN
  ABBREV_TAC `il = lift_point_ideal (f:B ring) a1 (x,z)` THEN
  LFT_SUBMODULE_FOR `il:B->bool` THEN
  SUBGOAL_THEN `!y:B. y IN il ==> y IN a1` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `il:B->bool`] LIFT_CHARTS_EXTEND_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `i12 = {v:B | v IN a12 /\ ?e. ring_mul f (ring_pow f j e) v IN il}` THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 1 l]) THEN
  LFT_SUBMODULE_FOR `i12:B->bool` THEN
  SUBGOAL_THEN
   `!v:B. v IN i12 <=>
          v IN a12 /\ ?e. ring_mul f (ring_pow f j e) v IN il`
  (LABEL_TAC "i12") THENL
   [EXPAND_TAC "i12" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!v:B. v IN i12 ==> v IN a12` ASSUME_TAC THENL
   [USE_THEN "i12" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  ABBREV_TAC
   `tt = {v:B | v IN a12 /\
                ?y io. y IN a2 /\ io IN i12 /\ v = ring_add f y io}` THEN
  SUBGOAL_THEN
   `!v:B. v IN tt <=>
          v IN a12 /\ ?y io. y IN a2 /\ io IN i12 /\ v = ring_add f y io`
  (LABEL_TAC "tt") THENL
   [EXPAND_TAC "tt" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v:B. v IN a2 ==> v IN tt) /\ (!v:B. v IN i12 ==> v IN tt) /\
    (!v1 v2:B. v1 IN tt /\ v2 IN tt ==> ring_add f v1 v2 IN tt) /\
    (!v1 v2:B. v1 IN tt /\ v2 IN tt ==> ring_mul f v1 v2 IN tt)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`v:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      X_GEN_TAC `v:B` THEN DISCH_TAC THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `v:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `y1:B` (X_CHOOSE_THEN `o1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `y2:B` (X_CHOOSE_THEN `o2:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_add f y1 y2:B`; `ring_add f o1 o2:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "q2"] []];
      MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `y1:B` (X_CHOOSE_THEN `o1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `y2:B` (X_CHOOSE_THEN `o2:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f y1 y2:B`;
        `ring_add f (ring_mul f y1 o2)
          (ring_add f (ring_mul f y2 o1) (ring_mul f o1 o2)):B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "q2"] []]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:B. v IN tt ==> v IN a12` ASSUME_TAC THENL
   [USE_THEN "tt" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `(c0:B) IN ring_carrier f` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `{ring_pow f (j:B) m | m <= n}`]
     RING_SPAN_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B) IN tt` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!v. v IN ring_span (r,f) (h:A->B) {ring_pow f j m | m <= n}
          ==> ring_mul f (ring_pow f w n) v IN a2`
    (LABEL_TAC "ca") THENL
     [MP_TAC(ISPECL
       [`h:A->B`; `r:A ring`; `f:B ring`; `{ring_pow f (j:B) m | m <= n}`;
        `{v:B | v IN ring_carrier f /\
                ring_mul f (ring_pow f w n) v IN a2}`]
       RING_SPAN_MINIMAL) THEN
      REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_0 f:B`;
          MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN STRIP_TAC THEN
          CONJ_TAC THENL
           [LFT_MEM_TAC;
            LFT_MEM_AS
             `ring_add f (ring_mul f (ring_pow f w n) v1)
                         (ring_mul f (ring_pow f w n) v2):B`];
          MAP_EVERY X_GEN_TAC [`c:A`; `v1:B`] THEN STRIP_TAC THEN
          CONJ_TAC THENL
           [LFT_MEM_TAC;
            LFT_MEM_AS
             `ring_mul f ((h:A->B) c) (ring_mul f (ring_pow f w n) v1)`];
          X_GEN_TAC `v:B` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC)))
          THEN
          REWRITE_TAC[LE_EXISTS] THEN
          DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_mul f (ring_pow f w (m + d)) (ring_pow f j m):B =
            ring_pow f w d`
          SUBST1_TAC THENL
           [LFT_RING_WITH
             [LFT_POW_ADD_THM `w:B` `m:num` `d:num`; LFT_JW_THM `m:num`];
            LFT_MEM_TAC]];
        SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f (ring_pow f w n) c0:B`;
      `ring_mul f (ring_pow f w n) i0:B`] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "ca" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "i12" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN EXISTS_TAC `n:num` THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f j n) (ring_mul f (ring_pow f w n) i0):B = i0`
      SUBST1_TAC THENL
       [LFT_RING_WITH [LFT_JW_THM `n:num`]; FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "mo" (fun th ->
        LFT_RING_WITH [REWRITE_RULE[ring_pow] th; LFT_JW_THM `n:num`])];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_pow f (j:B) m IN tt` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN ring_span (r,f) (h:A->B) tb ==> v IN tt`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `t:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(t:B) IN a1` ASSUME_TAC THENL
       [UNDISCH_TAC `(tb:B->bool) SUBSET a1` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `?m. ring_mul f (ring_pow f w m) (t:B) IN a2`
      (X_CHOOSE_TAC `m:num`) THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `t:B = ring_mul f (ring_pow f j m) (ring_mul f (ring_pow f w m) t)`
      SUBST1_TAC THENL
       [LFT_RING_WITH [LFT_JW_THM `m:num`]; LFT_MEM_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:B. b IN a1 ==> b IN tt` ASSUME_TAC THENL
   [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    USE_THEN "f1" (MP_TAC o SPEC `b:B`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B` (X_CHOOSE_THEN `i:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    LFT_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?k. ring_mul f (ring_pow f j k) (al:B) IN a1`
  (X_CHOOSE_TAC `k:num`) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(al:B) IN tt` MP_TAC THENL
   [SUBGOAL_THEN
     `al:B = ring_mul f (ring_pow f w k) (ring_mul f (ring_pow f j k) al)`
    SUBST1_TAC THENL
     [LFT_RING_WITH [LFT_JW_THM `k:num`]; LFT_MEM_TAC];
    USE_THEN "tt" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The ideal of the point on the second chart is invertible.                 *)
(* ------------------------------------------------------------------------- *)

let LIFT_POINT_IDEAL_INVERTIBLE2 = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z)
        ==> chart_invertible (r,f) h a2
             ({v | v IN a2 /\
                   ?e. ring_mul f (ring_pow f j e) v IN
                       lift_point_ideal f a1 (x,z)},
              {v | v IN ring_carrier f /\
                   !y. y IN {v | v IN a2 /\
                                 ?e. ring_mul f (ring_pow f j e) v IN
                                     lift_point_ideal f a1 (x,z)}
                       ==> ring_mul f v y IN a2})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_FACTS) THEN
  DISCH_THEN(LABEL_TAC "f3" o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!al:B. al IN a12
           ==> ?y io. y IN a2 /\
                      io IN {v | v IN a12 /\
                                 ?e. ring_mul f (ring_pow f j e) v IN
                                     lift_point_ideal f a1 (x,z)} /\
                      al = ring_add (f:B ring) y io`
  (LABEL_TAC "uu") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LIFT_POINT_OVERLAP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `pu:A`; `w:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 0 l; el 2 l]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LIFT_CHARTS_NOETHERIAN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LIFT_CHARTS_NOETHERIAN o
    MATCH_MP LIFT_CHARTS_SYM) THEN
  LFT_CHARTS_TAC THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    ASSUME_TAC(el 0 l)) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l; el 3 l]) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t0")))) THEN
  ABBREV_TAC `il = lift_point_ideal (f:B ring) a1 (x,z)` THEN
  LFT_SUBMODULE_FOR `il:B->bool` THEN
  SUBGOAL_THEN `!y:B. y IN il ==> y IN a1` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `il:B->bool`] LIFT_CHARTS_EXTEND_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `i12 = {v:B | v IN a12 /\ ?e. ring_mul f (ring_pow f j e) v IN il}` THEN
  ABBREV_TAC
   `i2 = {v:B | v IN a2 /\ ?e. ring_mul f (ring_pow f j e) v IN il}` THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l])
  THEN
  LFT_SUBMODULE_FOR `i12:B->bool` THEN LFT_SUBMODULE_FOR `i2:B->bool` THEN
  SUBGOAL_THEN
   `(!v:B. v IN i12 ==> v IN a12) /\
    (!v:B. v IN i12 ==> ?e. ring_mul f (ring_pow f j e) v IN il) /\
    (!v:B e. v IN a12 /\ ring_mul f (ring_pow f j e) v IN il
             ==> v IN i12) /\
    (!v:B. v IN i2 ==> v IN a2) /\
    (!v:B. v IN i2 ==> ?e. ring_mul f (ring_pow f j e) v IN il) /\
    (!v:B e. v IN a2 /\ ring_mul f (ring_pow f j e) v IN il ==> v IN i2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["i12"; "i2"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`; `i2:B->bool`]
    SUBRING_IDEAL_FINITE_GENERATORS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sg")))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  MP_TAC(ISPECL
   [`\(gx:B) (k:num).
        gx IN a2 /\
        ?b. b IN a12 /\
            ring_mul f t0 (ring_mul f (ring_pow f j k) gx) = ring_mul f b z`;
    `sg:B->bool`] FINITE_UNIFORM_EXPONENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `gx:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(gx:B) IN i2` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(gx:B) IN a2` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `?e. ring_mul f (ring_pow f j e) (gx:B) IN il`
      (X_CHOOSE_TAC `e:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "t0" (MP_TAC o SPEC `ring_mul f (ring_pow f j e) (gx:B)`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `e:num` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `b:B` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`gx:B`; `k:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:B`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_mul f j (b:B)` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      REWRITE_TAC[ring_pow] THEN LFT_RING_LABELS ["eq"] []];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num` (LABEL_TAC "e0")) THEN
  MP_TAC(ISPECL
   [`\(gx:B) (k:num).
        ?b. b IN a12 /\ ring_mul f (ring_pow f w k) b IN a2 /\
            ring_mul f t0 (ring_mul f (ring_pow f j e0) gx) =
            ring_mul f b z`;
    `sg:B->bool`] FINITE_UNIFORM_EXPONENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `gx:B` THEN DISCH_TAC THEN
      USE_THEN "e0" (MP_TAC o SPEC `gx:B`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `?k. ring_mul f (ring_pow f w k) (b:B) IN a2`
      (X_CHOOSE_TAC `k:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `b:B`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`gx:B`; `k:num`] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b:B` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ring_pow] THEN
        LFT_MEM_AS `ring_mul f w (ring_mul f (ring_pow f w k) b):B`;
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` (LABEL_TAC "k0")) THEN
  ABBREV_TAC
   `tq = {y:B | y IN a2 /\
                ?b. b IN a12 /\ ring_mul f (ring_pow f w k0) b IN a2 /\
                    ring_mul f t0 (ring_mul f (ring_pow f j e0) y) =
                    ring_mul f b z}` THEN
  SUBGOAL_THEN
   `!y:B. y IN i2
          ==> ?b. b IN a12 /\ ring_mul f (ring_pow f w k0) b IN a2 /\
                  ring_mul f t0 (ring_mul f (ring_pow f j e0) y) =
                  ring_mul f b z`
  (LABEL_TAC "tq") THENL
   [SUBGOAL_THEN `(i2:B->bool) SUBSET tq` MP_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "tq" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[]] THEN
    USE_THEN "sg" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "tq" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "k0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
    EXPAND_TAC "tq" THEN
    REWRITE_TAC[ring_submodule; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN STRIP_TAC THEN LFT_MEM_TAC;
      LFT_MEM_TAC;
      EXISTS_TAC `ring_0 f:B` THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_0 f:B`;
        LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b2:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2")))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_add f b1 b2:B` THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS
         `ring_add f (ring_mul f (ring_pow f w k0) b1)
                     (ring_mul f (ring_pow f w k0) b2):B`;
        LFT_RING_LABELS ["q1"; "q2"] []];
      MAP_EVERY X_GEN_TAC [`c:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `ring_mul f c b:B` THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_mul f c (ring_mul f (ring_pow f w k0) b):B`;
        LFT_RING_LABELS ["q1"] []]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN a12 /\ z IN ring_carrier f /\ t0 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?m0. ring_mul f (ring_pow f w m0) (z:B) IN a2`
  (X_CHOOSE_TAC `m0:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?zi:B. zi IN ring_carrier f /\ ring_mul f z zi = ring_1 f`
  (X_CHOOSE_THEN `zi:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zi")))
  THENL
   [EXISTS_TAC `ring_inv f (z:B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ze v:B.
        ze = ring_mul f (ring_pow f w m0) z /\
        v = ring_mul f
             (ring_mul f (ring_pow f w k0) (ring_mul f t0 (ring_pow f j e0)))
             zi`
  (X_CHOOSE_THEN `ze:B` (X_CHOOSE_THEN `v:B`
    (CONJUNCTS_THEN2 (LABEL_TAC "ze") (LABEL_TAC "v")))) THENL
   [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ze:B) IN a2 /\ (v:B) IN ring_carrier f` STRIP_ASSUME_TAC
  THENL
   [USE_THEN "ze" SUBST1_TAC THEN USE_THEN "v" SUBST1_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ze:B) IN i2` ASSUME_TAC THENL
   [MATCH_MP_TAC(ASSUME
     `!v:B e. v IN a2 /\ ring_mul f (ring_pow f j e) v IN il ==> v IN i2`)
    THEN EXISTS_TAC `m0:num` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul f (ring_pow f j m0) ze = z:B` SUBST1_TAC THENL
     [LFT_RING_LABELS ["ze"] [LFT_JW_THM `m0:num`];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN i2 ==> ring_mul f v y IN a2` (LABEL_TAC "vd")
  THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "tq" (MP_TAC o SPEC `y:B`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))) THEN
    SUBGOAL_THEN
     `ring_mul f v y = ring_mul f (ring_pow f w k0) (b:B)`
    SUBST1_TAC THENL
     [LFT_RING_LABELS ["v"; "eq"; "zi"] []; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "f3" (MP_TAC o SPEC `t0:B`) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `i0:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tu"))))) THEN
  USE_THEN "uu" (MP_TAC o SPEC
   `ring_mul f (ring_mul f (ring_pow f j m0) (ring_pow f j k0))
               (ring_mul f (ring_pow f w e0) u):B`) THEN
  ANTS_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:B` (X_CHOOSE_THEN `io:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "al"))))) THEN
  SUBGOAL_THEN `?sv:B. sv = ring_mul f ze v`
  (X_CHOOSE_THEN `sv:B` (LABEL_TAC "sv")) THENL
   [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(sv:B) IN ring_carrier f` ASSUME_TAC THENL
   [USE_THEN "sv" SUBST1_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(sv:B) IN a2` ASSUME_TAC THENL
   [SUBGOAL_THEN `sv = ring_mul f v ze:B` SUBST1_TAC THENL
     [LFT_RING_LABELS ["sv"] [];
      USE_THEN "vd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sv = ring_mul f (ring_mul f (ring_pow f w m0) (ring_pow f w k0))
                    (ring_mul f t0 (ring_pow f j e0)):B`
  (LABEL_TAC "s1") THENL
   [LFT_RING_LABELS ["sv"; "ze"; "v"; "zi"] []; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f sv (ring_add f ta io) = ring_add f (ring_1 f) i0:B`
  (LABEL_TAC "s2") THENL
   [USE_THEN "al" (SUBST1_TAC o SYM) THEN
    LFT_RING_LABELS ["s1"; "tu"]
     [LFT_JW_THM `m0:num`; LFT_JW_THM `k0:num`; LFT_JW_THM `e0:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `?ie:B. ie = ring_sub f i0 (ring_mul f sv io)`
  (X_CHOOSE_THEN `ie:B` (LABEL_TAC "ie")) THENL
   [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ie:B) IN i12` ASSUME_TAC THENL
   [USE_THEN "ie" SUBST1_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(ie:B) IN ring_carrier f` ASSUME_TAC THENL
   [LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f sv ta = ring_add f (ring_1 f) ie:B`
  (LABEL_TAC "key") THENL
   [LFT_RING_LABELS ["ie"; "s2"] []; ALL_TAC] THEN
  SUBGOAL_THEN `(ie:B) IN a2` ASSUME_TAC THENL
   [SUBGOAL_THEN `ie = ring_sub f (ring_mul f sv ta) (ring_1 f):B`
    SUBST1_TAC THENL [LFT_RING_LABELS ["key"] []; LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ie:B) IN i2` ASSUME_TAC THENL
   [SUBGOAL_THEN `?e. ring_mul f (ring_pow f j e) (ie:B) IN il`
    (X_CHOOSE_TAC `e:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ASSUME
     `!v:B e. v IN a2 /\ ring_mul f (ring_pow f j e) v IN il ==> v IN i2`)
    THEN EXISTS_TAC `e:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC INVERTIBLE_DUAL_WITNESS THEN
  MAP_EVERY EXISTS_TAC [`ze:B`; `v:B`; `ta:B`; `ie:B`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  LFT_RING_LABELS ["sv"; "key"] []);;

(* ------------------------------------------------------------------------- *)
(* The fibre of the ideal on the second chart: modulo p it is the ideal of   *)
(* the elements that some power of j carries into x.                         *)
(* ------------------------------------------------------------------------- *)

let LIFT_POINT_FIBRE2 = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z y.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z) /\ y IN a2
        ==> ((?a b. a IN {v | v IN a2 /\
                              ?e. ring_mul f (ring_pow f j e) v IN
                                  lift_point_ideal f a1 (x,z)} /\
                    b IN a2 /\
                    y = ring_add f a (ring_mul f (h pu) b)) <=>
             (?e. ring_mul f (ring_pow f j e) y IN x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 3 l) THEN
    ASSUME_TAC(CONJ (el 0 l) (CONJ (el 1 l) (el 2 l)))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_FACTS) THEN
  DISCH_THEN(LABEL_TAC "f2" o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!al:B. al IN a12
           ==> ?yb io. yb IN a2 /\
                       io IN {v | v IN a12 /\
                                  ?e. ring_mul f (ring_pow f j e) v IN
                                      lift_point_ideal f a1 (x,z)} /\
                       al = ring_add (f:B ring) yb io`
  (LABEL_TAC "uu") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LIFT_POINT_OVERLAP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `pu:A`; `w:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 0 l; el 2 l]) THEN
  LFT_CHARTS_TAC THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [lift_good_point] th) in
    ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 1 l)) THEN
  MP_TAC(ISPECL [`f:B ring`; `a1:B->bool`; `x:B->bool`]
    MAXIMAL_IDEAL_SUBRING_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 1 l]) THEN
  ABBREV_TAC `il = lift_point_ideal (f:B ring) a1 (x,z)` THEN
  LFT_SUBMODULE_FOR `il:B->bool` THEN
  SUBGOAL_THEN `!y:B. y IN il ==> y IN a1` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `il:B->bool`] LIFT_CHARTS_EXTEND_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `i12 = {v:B | v IN a12 /\ ?e. ring_mul f (ring_pow f j e) v IN il}` THEN
  ABBREV_TAC
   `i2 = {v:B | v IN a2 /\ ?e. ring_mul f (ring_pow f j e) v IN il}` THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l])
  THEN
  LFT_SUBMODULE_FOR `i12:B->bool` THEN LFT_SUBMODULE_FOR `i2:B->bool` THEN
  SUBGOAL_THEN
   `(!v:B. v IN i12 ==> v IN a12) /\
    (!v:B. v IN i12 ==> ?e. ring_mul f (ring_pow f j e) v IN il) /\
    (!v:B e. v IN a12 /\ ring_mul f (ring_pow f j e) v IN il
             ==> v IN i12) /\
    (!v:B. v IN i2 ==> v IN a2) /\
    (!v:B. v IN i2 ==> ?e. ring_mul f (ring_pow f j e) v IN il) /\
    (!v:B e. v IN a2 /\ ring_mul f (ring_pow f j e) v IN il ==> v IN i2)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["i12"; "i2"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yy"))))) THEN
    SUBGOAL_THEN `?e. ring_mul f (ring_pow f j e) (a:B) IN il`
    (X_CHOOSE_TAC `e:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(b:B) IN a12` ASSUME_TAC THENL
     [LFT_MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `?k. ring_mul f (ring_pow f j k) (b:B) IN a1`
    (X_CHOOSE_TAC `k:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `e + k:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f j (e + k)) y =
      ring_add f (ring_mul f (ring_pow f j k)
                             (ring_mul f (ring_pow f j e) a))
                 (ring_mul f (ring_mul f (ring_pow f j e)
                                         (ring_mul f (ring_pow f j k) b))
                             ((h:A->B) pu))`
    SUBST1_TAC THENL
     [LFT_RING_LABELS ["yy"] [LFT_POW_ADD_THM `j:B` `e:num` `k:num`];
      LFT_MEM_TAC];
    DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    USE_THEN "f2" (MP_TAC o SPEC `ring_mul f (ring_pow f j e) (y:B)`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:B` (X_CHOOSE_THEN `c:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fy"))))) THEN
    USE_THEN "uu" (MP_TAC o SPEC `ring_mul f (ring_pow f w e) (c:B)`) THEN
    ANTS_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cb:B` (X_CHOOSE_THEN `io:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cc"))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_sub f y (ring_mul f ((h:A->B) pu) cb)`; `cb:B`] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub f y (ring_mul f ((h:A->B) pu) cb) IN i12` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ring_sub f y (ring_mul f ((h:A->B) pu) cb) =
          ring_add f (ring_mul f (ring_pow f w e) i)
                     (ring_mul f (h pu) io)`
        SUBST1_TAC THENL
         [LFT_RING_LABELS ["fy"; "cc"] [LFT_JW_THM `e:num`]; LFT_MEM_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?d. ring_mul f (ring_pow f j d)
                     (ring_sub f y (ring_mul f ((h:A->B) pu) cb)) IN il`
      (X_CHOOSE_TAC `d:num`) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME
       `!v:B e. v IN a2 /\ ring_mul f (ring_pow f j e) v IN il
                ==> v IN i2`) THEN
      EXISTS_TAC `d:num` THEN
      CONJ_TAC THENL [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      LFT_RING_WITH []]]);;

(* ------------------------------------------------------------------------- *)
(* The bundle of the ideal of a good point of the first chart.               *)
(* ------------------------------------------------------------------------- *)

let LIFT_POINT_IDEAL_BUNDLE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z)
        ==> lift_bundle (r,f) h (j,w) (a1,a2)
             (lift_point_ideal f a1 (x,z),
              {v | v IN ring_carrier f /\
                   !y. y IN lift_point_ideal f a1 (x,z)
                       ==> ring_mul f v y IN a1},
              {v | v IN a2 /\
                   ?e. ring_mul f (ring_pow f j e) v IN
                       lift_point_ideal f a1 (x,z)},
              {v | v IN ring_carrier f /\
                   !y. y IN {v | v IN a2 /\
                                 ?e. ring_mul f (ring_pow f j e) v IN
                                     lift_point_ideal f a1 (x,z)}
                       ==> ring_mul f v y IN a2})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[lift_bundle] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP LIFT_POINT_IDEAL_INVERTIBLE);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP LIFT_POINT_IDEAL_INVERTIBLE2);
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[IN_ELIM_THM]] THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 0 l; el 2 l]) THEN
  LFT_CHARTS_TAC THEN
  MP_TAC(ISPECL
   [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
   LIFT_POINT_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `lift_point_ideal (f:B ring) a1 (x,z)`]
   LIFT_CHARTS_EXTEND_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[lift_point_ideal; IN_ELIM_THM] THEN
    SIMP_TAC[];
    DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS)]);;

(* ------------------------------------------------------------------------- *)
(* The ideal of a good point: the theorem on the charts.                     *)
(* ------------------------------------------------------------------------- *)

let LIFT_GOOD_IDEAL_CHARTS = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 x z.
        lift_charts (r,f) h pu (j,w) (a1,a2,a12) /\
        (!c. c IN ring_carrier r
             ==> ring_unit r c \/
                 ?d. d IN ring_carrier r /\ c = ring_mul r pu d) /\
        lift_good_point f (h pu) a1 (x,z)
        ==> ?i1 i1' i2 i2'.
                lift_bundle (r,f) h (j,w) (a1,a2) (i1,i1',i2,i2') /\
                i1 SUBSET a1 /\ i2 SUBSET a2 /\ z IN i1 /\
                (!y. y IN i1
                     ==> ?t b. t IN a1 /\ ~(t IN x) /\ b IN a1 /\
                               ring_mul f t y = ring_mul f b z) /\
                (!y. y IN x
                     ==> ?a b. a IN i1 /\ b IN a1 /\
                               y = ring_add f a (ring_mul f (h pu) b)) /\
                (!y. y IN a2
                     ==> ((?a b. a IN i2 /\ b IN a2 /\
                                 y = ring_add f a (ring_mul f (h pu) b)) <=>
                          (?e. ring_mul f (ring_pow f j e) y IN x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LIFT_POINT_IDEAL_BUNDLE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LIFT_POINT_FACTS) THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `(z:B) IN lift_point_ideal f a1 (x,z)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 l; el 2 l]) THEN
    LFT_CHARTS_TAC THEN
    MP_TAC(ISPECL
     [`f:B ring`; `(h:A->B) pu`; `a1:B->bool`; `x:B->bool`; `z:B`]
     LIFT_POINT_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN a2
          ==> ((?a b. a IN {v | v IN a2 /\
                                ?e. ring_mul f (ring_pow f j e) v IN
                                    lift_point_ideal f a1 (x,z)} /\
                      b IN a2 /\
                      y = ring_add f a (ring_mul f ((h:A->B) pu) b)) <=>
               (?e. ring_mul f (ring_pow f j e) y IN x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL LIFT_POINT_FIBRE2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`lift_point_ideal (f:B ring) a1 (x,z)`;
    `{v:B | v IN ring_carrier f /\
            !y. y IN lift_point_ideal f a1 (x,z)
                ==> ring_mul f v y IN a1}`;
    `{v:B | v IN a2 /\
            ?e. ring_mul f (ring_pow f j e) v IN
                lift_point_ideal f a1 (x,z)}`;
    `{v:B | v IN ring_carrier f /\
            !y. y IN {v | v IN a2 /\
                          ?e. ring_mul f (ring_pow f j e) v IN
                              lift_point_ideal f a1 (x,z)}
                ==> ring_mul f v y IN a2}`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[SUBSET; lift_point_ideal; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[lift_point_ideal; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The ideal of a good point on a datum, with the conditions on the point    *)
(* written out (r is local with maximal ideal (pu); x = (p,z) at x; z is     *)
(* regular modulo pu at x), and the mirror for a point of the second chart.  *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_lift_bundle5_saved_interface;;
type_invention_error := mg_lift_bundle5_saved_tie;;
