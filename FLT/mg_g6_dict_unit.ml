(* ========================================================================= *)
(* Torsion line bundles on a two-chart model: powers of bundles, and the     *)
(* unit modulo p that an invertible module with a trivial power defines on   *)
(* a chart.                                                                  *)
(*                                                                           *)
(* The setting is the datum of FLT/mg_lift_bundle1.ml: a field f over a      *)
(* ring r through h, p = h pu, two charts a1, a2 with overlap a12; an        *)
(* invertible module over a chart a is a pair (m,m') of a-submodules of f    *)
(* with m m' inside a and 1 in the span of the products.                     *)
(*                                                                           *)
(* RING_SPAN_BILINEAR: the products of two spans lie in a set closed under   *)
(* sums and scalars as soon as the products of the generators do.            *)
(* CHART_INVERTIBLE_POW, LIFT_BUNDLE_POW: the n-th power of an invertible    *)
(* module (the span of the n-fold products, n >= 1), with the power of its   *)
(* inverse, is invertible; the n-th power of a bundle is a bundle.           *)
(* LIFT_TRIV_POWER_SPLIT: for an invertible module q over a chart with       *)
(* t t' = 1 + p ct (t in q, t' in the inverse), every element of q^n is      *)
(* b t^n + p y with b in the chart and y in q^n.                             *)
(* CHART_TORSION_UNIT: let (q,q') and (n,n') be invertible over the chart a  *)
(* with trivializations modulo p (t t' = 1 + p ct, gn gn' = 1 + p cg) and    *)
(* q^n = s n' for an s <> 0 (the situation of LIFT_BUNDLE_CORE_ALT on each   *)
(* chart). Then t^n = s u with u in n', and u gn lies in a and is a unit     *)
(* modulo p: (u gn) b + p c = 1 with b, c in a. (On the generic fibre u is   *)
(* a function whose divisor is n times a divisor; u gn is its value on the   *)
(* special fibre in the trivialization.)                                     *)
(*                                                                           *)
(* The file needs FLT/mg_lift_bundle3.ml.                                    *)
(* ========================================================================= *)

let mg_g6_dict_unit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lift_bundle3.ml";;
type_invention_error := mg_g6_dict_unit_saved_tie;;

let mg_g6_dict_unit_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Products of spans.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the products of the generators lie in a set b that is closed under     *)
(* sums and scalars, so do the products of the spans.                        *)
(* ------------------------------------------------------------------------- *)

let RING_SPAN_BILINEAR = prove
 (`!r f (h:A->B) s t b.
        ring_homomorphism (r,f) h /\
        (!x. x IN b ==> x IN ring_carrier f) /\ ring_0 f IN b /\
        (!x y. x IN b /\ y IN b ==> ring_add f x y IN b) /\
        (!c x. c IN ring_carrier r /\ x IN b ==> ring_mul f (h c) x IN b) /\
        (!x y. x IN s /\ x IN ring_carrier f /\ y IN t /\ y IN ring_carrier f
               ==> ring_mul f x y IN b)
        ==> !x y. x IN ring_span (r,f) h s /\ y IN ring_span (r,f) h t
                  ==> ring_mul f x y IN b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_span (r,f) (h:A->B) s /\ y IN t /\ y IN ring_carrier f
          ==> ring_mul f x y IN b`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!y. y IN t /\ y IN ring_carrier f
          ==> !x. x IN ring_span (r,f) (h:A->B) s ==> ring_mul f x y IN b`
     (fun th -> MESON_TAC[th]) THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `s:B->bool`;
      `{x:B | x IN ring_carrier f /\ ring_mul f x y IN b}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_0 f:B`;
        MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_add f (ring_mul f x1 y) (ring_mul f x2 y):B`];
        MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f x1 y)`];
        X_GEN_TAC `x1:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
      MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier f` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `s:B->bool`]
      RING_SPAN_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `t:B->bool`;
    `{y:B | y IN ring_carrier f /\ ring_mul f x y IN b}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_add f (ring_mul f x y1) (ring_mul f x y2):B`];
      MAP_EVERY X_GEN_TAC [`c:A`; `y1:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f x y1)`];
      X_GEN_TAC `y1:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Section 2. Powers of invertible modules and of bundles.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The (i+1)-st power of an invertible module over a chart, with the power   *)
(* of its inverse, is invertible: the products of n-fold products lie in     *)
(* the chart, and 1 is a combination of products of n-fold products.         *)
(* ------------------------------------------------------------------------- *)

let CHART_INVERTIBLE_POW = prove
 (`!r f (h:A->B) a m m' i.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        chart_invertible (r,f) h a (m,m')
        ==> chart_invertible (r,f) h a
             (ring_span (r,f) h (ring_setpow f m (SUC i)),
              ring_span (r,f) h (ring_setpow f m' (SUC i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN
   `!n x y. x IN ring_setpow f (m:B->bool) n /\
            y IN ring_setpow f (m':B->bool) n
            ==> ring_mul f x y IN a`
  (LABEL_TAC "prod") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ring_setpow; IN_SING] THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
      REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x0:B` (X_CHOOSE_THEN `xx:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
       (X_CHOOSE_THEN `y0:B` (X_CHOOSE_THEN `yy:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
      MP_TAC(ISPECL [`f:B ring`; `m:B->bool`; `n:num`]
        RING_SETPOW_SUBSET) THEN
      MP_TAC(ISPECL [`f:B ring`; `m':B->bool`; `n:num`]
        RING_SETPOW_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN DISCH_TAC THEN
      LFT_MEM_AS `ring_mul f (ring_mul f x0 y0) (ring_mul f xx yy):B`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_span (r,f) (h:A->B) (ring_setpow f m (SUC i)) /\
          y IN ring_span (r,f) h (ring_setpow f m' (SUC i))
          ==> ring_mul f x y IN a`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SPAN_BILINEAR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "prod" MATCH_MP_TAC THEN
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_1 f IN ring_span (r,f) (h:A->B)
          (ring_setmul f (ring_setpow f m n) (ring_setpow f m' n))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ring_setpow] THEN MATCH_MP_TAC RING_SPAN_INC THEN
      REWRITE_TAC[RING_1; ring_setmul; IN_ELIM_THM; IN_SING] THEN
      MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_1 f:B`] THEN
      SIMP_TAC[RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 f:B = ring_mul f (ring_1 f) (ring_1 f)`
    SUBST1_TAC THENL [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `ring_setmul f (m:B->bool) m'`;
      `ring_setmul f (ring_setpow f (m:B->bool) n) (ring_setpow f m' n)`;
      `ring_span (r,f) (h:A->B)
        (ring_setmul f (ring_setpow f m (SUC n))
                       (ring_setpow f m' (SUC n)))`]
      RING_SPAN_BILINEAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SPAN_0; RING_SPAN_ADD] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM SUBSET; RING_SPAN_SUBSET];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MUL THEN
        ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
        GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ring_setmul] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (X_CHOOSE_THEN `x0:B` (X_CHOOSE_THEN `y0:B`
           (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
         (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
           (X_CHOOSE_THEN `xx:B` (X_CHOOSE_THEN `yy:B`
             (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))
           (K ALL_TAC)))) THEN
        MP_TAC(ISPECL [`f:B ring`; `m:B->bool`; `n:num`]
          RING_SETPOW_SUBSET) THEN
        MP_TAC(ISPECL [`f:B ring`; `m':B->bool`; `n:num`]
          RING_SETPOW_SUBSET) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[ring_setpow] THEN
          REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC
           [`ring_mul f x0 xx:B`; `ring_mul f y0 yy:B`] THEN
          REPEAT CONJ_TAC THENL
           [MAP_EVERY EXISTS_TAC [`x0:B`; `xx:B`] THEN ASM_REWRITE_TAC[];
            MAP_EVERY EXISTS_TAC [`y0:B`; `yy:B`] THEN ASM_REWRITE_TAC[];
            LFT_RING_WITH []];
          LFT_MEM_TAC]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[chart_invertible] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_SPAN_SETPOW_SUBMODULE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SPAN_SETPOW_SUBMODULE THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`;
      `ring_setmul f (ring_setpow f (m:B->bool) (SUC i))
                     (ring_setpow f m' (SUC i))`;
      `ring_setmul f
        (ring_span (r,f) (h:A->B) (ring_setpow f m (SUC i)))
        (ring_span (r,f) h (ring_setpow f m' (SUC i)))`]
      RING_SPAN_MONO) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_SETMUL_MONO THEN CONJ_TAC THEN
      MATCH_MP_TAC RING_SPAN_SUPERSET THEN
      MATCH_MP_TAC RING_SETPOW_SUBSET THEN ASM_REWRITE_TAC[SUBSET];
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The (i+1)-st power of a bundle is a bundle: both charts by                *)
(* CHART_INVERTIBLE_POW, and the spans on the overlap agree because a power  *)
(* of w (of j) carries products into products.                               *)
(* ------------------------------------------------------------------------- *)

let LIFT_BUNDLE_POW = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' i.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2')
        ==> lift_bundle (r,f) h (j,w) (a1,a2)
             (ring_span (r,f) h (ring_setpow f n1 (SUC i)),
              ring_span (r,f) h (ring_setpow f n1' (SUC i)),
              ring_span (r,f) h (ring_setpow f n2 (SUC i)),
              ring_span (r,f) h (ring_setpow f n2' (SUC i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_datum]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [chart_invertible] th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `(n1:B->bool) SUBSET ring_carrier f /\ (n2:B->bool) SUBSET ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_submodule (f:B ring) a1 n1` THEN
    UNDISCH_TAC `ring_submodule (f:B ring) a2 n2` THEN
    SIMP_TAC[ring_submodule];
    ALL_TAC] THEN
  REWRITE_TAC[lift_bundle] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CHART_INVERTIBLE_POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CHART_INVERTIBLE_POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SPAN_POWER_TRANSFER THEN EXISTS_TAC `a2:B->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_SETPOW_SUBMODULE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:B ring`; `w:B`; `n1:B->bool`; `n2:B->bool`]
        RING_SETPOW_POWER_TRANSFER) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`SUC i`; `x:B`]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:B ring`; `n2:B->bool`; `SUC i`]
        RING_SETPOW_SUBSET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_SPAN_POWER_TRANSFER THEN EXISTS_TAC `a1:B->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_SETPOW_SUBMODULE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:B ring`; `j:B`; `n2:B->bool`; `n1:B->bool`]
        RING_SETPOW_POWER_TRANSFER) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`SUC i`; `x:B`]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:B ring`; `n1:B->bool`; `SUC i`]
        RING_SETPOW_SUBSET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 3. The unit of the special fibre.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let q be a module over the chart a with x y in a for x in q, y in q',     *)
(* and t in q, t' in q' with t t' = 1 + p ct, ct in a. Every x of q is       *)
(* (x t') t - p (ct x); by induction every n-fold product of elements of q   *)
(* is b t^n + p y with b in a and y in the span of the n-fold products, and  *)
(* so is every element of that span.                                         *)
(* ------------------------------------------------------------------------- *)

let LIFT_TRIV_POWER_SPLIT = prove
 (`!r f (h:A->B) a q q' p t t' ct i.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\ p IN a /\
        ring_submodule f a q /\
        (!x y. x IN q /\ y IN q' ==> ring_mul f x y IN a) /\
        t IN q /\ t' IN q' /\ t' IN ring_carrier f /\ ct IN a /\
        ring_mul f t t' = ring_add f (ring_1 f) (ring_mul f p ct)
        ==> !x. x IN ring_span (r,f) h (ring_setpow f q (SUC i))
                ==> ?b y. b IN a /\
                          y IN ring_span (r,f) h (ring_setpow f q (SUC i)) /\
                          x = ring_add f
                                (ring_mul f b (ring_pow f t (SUC i)))
                                (ring_mul f p y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN q
          ==> ?b y. b IN a /\ y IN q /\
                    x = ring_add f (ring_mul f b t) (ring_mul f p y)`
  (LABEL_TAC "p0") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f x t':B`; `ring_mul f (ring_neg f ct) x:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x:B. x IN ring_setpow f q n
            ==> ?b y. b IN a /\
                      y IN ring_span (r,f) (h:A->B) (ring_setpow f q n) /\
                      x = ring_add f (ring_mul f b (ring_pow f t n))
                                     (ring_mul f p y)`
  (LABEL_TAC "gen") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ring_setpow; IN_SING; ring_pow] THEN X_GEN_TAC `x:B` THEN
      DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_0 f:B`] THEN
      REWRITE_TAC[RING_SPAN_0] THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH []];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ring_setpow] THEN
    REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:B` (X_CHOOSE_THEN `xx:B`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    REMOVE_THEN "p0" (MP_TAC o SPEC `x0:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:B` (X_CHOOSE_THEN `y0:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `xx:B` o check (fun th ->
      is_forall(concl th) && free_in `n:num` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b1:B` (X_CHOOSE_THEN `y1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))) THEN
    SUBGOAL_THEN `(y1:B) IN ring_carrier f` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `f:B ring`;
                     `ring_setpow f (q:B->bool) n`] RING_SPAN_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul f t y1 IN
      ring_span (r,f) (h:A->B) (ring_setpow f q (SUC n)) /\
      ring_mul f y0 (ring_pow f t n) IN
      ring_span (r,f) h (ring_setpow f q (SUC n)) /\
      ring_mul f y0 y1 IN ring_span (r,f) h (ring_setpow f q (SUC n))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ring_setpow] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC RING_SPAN_SETMUL_LEFT THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN
      ASM_SIMP_TAC[RING_POW_IN_SETPOW; RING_POW];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f b0 b1:B`;
      `ring_add f
        (ring_add f (ring_mul f b0 (ring_mul f t y1))
                    (ring_mul f b1 (ring_mul f y0 (ring_pow f t n))))
        (ring_mul f p (ring_mul f y0 y1)):B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT(MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC) THEN
      MATCH_MP_TAC RING_SPAN_SETPOW_IDEAL THEN EXISTS_TAC `a:B->bool` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_pow] THEN LFT_RING_WITH []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i))
        ==> y IN ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET; RING_SPAN_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setpow f (q:B->bool) (SUC i)`;
    `{x:B | x IN ring_carrier f /\
            ?b y. b IN a /\
                  y IN ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i)) /\
                  x = ring_add f (ring_mul f b (ring_pow f t (SUC i)))
                                 (ring_mul f p y)}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REWRITE_TAC[RING_SPAN_0] THEN
      CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `b1:B` (X_CHOOSE_THEN `y1:B` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `b2:B` (X_CHOOSE_THEN `y2:B` STRIP_ASSUME_TAC))))
      THEN CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_add f b1 b2:B`; `ring_add f y1 y2:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        MATCH_MP_TAC RING_SPAN_ADD THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `b1:B` (X_CHOOSE_THEN `y1:B` STRIP_ASSUME_TAC))))
      THEN CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f ((h:A->B) c) b1`; `ring_mul f ((h:A->B) c) y1`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        MATCH_MP_TAC RING_SPAN_MUL THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN LFT_RING_WITH []];
      X_GEN_TAC `x1:B` THEN STRIP_TAC THEN
      REMOVE_THEN "gen" (MP_TAC o SPECL [`SUC i`; `x1:B`]) THEN
      ASM_REWRITE_TAC[]];
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The unit on one chart. Let (q,q') and (n,n') be invertible modules over   *)
(* the chart a, with t t' = 1 + p ct and gn gn' = 1 + p cg (t in q, t' in    *)
(* q', gn in n, gn' in n'), and let q^(i+1) = s n' with s <> 0. Then         *)
(* t^(i+1) = s u for a u in n', the element u gn lies in a and is a unit     *)
(* modulo p: (u gn) b + p c = 1 with b, c in a (write                        *)
(* s gn' = b t^(i+1) + p s ym by LIFT_TRIV_POWER_SPLIT, multiply by gn, use  *)
(* gn gn' = 1 + p cg and cancel s).                                          *)
(* ------------------------------------------------------------------------- *)

let CHART_TORSION_UNIT = prove
 (`!r f (h:A->B) a p q q' n n' t t' ct gn gn' cg s i.
        field f /\ ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\ p IN a /\
        chart_invertible (r,f) h a (q,q') /\
        chart_invertible (r,f) h a (n,n') /\
        t IN q /\ t' IN q' /\ ct IN a /\
        ring_mul f t t' = ring_add f (ring_1 f) (ring_mul f p ct) /\
        gn IN n /\ gn' IN n' /\ cg IN a /\
        ring_mul f gn gn' = ring_add f (ring_1 f) (ring_mul f p cg) /\
        s IN ring_carrier f /\ ~(s = ring_0 f) /\
        ring_span (r,f) h (ring_setpow f q (SUC i)) =
        {ring_mul f s x | x | x IN n'}
        ==> ?u b c. u IN n' /\ ring_pow f t (SUC i) = ring_mul f s u /\
                    ring_mul f u gn IN a /\ b IN a /\ c IN a /\
                    ring_add f (ring_mul f (ring_mul f u gn) b)
                               (ring_mul f p c) = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_X_ASSUM(LABEL_TAC "e1" o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:B->bool`)) THEN
  FIRST_X_ASSUM(LABEL_TAC "E3" o check (fun th ->
    is_eq(concl th) && free_in `gn:B` (concl th))) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [chart_invertible])) THEN
  LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN
   `?u:B. u IN n' /\ ring_pow f t (SUC i) = ring_mul f s u`
  (X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E2")))
  THENL
   [SUBGOAL_THEN
     `ring_pow f (t:B) (SUC i) IN
      ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN
      ASM_SIMP_TAC[RING_POW_IN_SETPOW; RING_POW];
      USE_THEN "e1" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f u gn:B IN a` ASSUME_TAC THENL
   [LFT_MEM_AS `ring_mul f gn u:B`; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a:B->bool`; `q:B->bool`;
    `q':B->bool`; `p:B`; `t:B`; `t':B`; `ct:B`; `i:num`]
    LIFT_TRIV_POWER_SPLIT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_mul f s gn':B`) THEN
  ANTS_TAC THENL
   [USE_THEN "e1" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `gn':B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `y:B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "E1"))))) THEN
  USE_THEN "e1" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ym:B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`u:B`; `b:B`; `ring_sub f (ring_mul f gn ym) cg:B`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:B ring`; `s:B`] THEN
  ASM_REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
   [LFT_MEM_TAC; LFT_RING_LABELS ["E1"; "E2"; "E3"] []]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_unit_saved_interface;;
type_invention_error := mg_g6_dict_unit_saved_tie;;
