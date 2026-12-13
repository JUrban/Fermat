(* ========================================================================= *)
(* Torsion line bundles on a two-chart model: at a valuation ring over a     *)
(* chart the function of the bundle is a unit times an n-th power.           *)
(*                                                                           *)
(* The setting is the datum of FLT/mg_lift_bundle1.ml (a field f over        *)
(* r through h, charts a1, a2). Let (q,q') and (l,l') be invertible modules  *)
(* over a chart a with q^n = s l'^n, s <> 0, and t in q, u in l'^n with      *)
(* t^n = s u (n = i + 1). Let v be a valuation ring of f that contains a.    *)
(*                                                                           *)
(* CHART_INVERTIBLE_VALUATION_UNIT: an invertible module (m,m') over a has   *)
(* x in m, y in m' with x y a unit of v (1 is a combination of such          *)
(* products, and the nonunits of v are an ideal).                            *)
(* CHART_TORSION_NTH_POWER: u = e z^n with e a unit of v: for x0 x0' and     *)
(* l0 l0' units of v (x0 in q, x0' in q', l0 in l, l0' in l') write          *)
(* x0^n = s y1 with y1 in l'^n; then e = y1 l0^n is a unit of v (its product *)
(* with (s l0'^n) x0'^n, an element of a, is ((x0 x0') (l0 l0'))^n) and      *)
(* z = t / (x0 l0).                                                          *)
(* LIFT_TORSION_NTH_POWER: the same for a bundle on both charts, at every    *)
(* valuation ring that contains one of the charts (for the second chart,     *)
(* u = u' (t1 / t2)^n when t1^n = s u and t2^n = s u').                      *)
(*                                                                           *)
(* The file needs FLT/mg_g6_dict_unit.ml and ANT/valuation_ring.ml.          *)
(* ========================================================================= *)

let mg_g6_dict_power_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_unit.ml";;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := mg_g6_dict_power_saved_tie;;

let mg_g6_dict_power_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. An invertible module has a product that is a unit.             *)
(* ========================================================================= *)

let CHART_INVERTIBLE_VALUATION_UNIT = prove
 (`!r f (h:A->B) a m m' v.
        ring_homomorphism (r,f) h /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        chart_invertible (r,f) h a (m,m') /\
        valuation_subring f v /\ (!x. x IN a ==> x IN v)
        ==> ?x y. x IN m /\ y IN m' /\ ~(ring_mul f x y = ring_0 f) /\
                  ring_inv f (ring_mul f x y) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  ABBREV_TAC
   `nu = {x:B | x IN v /\ (x = ring_0 f \/ ~(ring_inv f x IN v))}` THEN
  SUBGOAL_THEN `ring_ideal (subring_generated f v) (nu:B->bool)` MP_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_ideal; CONJUNCT2 SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "no" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `f:B ring`;
                 `ring_setmul f (m:B->bool) m'`; `nu:B->bool`]
    RING_SPAN_MINIMAL) THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> (a ==> b) ==> F`) THEN CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`c0:A`; `z:B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; ring_setmul; IN_ELIM_THM] THEN
      X_GEN_TAC `z:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x0:B` (X_CHOOSE_THEN `y0:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
      EXPAND_TAC "nu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "no" (MP_TAC o SPECL [`x0:B`; `y0:B`]) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT];
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    EXISTS_TAC `ring_1 f:B` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "nu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_INV_1; FIELD_NONTRIVIAL]]);;

(* ========================================================================= *)
(* Section 2. One chart: the function is a unit times an n-th power.         *)
(* ========================================================================= *)

(* Powers of a pair of inverse elements.                                     *)
let RING_POW_MUL_EQ_1 = prove
 (`!r (x:A) y n.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r x y = ring_1 r
        ==> ring_mul r (ring_pow r x n) (ring_pow r y n) = ring_1 r`,
  SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]);;

let CHART_TORSION_NTH_POWER = prove
 (`!r f (h:A->B) a q q' l l' s t u i v.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!c. c IN ring_carrier r ==> h c IN a) /\
        chart_invertible (r,f) h a (q,q') /\
        chart_invertible (r,f) h a (l,l') /\
        s IN ring_carrier f /\ ~(s = ring_0 f) /\
        ring_span (r,f) h (ring_setpow f q (SUC i)) =
        {ring_mul f s x | x |
         x IN ring_span (r,f) h (ring_setpow f l' (SUC i))} /\
        t IN ring_carrier f /\ u IN ring_carrier f /\
        ring_pow f t (SUC i) = ring_mul f s u /\
        valuation_subring f v /\ (!x. x IN a ==> x IN v)
        ==> ?z e. z IN ring_carrier f /\ e IN v /\ ~(e = ring_0 f) /\
                  ring_inv f e IN v /\
                  u = ring_mul f e (ring_pow f z (SUC i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cq")
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "e1")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "E2") (CONJUNCTS_THEN2 ASSUME_TAC
         ASSUME_TAC)))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a:B->bool`; `q:B->bool`;
    `q':B->bool`; `v:B->bool`] CHART_INVERTIBLE_VALUATION_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` (X_CHOOSE_THEN `x0':B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "ux") ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a:B->bool`; `l:B->bool`;
    `l':B->bool`; `v:B->bool`] CHART_INVERTIBLE_VALUATION_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:B` (X_CHOOSE_THEN `l0':B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "ul") ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a:B->bool`; `q:B->bool`;
    `q':B->bool`; `i:num`] CHART_INVERTIBLE_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pq") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a:B->bool`; `l:B->bool`;
    `l':B->bool`; `i:num`] CHART_INVERTIBLE_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (K ALL_TAC)))) THEN
  USE_THEN "cq" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  USE_THEN "cl" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible]) THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP SUBRING_CLOSURE_RULES th)
    with Failure _ -> ALL_TAC) THEN
  LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN
   `?y1:B. y1 IN ring_span (r,f) (h:A->B) (ring_setpow f l' (SUC i)) /\
           ring_pow f x0 (SUC i) = ring_mul f s y1`
  (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E1")))
  THENL
   [SUBGOAL_THEN
     `ring_pow f (x0:B) (SUC i) IN
      ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN
      ASM_SIMP_TAC[RING_POW_IN_SETPOW; RING_POW];
      USE_THEN "e1" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f (l0:B) (SUC i) IN
    ring_span (r,f) (h:A->B) (ring_setpow f l (SUC i)) /\
    ring_pow f (l0':B) (SUC i) IN
    ring_span (r,f) h (ring_setpow f l' (SUC i)) /\
    ring_pow f (x0':B) (SUC i) IN
    ring_span (r,f) h (ring_setpow f q' (SUC i))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_SPAN_INC THEN
    ASM_SIMP_TAC[RING_POW_IN_SETPOW; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f s (ring_pow f (l0':B) (SUC i)) IN
    ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i))`
  ASSUME_TAC THENL
   [USE_THEN "e1" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_pow f (l0':B) (SUC i)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f (l0:B) (SUC i)) y1 IN a /\
    ring_mul f (ring_mul f s (ring_pow f (l0':B) (SUC i)))
               (ring_pow f x0' (SUC i)) IN a`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "pl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "pq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:B) IN ring_carrier f /\ x0' IN ring_carrier f /\
    l0 IN ring_carrier f /\ l0' IN ring_carrier f /\
    y1 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `x0:B`; `x0':B`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  MP_TAC(ISPECL [`f:B ring`; `l0:B`; `l0':B`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_mul f x0 x0') (ring_inv f (ring_mul f x0 x0')) =
    ring_1 f /\
    ring_mul f (ring_mul f l0 l0') (ring_inv f (ring_mul f l0 l0')) =
    ring_1 f /\
    ring_mul f (ring_mul f x0 l0) (ring_inv f (ring_mul f x0 l0)) =
    ring_1 f:B`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_mul f x0 x0') IN ring_carrier f /\
    ring_inv f (ring_mul f l0 l0') IN ring_carrier f /\
    ring_inv f (ring_mul f x0 l0):B IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC `ia = ring_inv f (ring_mul f (x0:B) x0')` THEN
  ABBREV_TAC `ib = ring_inv f (ring_mul f (l0:B) l0')` THEN
  ABBREV_TAC `ic = ring_inv f (ring_mul f (x0:B) l0)` THEN
  SUBGOAL_THEN
   `ring_pow f (ring_mul f x0 x0') (SUC i) =
    ring_mul f (ring_pow f x0 (SUC i)) (ring_pow f x0' (SUC i)) /\
    ring_pow f (ring_mul f l0 l0') (SUC i) =
    ring_mul f (ring_pow f l0 (SUC i)) (ring_pow f l0' (SUC i)) /\
    ring_pow f (ring_mul f x0 l0) (SUC i) =
    ring_mul f (ring_pow f x0 (SUC i)) (ring_pow f l0 (SUC i)) /\
    ring_pow f (ring_mul f t ic) (SUC i) =
    ring_mul f (ring_pow f t (SUC i)) (ring_pow f ic (SUC i)):B`
  (CONJUNCTS_THEN2 (LABEL_TAC "Ea") (CONJUNCTS_THEN2 (LABEL_TAC "Eb")
    (CONJUNCTS_THEN2 (LABEL_TAC "Eg") (LABEL_TAC "Ef")))) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f (ring_mul f x0 x0') (SUC i))
               (ring_pow f ia (SUC i)) = ring_1 f /\
    ring_mul f (ring_pow f (ring_mul f l0 l0') (SUC i))
               (ring_pow f ib (SUC i)) = ring_1 f /\
    ring_mul f (ring_pow f (ring_mul f x0 l0) (SUC i))
               (ring_pow f ic (SUC i)) = ring_1 f:B`
  (CONJUNCTS_THEN2 (LABEL_TAC "Ec") (CONJUNCTS_THEN2 (LABEL_TAC "Ed")
    (LABEL_TAC "Eh"))) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_POW_MUL_EQ_1 THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f t ic:B`; `ring_mul f (ring_pow f (l0:B) (SUC i)) y1`] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_mul f (ring_pow f (l0:B) (SUC i)) y1)
      (ring_mul f
        (ring_mul f (ring_mul f s (ring_pow f l0' (SUC i)))
                    (ring_pow f x0' (SUC i)))
        (ring_mul f (ring_pow f ia (SUC i)) (ring_pow f ib (SUC i)))) =
    ring_1 f`
  (LABEL_TAC "K1") THENL
   [LFT_RING_LABELS ["E1"; "Ea"; "Eb"; "Ec"; "Ed"] []; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f
      (ring_mul f (ring_mul f s (ring_pow f (l0':B) (SUC i)))
                  (ring_pow f x0' (SUC i)))
      (ring_mul f (ring_pow f ia (SUC i)) (ring_pow f ib (SUC i))) IN v`
  ASSUME_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_mul f (ring_pow f (l0:B) (SUC i)) y1) =
    ring_mul f
      (ring_mul f (ring_mul f s (ring_pow f l0' (SUC i)))
                  (ring_pow f x0' (SUC i)))
      (ring_mul f (ring_pow f ia (SUC i)) (ring_pow f ib (SUC i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "K1" ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    LFT_MEM_TAC;
    MP_TAC(ISPECL
     [`f:B ring`; `ring_mul f (ring_pow f (l0:B) (SUC i)) y1`;
      `ring_mul f
        (ring_mul f (ring_mul f s (ring_pow f (l0':B) (SUC i)))
                    (ring_pow f x0' (SUC i)))
        (ring_mul f (ring_pow f ia (SUC i)) (ring_pow f ib (SUC i)))`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "K1" SUBST1_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
    CONV_TAC TAUT;
    ASM_REWRITE_TAC[];
    LFT_RING_LABELS ["E1"; "E2"; "Eg"; "Ef"; "Eh"] []]);;

(* ========================================================================= *)
(* Section 3. Both charts.                                                   *)
(* ========================================================================= *)

let LIFT_TORSION_NTH_POWER = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 q1 q1' q2 q2' l1 l1' l2 l2'
    s t1 t2 u u' i v.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (q1,q1',q2,q2') /\
        lift_bundle (r,f) h (j,w) (a1,a2) (l1,l1',l2,l2') /\
        s IN ring_carrier f /\ ~(s = ring_0 f) /\
        ring_span (r,f) h (ring_setpow f q1 (SUC i)) =
        {ring_mul f s x | x |
         x IN ring_span (r,f) h (ring_setpow f l1' (SUC i))} /\
        ring_span (r,f) h (ring_setpow f q2 (SUC i)) =
        {ring_mul f s x | x |
         x IN ring_span (r,f) h (ring_setpow f l2' (SUC i))} /\
        t1 IN ring_carrier f /\ u IN ring_carrier f /\
        ring_pow f t1 (SUC i) = ring_mul f s u /\
        t2 IN ring_carrier f /\ ~(t2 = ring_0 f) /\ u' IN ring_carrier f /\
        ring_pow f t2 (SUC i) = ring_mul f s u' /\
        valuation_subring f v /\
        ((!x. x IN a1 ==> x IN v) \/ (!x. x IN a2 ==> x IN v))
        ==> ?z e. z IN ring_carrier f /\ e IN v /\ ~(e = ring_0 f) /\
                  ring_inv f e IN v /\
                  u = ring_mul f e (ring_pow f z (SUC i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bq")
   (CONJUNCTS_THEN2 (LABEL_TAC "bl") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "e1")
     (CONJUNCTS_THEN2 (LABEL_TAC "e2") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "E2")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "E2'")
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "V")))))))))))))))) THEN
  LFT_SETUP_TAC THEN
  USE_THEN "bq" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  USE_THEN "bl" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lift_bundle]) THEN
  REMOVE_THEN "V" DISJ_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `q1:B->bool`;
      `q1':B->bool`; `l1:B->bool`; `l1':B->bool`; `s:B`; `t1:B`; `u:B`;
      `i:num`; `v:B->bool`] CHART_TORSION_NTH_POWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a2:B->bool`; `q2:B->bool`;
    `q2':B->bool`; `l2:B->bool`; `l2':B->bool`; `s:B`; `t2:B`; `u':B`;
    `i:num`; `v:B->bool`] CHART_TORSION_NTH_POWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z':B` (X_CHOOSE_THEN `e:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "F1"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  SUBGOAL_THEN
   `ring_inv f t2:B IN ring_carrier f /\
    ring_mul f t2 (ring_inv f t2) = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC `it = ring_inv f (t2:B)` THEN
  SUBGOAL_THEN
   `ring_pow f (ring_mul f z' (ring_mul f t1 it)) (SUC i) =
    ring_mul f (ring_pow f z' (SUC i))
               (ring_pow f (ring_mul f t1 it) (SUC i)) /\
    ring_pow f (ring_mul f t1 it) (SUC i) =
    ring_mul f (ring_pow f t1 (SUC i)) (ring_pow f it (SUC i)) /\
    ring_mul f (ring_pow f t2 (SUC i)) (ring_pow f it (SUC i)) = ring_1 f:B`
  (CONJUNCTS_THEN2 (LABEL_TAC "Fa") (CONJUNCTS_THEN2 (LABEL_TAC "Fb")
    (LABEL_TAC "Fc"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_POW THEN ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_POW_MUL_EQ_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul f z' (ring_mul f t1 it):B`; `e:B`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    LFT_RING_LABELS ["F1"; "E2"; "E2'"; "Fa"; "Fb"; "Fc"] []]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_power_saved_interface;;
type_invention_error := mg_g6_dict_power_saved_tie;;
