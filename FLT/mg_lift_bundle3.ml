(* ========================================================================= *)
(* Lifting torsion line bundles on a two-chart model, part 3: the root of    *)
(* the divisor and the lifting theorem.                                      *)
(*                                                                           *)
(* For a sequence ga in a subring a that is Cauchy for the powers of p       *)
(* (adic_cauchy), adic_limit_ideal f a p ga is the ideal of the x with       *)
(* x in ga(k) a + p^(k+1) a for all k: "the ideal of the limit of ga",       *)
(* formed without completing a. On the second chart a2 of a lift_datum,      *)
(* for ga(0) a power of w = 1/j: the quotient by it has no p-torsion         *)
(* (LIFT_LIMIT_IDEAL_SATURATED), compatible sequences modulo the             *)
(* ga(k) a2 + p^(k+1) a2 have limits in a2 (LIFT_LIMIT_IDEAL_LIMIT: here     *)
(* the completeness of r enters), the ideal contains an element congruent    *)
(* to ga(0) modulo p (LIFT_LIMIT_IDEAL_GENERATOR) and 1 + p c is a unit      *)
(* modulo it (LIFT_LIMIT_IDEAL_UNIT). The limit ideal of the sequence be     *)
(* of LIFT_FORMAL_ROOT is the n-th root of the ideal of the section s of     *)
(* LIFT_SECTION on the second chart; with its contraction to the first       *)
(* chart it is the bundle of LIFT_BUNDLE_CORE.                               *)
(*                                                                           *)
(* THE THEOREM (LIFT_BUNDLE_CORE, at the end): on a lift_datum (r complete   *)
(* for the powers of pu, two charts a1, a2 finite over r[j], r[1/j] inside   *)
(* the field f) a bundle n = (n1,n1',n2,n2') with a trivialization modulo    *)
(* p = h pu has, for every n that is a unit of r, a bundle q with a          *)
(* trivialization modulo p and s <> 0 in f with q1^n = s n1', q2^n = s n2'   *)
(* (spans of the n-fold products): n (x) q^n is trivial, so n is the n-th    *)
(* power of the inverse (q1',q1,q2',q2) of q. For n the n-th power of a      *)
(* bundle l this says: (l (x) q)^n is trivial.                               *)
(*                                                                           *)
(* SCOPE. What is covered: a bundle that IS ON THE MODEL (a                  *)
(* pair of invertible submodules of f on the two charts with the same        *)
(* span on the overlap) and is trivial modulo p; for instance the n-th       *)
(* power of l = O(D), D a divisor of the model that lifts a divisor Db in    *)
(* the smooth locus of the special fibre with O(Db)^n trivial. What is NOT   *)
(* covered: a bundle that is given on the special fibre only (a component    *)
(* of multiplicity > 1 has no smooth point, and its bundles need not come    *)
(* from the model), and the construction of the lift D of Db (Hensel's       *)
(* lemma on the smooth locus) is not in this file.                           *)
(* No completed chart rings are used: the formal objects are sequences       *)
(* modulo p^(k+1) and limits are taken in finite r-modules.                  *)
(* ========================================================================= *)

let mg_lift_bundle3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lift_bundle2.ml";;

let mg_lift_bundle3_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cauchy sequences for the powers of p and their limit ideals.              *)
(* ------------------------------------------------------------------------- *)

let adic_cauchy = new_definition
 `adic_cauchy (f:B ring) (a:B->bool) (p:B) (ga:num->B) <=>
        (!k. ga k IN a) /\
        (!k. ?e. e IN a /\
                 ga (SUC k) =
                 ring_add f (ga k) (ring_mul f (ring_pow f p (SUC k)) e))`;;

let adic_limit_ideal = new_definition
 `adic_limit_ideal (f:B ring) (a:B->bool) (p:B) (ga:num->B) =
        {x | x IN a /\
             !k. ?u v. u IN a /\ v IN a /\
                       x = ring_add f (ring_mul f (ga k) u)
                                      (ring_mul f (ring_pow f p (SUC k)) v)}`;;

let ADIC_CAUCHY_0 = prove
 (`!(f:B ring) a p ga k.
        a subring_of f /\ p IN a /\ adic_cauchy f a p ga
        ==> ?e. e IN a /\ ga k = ring_add f (ga 0) (ring_mul f p e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adic_cauchy] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_0 f:B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH []];
    FIRST_X_ASSUM(X_CHOOSE_THEN `e0:B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `ea:B` STRIP_ASSUME_TAC o SPEC `k:num`) THEN
    EXISTS_TAC `ring_add f e0 (ring_mul f (ring_pow f p k) ea):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_pow] THEN LFT_RING_WITH []]);;

let ADIC_LIMIT_IDEAL = prove
 (`!(f:B ring) a p ga.
        a subring_of f /\ p IN a /\ adic_cauchy f a p ga
        ==> ring_submodule f a (adic_limit_ideal f a p ga) /\
            (!x. x IN adic_limit_ideal f a p ga ==> x IN a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adic_cauchy] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  REWRITE_TAC[ring_submodule; adic_limit_ideal; IN_ELIM_THM; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
    LFT_MEM_TAC;
    X_GEN_TAC `k:num` THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy"))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
    REMOVE_THEN "hx" (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `v1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) o SPEC `k:num`) THEN
    REMOVE_THEN "hy" (X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `v2:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) o SPEC `k:num`) THEN
    MAP_EVERY EXISTS_TAC [`ring_add f u1 u2:B`; `ring_add f v1 v2:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
    MAP_EVERY X_GEN_TAC [`c:B`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
    REMOVE_THEN "hx" (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `v1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) o SPEC `k:num`) THEN
    MAP_EVERY EXISTS_TAC [`ring_mul f c u1:B`; `ring_mul f c v1:B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The second chart: powers of w are nonzerodivisors modulo p, and the limit *)
(* ideal of a Cauchy sequence that starts at a power of w is saturated.      *)
(* ------------------------------------------------------------------------- *)

let LIFT_W_REGULAR = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 d x y.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        x IN a2 /\ y IN a2 /\
        ring_mul f (ring_pow f w d) x = ring_mul f (h pu) y
        ==> ?z. z IN a2 /\ x = ring_mul f (h pu) z`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  LFT_SETUP_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`y:B`; `x:B`; `d:num`] THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THENL
   [EXISTS_TAC `y:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN a2 /\
        ring_mul f (ring_pow f w d) x = ring_mul f ((h:A->B) pu) z`
  (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THENL
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC th THEN EXISTS_TAC `y:B` THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_RING_TAC]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC th THEN EXISTS_TAC `z:B` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

let LIFT_LIMIT_IDEAL_SATURATED = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 ga d z.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        adic_cauchy f a2 (h pu) ga /\ ga 0 = ring_pow f w d /\
        z IN a2 /\
        ring_mul f (h pu) z IN adic_limit_ideal f a2 (h pu) ga
        ==> z IN adic_limit_ideal f a2 (h pu) ga`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 3]) THEN
    LABEL_TAC "g0" (el 2 l) THEN MP_TAC (el 4 l)) THEN
  REWRITE_TAC[adic_limit_ideal; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "pz" o CONJUNCT2) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  REMOVE_THEN "pz" (MP_TAC o SPEC `SUC k`) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))))) THEN
  MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`; `ga:num->B`;
                 `SUC k`] ADIC_CAUCHY_0) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `d:num`; `u:B`] LIFT_W_REGULAR) THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o CONJUNCT2 o
    GEN_REWRITE_RULE I [adic_cauchy]) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `SUC k` o CONJUNCT1 o
    GEN_REWRITE_RULE I [adic_cauchy]) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `k:num` o CONJUNCT1 o
    GEN_REWRITE_RULE I [adic_cauchy]) THEN
  FIRST_ASSUM(LABEL_TAC "dat" o check (fun th ->
    can (term_match [] `lift_datum (r:A ring,f:B ring) h pu jw abc`)
        (concl th))) THEN
  LFT_SETUP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `ea:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))) THEN
  DISCH_THEN(LABEL_TAC "wreg") THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "g0" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c0"))) THEN
  SUBGOAL_THEN
   `ring_pow f ((h:A->B) pu) (SUC(SUC k)) =
    ring_mul f (h pu) (ring_pow f (h pu) (SUC k))`
  (LABEL_TAC "pp1") THENL [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
  REMOVE_THEN "wreg" (MP_TAC o SPEC
   `ring_sub f z
     (ring_add f (ring_mul f e0 u)
                 (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) v)):B`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC;
      LFT_RING_LABELS ["eq"; "c0"; "pp1"] []];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "up"))) THEN
  MAP_EVERY EXISTS_TAC
   [`u':B`; `ring_add f (ring_mul f ea u') v:B`] THEN
  REPEAT CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:B ring`; `(h:A->B) pu`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    LFT_MEM_TAC; LFT_MEM_TAC;
    LFT_RING_LABELS ["eq"; "c1"; "up"; "pp1"] []]);;

(* ------------------------------------------------------------------------- *)
(* E0: the second chart modulo (w^(e+1), p) is a finite span over r.         *)
(* ------------------------------------------------------------------------- *)

let LIFT_CHART_MOD_FINITE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 e.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12)
        ==> ?t. FINITE t /\ t SUBSET a2 /\
                !x. x IN a2
                    ==> ?u c v. u IN ring_span (r,f) h t /\
                                c IN a2 /\ v IN a2 /\
                                x = ring_add f u
                                     (ring_add f
                                       (ring_mul f (ring_pow f w (SUC e)) c)
                                       (ring_mul f (h pu) v))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`;
    `{y:B | ?c v. c IN a2 /\ v IN a2 /\
                  y = ring_add f (ring_mul f (ring_pow f w (SUC e)) c)
                                 (ring_mul f ((h:A->B) pu) v)}`;
    `e:num`] LIFT_CHART_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN LFT_SETUP_TAC THEN
  REWRITE_TAC[ring_submodule; SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `v1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
       (X_CHOOSE_THEN `c2:B` (X_CHOOSE_THEN `v2:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      MAP_EVERY EXISTS_TAC [`ring_add f c1 c2:B`; `ring_add f v1 v2:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`c:B`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `v1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      MAP_EVERY EXISTS_TAC [`ring_mul f c c1:B`; `ring_mul f c v1:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN LFT_MEM_TAC;
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_pow f w (SUC e):B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_0 f:B`] THEN
        REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
        LFT_RING_WITH []]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* E1: a sequence in a2 that is compatible modulo the ideals                 *)
(* ga(k) a2 + p^(k+1) a2 has a limit in a2 (the completeness of r).          *)
(* ------------------------------------------------------------------------- *)

let LIFT_LIMIT_IDEAL_LIMIT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 ga e cs.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        adic_cauchy f a2 (h pu) ga /\ ga 0 = ring_pow f w (SUC e) /\
        (!k. cs k IN a2) /\
        (!k. ?u v. u IN a2 /\ v IN a2 /\
                   cs (SUC k) =
                   ring_add f (cs k)
                    (ring_add f (ring_mul f (ga k) u)
                                (ring_mul f (ring_pow f (h pu) (SUC k)) v)))
        ==> ?x. x IN a2 /\
                !k. ?u v. u IN a2 /\ v IN a2 /\
                          x = ring_add f (cs k)
                               (ring_add f (ring_mul f (ga k) u)
                                 (ring_mul f (ring_pow f (h pu) (SUC k)) v))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 3]) THEN
    LABEL_TAC "g0" (el 2 l) THEN LABEL_TAC "cc" (el 4 l)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `e:num`] LIFT_CHART_MOD_FINITE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fin")))) THEN
  FIRST_ASSUM(fun th ->
    let c = GEN_REWRITE_RULE I [adic_cauchy] th in
    ASSUME_TAC(CONJUNCT1 c) THEN LABEL_TAC "cau" (CONJUNCT2 c)) THEN
  LFT_SETUP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN `!x:B. x IN ring_span (r,f) (h:A->B) t0 ==> x IN a2`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_pow f ((h:A->B) pu) m = h (ring_pow r pu m)`
  (LABEL_TAC "hp") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(k:num) (ta:B).
        ta IN ring_span (r,f) (h:A->B) t0 /\
        ?u v. u IN a2 /\ v IN a2 /\
              (cs:num->B) k =
              ring_add f (ring_add f (cs 0) ta)
               (ring_add f (ring_mul f (ga k) u)
                           (ring_mul f (ring_pow f (h pu) (SUC k)) v))`;
    `\(k:num) (ta:B) (ta':B).
        ?t. t IN ring_span (r,f) (h:A->B) t0 /\
            ta' = ring_add f ta (ring_mul f (ring_pow f (h pu) (SUC k)) t)`;
    `ring_0 f:B`] DEPENDENT_CHOICE_FIXED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      ALL_TAC];
    ALL_TAC] THENL
   [MAP_EVERY X_GEN_TAC [`k:num`; `ta:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ck")))))) THEN
    REMOVE_THEN "cc" (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `v1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1")))) o SPEC `k:num`) THEN
    REMOVE_THEN "cau" (X_CHOOSE_THEN `ek:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gk")) o SPEC `k:num`) THEN
    MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`; `ga:num->B`;
                   `SUC k`] ADIC_CAUCHY_0) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "g0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `e0:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g1"))) THEN
    REMOVE_THEN "fin" (MP_TAC o SPEC
     `ring_sub f (ring_add f v v1)
                 (ring_mul f ek (ring_add f u u1)):B`) THEN
    ANTS_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `c:B`
      (X_CHOOSE_THEN `d:B`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vv"))))))) THEN
    SUBGOAL_THEN
     `ring_pow f ((h:A->B) pu) (SUC(SUC k)) =
      ring_mul f (h pu) (ring_pow f (h pu) (SUC k))`
    (LABEL_TAC "pp1") THENL [REWRITE_TAC[ring_pow]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_add f ta (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) t)` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "hp" (fun th -> REWRITE_TAC[th]) THEN LFT_MEM_TAC;
      MAP_EVERY EXISTS_TAC
       [`ring_add f (ring_add f u u1)
                   (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) c)`;
        `ring_sub f d (ring_mul f e0 c):B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC;
        LFT_RING_LABELS ["ck"; "c1"; "gk"; "g1"; "vv"; "pp1"] []];
      EXISTS_TAC `t:B` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REFL_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:num->B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tp") o
         REWRITE_RULE[FORALL_AND_THM])
        ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `t0:B->bool`]
    RING_SPAN_ADIC_LIMIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ta:num->B`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tl:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tlim"))) THEN
  EXISTS_TAC `ring_add f ((cs:num->B) 0) tl` THEN
  CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
  REMOVE_THEN "tlim" (X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tl")) o SPEC `k:num`) THEN
  REMOVE_THEN "tp" (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ck")))) o SPEC `k:num`) THEN
  MAP_EVERY EXISTS_TAC [`ring_neg f u:B`; `ring_sub f y v:B`] THEN
  REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["tl"; "ck"] []]);;

(* ------------------------------------------------------------------------- *)
(* E2: the limit ideal contains an element congruent to ga(0) modulo p.      *)
(* ------------------------------------------------------------------------- *)

let LIFT_LIMIT_IDEAL_GENERATOR = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 ga e.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        adic_cauchy f a2 (h pu) ga /\ ga 0 = ring_pow f w (SUC e)
        ==> ?io c. io IN adic_limit_ideal f a2 (h pu) ga /\ c IN a2 /\
                   io = ring_add f (ga 0) (ring_mul f (h pu) c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l] THEN LABEL_TAC "g0" (el 2 l)) THEN
  FIRST_ASSUM(LABEL_TAC "dat" o check (fun th ->
    can (term_match [] `lift_datum (r:A ring,f:B ring) h pu jw abc`)
        (concl th))) THEN
  FIRST_ASSUM(fun th ->
    let c = GEN_REWRITE_RULE I [adic_cauchy] th in
    ASSUME_TAC(CONJUNCT1 c) THEN LABEL_TAC "cau" (CONJUNCT2 c)) THEN
  LFT_SETUP_TAC THEN
  SUBGOAL_THEN
   `?es. (!k. es k IN a2) /\
         (!k. (ga:num->B) k =
              ring_add f (ga 0) (ring_mul f ((h:A->B) pu) (es k)))`
  (X_CHOOSE_THEN `es:num->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "es"))) THENL
   [REWRITE_TAC[GSYM FORALL_AND_THM; GSYM SKOLEM_THM] THEN
    X_GEN_TAC `k:num` THEN MATCH_MP_TAC ADIC_CAUCHY_0 THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `ga:num->B`; `e:num`;
    `\k:num. (es:num->B) (SUC k)`] LIFT_LIMIT_IDEAL_LIMIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN
    USE_THEN "cau" (X_CHOOSE_THEN `ek:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gk")) o SPEC `SUC k`) THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ek:B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:B ring`; `(h:A->B) pu`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "es" (fun th -> USE_THEN "gk" (fun gk ->
      LFT_RING_WITH
       [SPEC `SUC(SUC k)` th; SPEC `SUC k` th; gk;
        GEN_REWRITE_CONV I [CONJUNCT2 ring_pow]
         `ring_pow f ((h:A->B) pu) (SUC(SUC k))`]));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xl"))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add f ((ga:num->B) 0) (ring_mul f ((h:A->B) pu) x)`; `x:B`] THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC; FIRST_ASSUM ACCEPT_TAC; REFL_TAC] THEN
  REWRITE_TAC[adic_limit_ideal; IN_ELIM_THM] THEN
  CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `i:num` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `k:num` SUBST1_TAC)
   (SPEC `i:num` num_CASES)
  THENL
   [MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `x:B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ring_pow] THEN LFT_RING_WITH []];
    REMOVE_THEN "xl" (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xk")))) o SPEC `k:num`) THEN
    REMOVE_THEN "cau" (X_CHOOSE_THEN `ek:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gk")) o SPEC `k:num`) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) u)`;
      `ring_sub f v (ring_mul f ek u):B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "es" (fun th ->
      LFT_RING_LABELS ["xk"; "gk"]
       [SPEC `SUC k` th;
        GEN_REWRITE_CONV I [CONJUNCT2 ring_pow]
         `ring_pow f ((h:A->B) pu) (SUC(SUC k))`])]);;

(* ------------------------------------------------------------------------- *)
(* E3: 1 + p c is a unit modulo the limit ideal.                             *)
(* ------------------------------------------------------------------------- *)

let LIFT_LIMIT_IDEAL_UNIT = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 ga e c.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        adic_cauchy f a2 (h pu) ga /\ ga 0 = ring_pow f w (SUC e) /\
        c IN a2
        ==> ?u i. u IN a2 /\ i IN adic_limit_ideal f a2 (h pu) ga /\
                  ring_mul f (ring_add f (ring_1 f) (ring_mul f (h pu) c)) u =
                  ring_add f (ring_1 f) i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 3 l] THEN
    LABEL_TAC "g0" (el 2 l)) THEN
  FIRST_ASSUM(LABEL_TAC "dat" o check (fun th ->
    can (term_match [] `lift_datum (r:A ring,f:B ring) h pu jw abc`)
        (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [adic_cauchy]) THEN
  LFT_SETUP_TAC THEN
  MP_TAC(ISPECL
   [`ring_1 f:B`;
    `\(v:B) (m:num).
        ring_sub f (ring_1 f) (ring_mul f (ring_mul f ((h:A->B) pu) c) v)`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:num->B`
    (CONJUNCTS_THEN2 (LABEL_TAC "b0") (LABEL_TAC "bs"))) THEN
  SUBGOAL_THEN
   `?ds. (!k. (bs:num->B) k IN a2 /\ ds k IN a2) /\
         (!k. ring_mul f (ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) c))
                         (bs k) =
              ring_add f (ring_1 f)
                (ring_mul f (ring_pow f (h pu) (SUC k)) (ds k)))`
  (X_CHOOSE_THEN `ds:num->B`
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])
      (LABEL_TAC "inv"))) THENL
   [REWRITE_TAC[GSYM FORALL_AND_THM; GSYM SKOLEM_THM] THEN
    INDUCT_TAC THENL
     [EXISTS_TAC `c:B` THEN
      USE_THEN "b0" (fun th -> REWRITE_TAC[th; ring_pow]) THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_RING_WITH []];
      FIRST_X_ASSUM(X_CHOOSE_THEN `d:B`
       (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "ih"))) THEN
      EXISTS_TAC `ring_neg f (ring_mul f c d):B` THEN
      USE_THEN "bs" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
      LFT_RING_LABELS ["ih"]
       [GEN_REWRITE_CONV I [CONJUNCT2 ring_pow]
         `ring_pow f ((h:A->B) pu) (SUC(SUC k))`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `ga:num->B`; `e:num`; `bs:num->B`]
   LIFT_LIMIT_IDEAL_LIMIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:B`; `ring_neg f ((ds:num->B) k):B`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "bs" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "inv" (fun th -> LFT_RING_WITH [SPEC `k:num` th]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ul"))) THEN
  MAP_EVERY EXISTS_TAC
   [`u:B`;
    `ring_sub f
      (ring_mul f (ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) c)) u)
      (ring_1 f):B`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC; LFT_RING_WITH []] THEN
  REWRITE_TAC[adic_limit_ideal; IN_ELIM_THM] THEN
  CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
  REMOVE_THEN "ul" (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `v1:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uk")))) o SPEC `k:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f (ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) c)) u1`;
    `ring_add f ((ds:num->B) k)
      (ring_mul f (ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) c)) v1)`]
  THEN
  REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
  USE_THEN "inv" (fun th -> LFT_RING_LABELS ["uk"] [SPEC `k:num` th]));;

(* ------------------------------------------------------------------------- *)
(* The ideal of the section on the second chart: A2 = ws n2' for the         *)
(* element ws = w^(d n) s of n2, which is be(k)^n g2 modulo p^(k+1) n2.      *)
(* ------------------------------------------------------------------------- *)

let LIFT_SECTION_IDEAL = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2' n d be ws.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        (!k. be k IN a2) /\ be 0 = ring_pow f w d /\ ws IN n2 /\
        (!k. ?t. t IN n2 /\
                 ws = ring_add f (ring_mul f (ring_pow f (be k) n) g2)
                                 (ring_mul f (ring_pow f (h pu) (SUC k)) t))
        ==> ring_submodule f a2 (IMAGE (ring_mul f ws) n2') /\
            (!x. x IN IMAGE (ring_mul f ws) n2' ==> x IN a2) /\
            (!x. x IN IMAGE (ring_mul f ws) n2'
                 ==> x IN adic_limit_ideal f a2 (h pu)
                           (\k. ring_pow f (be k) n)) /\
            (!k. ?x v. x IN IMAGE (ring_mul f ws) n2' /\ v IN a2 /\
                       ring_pow f (be k) n =
                       ring_add f x
                        (ring_mul f (ring_pow f (h pu) (SUC k)) v)) /\
            (!x. x IN a2 /\ ring_mul f (h pu) x IN IMAGE (ring_mul f ws) n2'
                 ==> x IN IMAGE (ring_mul f ws) n2')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 3; 5]) THEN
    LABEL_TAC "dat" (el 0 l) THEN LABEL_TAC "b0" (el 4 l) THEN
    LABEL_TAC "s2" (el 6 l) THEN
    (let tl = CONJUNCTS(GEN_REWRITE_RULE I [lift_triv] (el 2 l)) in
     MAP_EVERY ASSUME_TAC (map (fun i -> el i tl) [0; 1; 2; 3]) THEN
     X_CHOOSE_THEN `ct2:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t2"))
       (el 5 tl))) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  REWRITE_TAC[ring_submodule; SUBSET; IN_IMAGE; adic_limit_ideal;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    LFT_MEM_TAC;
    EXISTS_TAC `ring_0 f:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `y2:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `ring_add f y1 y2:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    MAP_EVERY X_GEN_TAC [`c:B`; `x1:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `ring_mul f c y1:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    LFT_MEM_TAC;
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
    REMOVE_THEN "s2" (X_CHOOSE_THEN `t:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sk")) o SPEC `k:num`) THEN
    MAP_EVERY EXISTS_TAC [`ring_mul f g2 y1:B`; `ring_mul f t y1:B`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["sk"] []];
    ALL_TAC;
    ALL_TAC] THENL
   [X_GEN_TAC `k:num` THEN
    REMOVE_THEN "s2" (X_CHOOSE_THEN `t:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sk")) o SPEC `k:num`) THEN
    MP_TAC(ISPECL
     [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`; `ring_mul f g2 g2':B`;
      `ring_neg f ct2:B`; `SUC k`] RING_COMAXIMAL_POW_SUBRING) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC;
        LFT_MEM_TAC; LFT_RING_LABELS ["t2"] []];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "up"))))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f ws (ring_mul f u g2'):B`;
      `ring_sub f (ring_mul f v (ring_pow f ((be:num->B) k) n))
                  (ring_mul f (ring_mul f t g2') u):B`] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_mul f u g2':B` THEN
      CONJ_TAC THENL [REFL_TAC; LFT_MEM_TAC];
      LFT_MEM_TAC;
      LFT_RING_LABELS ["sk"; "up"] []];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 (LABEL_TAC "px") ASSUME_TAC))) THEN
  REMOVE_THEN "s2" (X_CHOOSE_THEN `t:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0" o REWRITE_RULE[ring_pow])) o
    SPEC `0`) THEN
  SUBGOAL_THEN `ring_pow f ((be:num->B) 0) n = ring_pow f w (d * n)`
  (LABEL_TAC "bn") THENL
   [USE_THEN "b0" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_POW_POW THEN LFT_MEM_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `d * n:num`; `ring_mul f g2 y1:B`;
    `ring_sub f x (ring_mul f t y1):B`] LIFT_W_REGULAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_MEM_TAC;
      LFT_RING_LABELS ["px"; "s0"; "bn"] []];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gc"))) THEN
  EXISTS_TAC `ring_sub f (ring_mul f c' g2') (ring_mul f ct2 y1):B` THEN
  CONJ_TAC THENL [ALL_TAC; LFT_MEM_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:B ring`; `(h:A->B) pu`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    LFT_MEM_TAC; LFT_MEM_TAC;
    LFT_RING_LABELS ["px"; "gc"; "t2"] []]);;

(* L7: the second chart modulo the ideal of the section is a finite span     *)
(* over r (the zero scheme of the section is finite over r; here the two     *)
(* charts together are used: KEY on the first, DEG and FINQ on the second).  *)
let LIFT_SECTION_IDEAL_FINITE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2' mm s.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        s IN n1 /\ ring_mul f (ring_pow f w mm) s IN n2 /\
        (?t. t IN n1 /\ s = ring_add f g1 (ring_mul f (h pu) t)) /\
        ring_submodule f a2
         (IMAGE (ring_mul f (ring_mul f (ring_pow f w mm) s)) n2') /\
        (!x. x IN IMAGE (ring_mul f (ring_mul f (ring_pow f w mm) s)) n2'
             ==> x IN a2)
        ==> ?t. FINITE t /\ t SUBSET a2 /\
                !x. x IN a2
                    ==> ?u y. u IN ring_span (r,f) h t /\
                              y IN IMAGE
                               (ring_mul f (ring_mul f (ring_pow f w mm) s))
                               n2' /\
                              x = ring_add f u y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 3; 4; 6; 7]) THEN
    LABEL_TAC "dat" (el 0 l) THEN
    X_CHOOSE_THEN `t1:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s1" o SYM)) (el 5 l) THEN
    (let tl = CONJUNCTS(GEN_REWRITE_RULE I [lift_triv] (el 2 l)) in
     MAP_EVERY ASSUME_TAC (map (fun i -> el i tl) [0; 1; 2; 3]) THEN
     X_CHOOSE_THEN `ct1:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1"))
       (el 4 tl))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`] LIFT_BUNDLE_DUAL_GLUE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dg" o CONJUNCT1) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  SUBGOAL_THEN `ring_submodule f a1 (IMAGE (ring_mul f (s:B)) n1')`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_submodule; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN
      DISCH_THEN(X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC
        ASSUME_TAC)) THEN
      LFT_MEM_TAC;
      EXISTS_TAC `ring_0 f:B` THEN
      CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
       (X_CHOOSE_THEN `y2:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      EXISTS_TAC `ring_add f y1 y2:B` THEN
      CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
      MAP_EVERY X_GEN_TAC [`c:B`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
      EXISTS_TAC `ring_mul f c y1:B` THEN
      CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `IMAGE (ring_mul f (s:B)) n1'`]
   LIFT_CHART_COMAXIMAL_POLY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f s g1':B`; `ring_add f ct1 (ring_mul f t1 g1'):B`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g1':B` THEN
      CONJ_TAC THENL [REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
      LFT_MEM_TAC;
      LFT_RING_LABELS ["s1"; "t1"] []];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 (LABEL_TAC "q1") ASSUME_TAC) o
     REWRITE_RULE[IN_IMAGE]))) THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  USE_THEN "dg" (X_CHOOSE_TAC `ea:num` o C MATCH_MP
    (ASSUME `(y1:B) IN n1'`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `j:B`; `w:B`; `q:B`]
    LIFT_POLY_DEGREE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:num` (LABEL_TAC "deg")) THEN
  ABBREV_TAC `eb = mm + (d0 + ea)` THEN
  SUBGOAL_THEN
   `ring_pow f w (SUC eb):B =
    ring_mul f (ring_pow f w mm)
     (ring_mul f (ring_pow f w (SUC d0)) (ring_pow f w ea))`
  (LABEL_TAC "we") THENL
   [SUBGOAL_THEN `SUC eb = mm + (SUC d0 + ea)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    LFT_RING_WITH
     [LFT_POW_ADD_THM `w:B` `mm:num` `SUC d0 + ea`;
      LFT_POW_ADD_THM `w:B` `SUC d0` `ea:num`];
    ALL_TAC] THEN
  REMOVE_THEN "deg" (MP_TAC o SPEC `SUC eb`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `{ring_pow f (w:B) i | i <= SUC eb} =
    ring_pow f w (SUC eb) INSERT {ring_pow f w i | i <= eb}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f (w:B) (SUC eb) IN ring_carrier f` ASSUME_TAC THENL
   [LFT_MEM_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SPAN_INSERT_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `c':B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dq"))))) THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`;
            `{ring_pow f (w:B) i | i <= eb}`] RING_SPAN_SUBSET)) THEN
  ABBREV_TAC `u0 = ring_add r (ring_1 r) (ring_mul r pu c):A` THEN
  SUBGOAL_THEN `ring_unit r (u0:A)` ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:B ring`; `h:A->B`; `u0:A`]
    RING_HOMOMORPHISM_UNIT_INV) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ui"))) THEN
  SUBGOAL_THEN
   `(h:A->B) u0 = ring_add f (ring_1 f) (ring_mul f (h pu) (h c)) /\
    h (ring_neg r (ring_mul r (ring_inv r u0) pu)) =
    ring_neg f (ring_mul f (h (ring_inv r u0)) (h pu))`
  (CONJUNCTS_THEN2 (LABEL_TAC "hu") (LABEL_TAC "hc")) THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "u0" THEN ASM_SIMP_TAC[RING_MUL; RING_1];
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  ABBREV_TAC `ws = ring_mul f (ring_pow f w mm) s:B` THEN
  SUBGOAL_THEN
   `ring_mul f ws
     (ring_mul f (ring_pow f w (SUC d0)) (ring_mul f (ring_pow f w ea) y1))
    IN IMAGE (ring_mul f (ws:B)) n2'`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `ring_mul f (ring_pow f w (SUC d0))
                 (ring_mul f (ring_pow f w ea) y1):B` THEN
    CONJ_TAC THENL [REFL_TAC; LFT_MEM_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `IMAGE (ring_mul f (ws:B)) n2'`; `eb:num`]
   LIFT_CHART_FINITE_QUOTIENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul f ((h:A->B) (ring_neg r (ring_mul r (ring_inv r u0) pu)))
                 c'`;
      `ring_mul f ((h:A->B) (ring_inv r u0))
        (ring_mul f ws
          (ring_mul f (ring_pow f w (SUC d0))
                      (ring_mul f (ring_pow f w ea) y1)))`] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; ALL_TAC] THEN
    EXPAND_TAC "ws" THEN
    LFT_RING_LABELS ["hc"; "we"; "q1"; "dq"; "hu"; "ui"] [];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Powers of submodules: ring_setpow f m i is the set of i-fold products.    *)
(* ------------------------------------------------------------------------- *)

let RING_POW_IN_SETPOW = prove
 (`!(f:B ring) m x i. x IN m ==> ring_pow f x i IN ring_setpow f m i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_pow; ring_setpow; IN_SING] THEN
  REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`x:B`; `ring_pow f x i:B`] THEN ASM_REWRITE_TAC[]);;

let ADIC_LIMIT_IDEAL_SETPOW = prove
 (`!(f:B ring) a p ga i x.
        a subring_of f /\ p IN a /\ (!k. ga k IN a) /\
        x IN ring_setpow f (adic_limit_ideal f a p ga) i
        ==> x IN a /\
            !k. ?u v. u IN a /\ v IN a /\
                      x = ring_add f (ring_mul f (ring_pow f (ga k) i) u)
                                     (ring_mul f (ring_pow f p (SUC k)) v)`,
  REPLICATE_TAC 4 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_setpow; IN_SING] THENL
   [X_GEN_TAC `x:B` THEN DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
    MAP_EVERY EXISTS_TAC [`ring_1 f:B`; `ring_0 f:B`] THEN
    REWRITE_TAC[ring_pow] THEN
    REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN
  REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy") o
         REWRITE_RULE[adic_limit_ideal; IN_ELIM_THM])
        ASSUME_TAC)
      SUBST1_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hz")) THEN
  CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
  REMOVE_THEN "hy" (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `v1:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) o SPEC `k:num`) THEN
  REMOVE_THEN "hz" (X_CHOOSE_THEN `u2:B` (X_CHOOSE_THEN `v2:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) o SPEC `k:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f u1 u2:B`;
    `ring_add f
      (ring_add f (ring_mul f (ring_mul f (ga (k:num)) u1) v2)
                  (ring_mul f v1 (ring_mul f (ring_pow f (ga k) i) u2)))
      (ring_mul f (ring_pow f p (SUC k)) (ring_mul f v1 v2)):B`] THEN
  REWRITE_TAC[ring_pow] THEN
  REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []]);;

let RING_SETPOW_SUBSET = prove
 (`!(f:B ring) m i.
        m SUBSET ring_carrier f ==> ring_setpow f m i SUBSET ring_carrier f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_setpow; SING_SUBSET; RING_1] THEN
  REWRITE_TAC[ring_setmul; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
  ASM SET_TAC[]);;

let RING_SPAN_SETMUL_LEFT = prove
 (`!r f (h:A->B) m s y e.
        ring_homomorphism (r,f) h /\ y IN m /\ y IN ring_carrier f /\
        e IN ring_span (r,f) h s
        ==> ring_mul f y e IN ring_span (r,f) h (ring_setmul f m s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `s:B->bool`;
    `{x:B | x IN ring_carrier f /\
            ring_mul f y x IN ring_span (r,f) (h:A->B) (ring_setmul f m s)}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_add f (ring_mul f y x1) (ring_mul f y x2):B`];
      MAP_EVERY X_GEN_TAC [`c:A`; `x1:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_mul f ((h:A->B) c) (ring_mul f y x1)`];
      X_GEN_TAC `x1:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`y:B`; `x1:B`] THEN ASM_REWRITE_TAC[];
        LFT_MEM_TAC]];
    DISCH_THEN(MP_TAC o SPEC `e:B`) THEN ASM_SIMP_TAC[]]);;

let RING_SPAN_SETPOW_IDEAL = prove
 (`!r f (h:A->B) a m i c e.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        ring_submodule f a m /\ c IN a /\
        e IN ring_span (r,f) h (ring_setpow f m (SUC i))
        ==> ring_mul f c e IN ring_span (r,f) h (ring_setpow f m (SUC i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `m:B->bool`; `i:num`] RING_SETPOW_SUBSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setpow f (m:B->bool) (SUC i)`;
    `{x:B | x IN ring_carrier f /\
            ring_mul f c x IN
            ring_span (r,f) (h:A->B) (ring_setpow f m (SUC i))}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_add f (ring_mul f c x1) (ring_mul f c x2):B`];
      MAP_EVERY X_GEN_TAC [`d:A`; `x1:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_mul f ((h:A->B) d) (ring_mul f c x1)`];
      X_GEN_TAC `x1:B` THEN
      REWRITE_TAC[ring_setpow; ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`ring_mul f c y:B`; `z:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_RING_WITH []];
        LFT_MEM_TAC]];
    DISCH_THEN(MP_TAC o SPEC `e:B`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The root of the divisor: the limit ideal of be is the n-th root of the    *)
(* ideal of the section on the second chart.                                 *)
(* ------------------------------------------------------------------------- *)

let LIFT_ROOT_IDEAL = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2' n e be s.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        ~(n = 0) /\
        adic_cauchy f a2 (h pu) be /\ be 0 = ring_pow f w (SUC e) /\
        s IN n1 /\ ring_mul f (ring_pow f w (SUC e * n)) s IN n2 /\
        (?t. t IN n1 /\ s = ring_add f g1 (ring_mul f (h pu) t)) /\
        (!k. ?t. t IN n2 /\
                 ring_mul f (ring_pow f w (SUC e * n)) s =
                 ring_add f (ring_mul f (ring_pow f (be k) n) g2)
                            (ring_mul f (ring_pow f (h pu) (SUC k)) t))
        ==> ring_span (r,f) h
             (ring_setpow f (adic_limit_ideal f a2 (h pu) be) n) =
            IMAGE (ring_mul f (ring_mul f (ring_pow f w (SUC e * n)) s)) n2'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC l THEN LABEL_TAC "dat" (el 0 l)) THEN
  FIRST_ASSUM(fun th ->
    let c = GEN_REWRITE_RULE I [adic_cauchy] th in
    ASSUME_TAC(CONJUNCT1 c) THEN LABEL_TAC "cau" (CONJUNCT2 c)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `g1:B`; `g1':B`; `g2:B`; `g2':B`; `n:num`; `SUC e`;
    `be:num->B`; `ring_mul f (ring_pow f w (SUC e * n)) s:B`]
   LIFT_SECTION_IDEAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l] THEN
    LABEL_TAC "a2lim" (el 2 l) THEN LABEL_TAC "a2d" (el 3 l) THEN
    LABEL_TAC "a2e" (el 4 l)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `g1:B`; `g1':B`; `g2:B`; `g2':B`; `SUC e * n`; `s:B`]
   LIFT_SECTION_IDEAL_FINITE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tf:B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fin")))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `be:num->B`; `e:num`]
   LIFT_LIMIT_IDEAL_GENERATOR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `io:B` (X_CHOOSE_THEN `c0:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "io"))))) THEN
  LFT_SETUP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `adic_cauchy f a2 ((h:A->B) pu) (\k. ring_pow f (be k) n) /\
    (\k. ring_pow f ((be:num->B) k) n) 0 = ring_pow f w (SUC e * n)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[adic_cauchy] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN LFT_MEM_TAC;
      X_GEN_TAC `k:num` THEN
      REMOVE_THEN "cau" (X_CHOOSE_THEN `ek:B` STRIP_ASSUME_TAC o
        SPEC `k:num`) THEN
      MATCH_MP_TAC RING_POW_CONG_SUBRING THEN EXISTS_TAC `ek:B` THEN
      REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
      FIRST_ASSUM(fun th -> if lhs(concl th) = `(be:num->B) 0`
                            then REWRITE_TAC[th] else failwith "") THEN
      MATCH_MP_TAC RING_POW_POW THEN LFT_MEM_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`; `be:num->B`]
    ADIC_LIMIT_IDEAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`;
                 `\k. ring_pow f ((be:num->B) k) n`] ADIC_LIMIT_IDEAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN a2 /\
          ring_mul f ((h:A->B) pu) z IN
          adic_limit_ideal f a2 (h pu) (\k. ring_pow f (be k) n)
          ==> z IN adic_limit_ideal f a2 (h pu) (\k. ring_pow f (be k) n)`
  (LABEL_TAC "sat") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LIFT_LIMIT_IDEAL_SATURATED THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `j:B`; `w:B`; `a1:B->bool`; `a12:B->bool`; `SUC e * n`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `ws = ring_mul f (ring_pow f w (SUC e * n)) s:B` THEN
  ABBREV_TAC `ax = IMAGE (ring_mul f (ws:B)) n2'` THEN
  ABBREV_TAC `il = adic_limit_ideal f a2 ((h:A->B) pu) be` THEN
  ABBREV_TAC
   `ip = adic_limit_ideal f a2 ((h:A->B) pu) (\k. ring_pow f (be k) n)` THEN
  LFT_BUNDLE_TAC THEN
  SUBGOAL_THEN `!x:B. x IN ax <=> ?y. x = ring_mul f ws y /\ y IN n2'`
  (LABEL_TAC "axc") THENL
   [EXPAND_TAC "ax" THEN REWRITE_TAC[IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ip <=>
          x IN a2 /\
          !k. ?u v. u IN a2 /\ v IN a2 /\
                    x = ring_add f (ring_mul f (ring_pow f (be k) n) u)
                         (ring_mul f (ring_pow f ((h:A->B) pu) (SUC k)) v)`
  (LABEL_TAC "ipc") THENL
   [EXPAND_TAC "ip" THEN REWRITE_TAC[adic_limit_ideal; IN_ELIM_THM];
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[SUBSET]
   (ISPECL [`h:A->B`; `r:A ring`; `f:B ring`; `tf:B->bool`]
           RING_SPAN_SUBSET)) THEN
  SUBGOAL_THEN `!x:B. x IN ip ==> x IN ax` (LABEL_TAC "sep") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `tf:B->bool`;
      `{t:B | t IN ring_span (r,f) (h:A->B) tf /\ t IN ip}`]
     NOETHERIAN_RING_SPAN_SUBMODULE) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN LFT_MEM_TAC;
        SIMP_TAC[];
        LFT_MEM_TAC;
        LFT_MEM_TAC;
        REPEAT STRIP_TAC THEN LFT_MEM_TAC;
        REPEAT STRIP_TAC THEN LFT_MEM_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `tp:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "tps") (LABEL_TAC "tpe")))) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `tp:B->bool`; `ax:B->bool`;
      `ip:B->bool`] RING_SPAN_NAKAYAMA) THEN
    USE_THEN "tpe" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[SUBSET]] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "tps" (fun th ->
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
      LFT_MEM_TAC;
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      X_GEN_TAC `x:B` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `(x:B) IN a2` ASSUME_TAC THENL
         [LFT_MEM_TAC; ALL_TAC] THEN
        USE_THEN "fin" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
        DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `y:B`
          (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))))) THEN
        MAP_EVERY EXISTS_TAC [`y:B`; `u:B`] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          SUBGOAL_THEN `u:B = ring_sub f x y` SUBST1_TAC THENL
           [LFT_RING_LABELS ["xe"] []; LFT_MEM_TAC];
          LFT_RING_LABELS ["xe"] []];
        DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
          (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
        LFT_MEM_TAC];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "ipc" (fun th ->
        FIRST_ASSUM(MP_TAC o SPEC `0` o CONJUNCT2 o
                    GEN_REWRITE_RULE I [th])) THEN
      REWRITE_TAC[ring_pow] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x0"))))) THEN
      USE_THEN "a2d" (MP_TAC o SPEC `0`) THEN REWRITE_TAC[ring_pow] THEN
      DISCH_THEN(X_CHOOSE_THEN `xa:B` (X_CHOOSE_THEN `v0:B`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d0"))))) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f u xa:B`; `ring_add f (ring_mul f v0 u) v:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        USE_THEN "sat" MATCH_MP_TAC THEN CONJ_TAC THENL
         [LFT_MEM_TAC;
          SUBGOAL_THEN
           `ring_mul f ((h:A->B) pu) (ring_add f (ring_mul f v0 u) v) =
            ring_sub f x (ring_mul f u xa)`
          SUBST1_TAC THENL
           [LFT_RING_LABELS ["x0"; "d0"] []; LFT_MEM_TAC]];
        LFT_RING_LABELS ["x0"; "d0"] []]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_span (r,f) (h:A->B) (ring_setpow f il n) ==> x IN ax`
  (LABEL_TAC "sub") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "sep" MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN SPEC_TAC(`x:B`,`x:B`) THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC RING_SPAN_MINIMAL THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      USE_THEN "ipc" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC ADIC_LIMIT_IDEAL_SETPOW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[SUBSET] THEN
  CONJ_TAC THENL [USE_THEN "sub" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (fun th -> UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[th])
   (X_CHOOSE_THEN `n':num` SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `ring_pow f io (SUC n') IN
    ring_span (r,f) (h:A->B) (ring_setpow f il (SUC n'))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW_IN_SETPOW THEN FIRST_ASSUM ACCEPT_TAC;
      LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f io (SUC n') IN (ax:B->bool)` ASSUME_TAC THENL
   [USE_THEN "sub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`; `io:B`; `(be:num->B) 0`;
    `c0:B`; `SUC n'`] RING_POW_CONG_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dn:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ipn"))) THEN
  SUBGOAL_THEN
   `!x:B. x IN ax
          ==> ?u z. u IN a2 /\ z IN ax /\
                    x = ring_add f (ring_mul f (ring_pow f io (SUC n')) u)
                                   (ring_mul f ((h:A->B) pu) z)`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "a2lim" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    USE_THEN "ipc" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT2) THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [GEN_REWRITE_CONV I [ring_pow]
       `ring_pow f ((h:A->B) pu) (SUC 0)`] THEN
    REWRITE_TAC[CONJUNCT1 ring_pow] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x0"))))) THEN
    MAP_EVERY EXISTS_TAC [`u:B`; `ring_sub f v (ring_mul f dn u):B`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "a2e" MATCH_MP_TAC THEN CONJ_TAC THENL
       [LFT_MEM_TAC;
        SUBGOAL_THEN
         `ring_mul f ((h:A->B) pu) (ring_sub f v (ring_mul f dn u)) =
          ring_sub f x (ring_mul f u (ring_pow f io (SUC n')))`
        SUBST1_TAC THENL
         [LFT_RING_LABELS ["x0"; "ipn"] []; LFT_MEM_TAC]];
      LFT_RING_LABELS ["x0"; "ipn"] []];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (n2:B->bool) n2'`;
    `{t:B | t IN ring_carrier f /\
            ?v c. v IN n2 /\ c IN a2 /\
                  ring_mul f ws t =
                  ring_add f (ring_mul f (ring_pow f io (SUC n')) v)
                   (ring_mul f ((h:A->B) pu) (ring_mul f c ws))}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
      REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
      MAP_EVERY X_GEN_TAC [`t1:B`; `t2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `v1:B` (X_CHOOSE_THEN `c1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `v2:B` (X_CHOOSE_THEN `c2:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_add f v1 v2:B`; `ring_add f c1 c2:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"; "q2"] []];
      MAP_EVERY X_GEN_TAC [`d:A`; `t1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `v1:B` (X_CHOOSE_THEN `c1:B`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1"))))))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul f ((h:A->B) d) v1`; `ring_mul f ((h:A->B) d) c1`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["q1"] []];
      X_GEN_TAC `t1:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `xn:B` (X_CHOOSE_THEN `yn:B`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul f ws yn IN (ax:B->bool)` ASSUME_TAC THENL
       [USE_THEN "axc" (fun th -> REWRITE_TAC[th]) THEN
        EXISTS_TAC `yn:B` THEN
        CONJ_TAC THENL [REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "cl" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `z:B`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN MP_TAC th)
                           (LABEL_TAC "wy"))))) THEN
      USE_THEN "axc" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `y2:B`
        (CONJUNCTS_THEN2 (LABEL_TAC "zy") ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`ring_mul f u xn:B`; `ring_mul f xn y2:B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["wy"; "zy"] []]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v9:B` (X_CHOOSE_THEN `c9:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w1")))) o CONJUNCT2) THEN
  MP_TAC(REWRITE_RULE
   [ASSUME `adic_limit_ideal f a2 ((h:A->B) pu) be = il`]
   (ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
      `a2:B->bool`; `a12:B->bool`; `be:num->B`; `e:num`; `ring_neg f c9:B`]
     LIFT_LIMIT_IDEAL_UNIT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) (ring_neg f c9)) IN a2`
  ASSUME_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `aq = ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) (ring_neg f c9))`
  THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `i1:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e3"))))) THEN
  SUBGOAL_THEN
   `!i. ?u z. u IN a2 /\
              z IN ring_span (r,f) (h:A->B) (ring_setpow f il (SUC i)) /\
              ring_mul f aq u = ring_add f (ring_1 f) z`
  (LABEL_TAC "up") THENL
   [INDUCT_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u1:B`; `ring_mul f i1 (ring_1 f):B`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[ring_setpow; ring_setmul; IN_ELIM_THM; IN_SING] THEN
          MAP_EVERY EXISTS_TAC [`i1:B`; `ring_1 f:B`] THEN
          REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE REFL_TAC);
          LFT_MEM_TAC];
        LFT_RING_LABELS ["e3"] []];
      FIRST_X_ASSUM(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `z:B`
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))))) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP
        (REWRITE_RULE[SUBSET] RING_SPAN_SUBSET)) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sub f (ring_add f u u1)
                    (ring_mul f (ring_mul f aq u) u1):B`;
        `ring_neg f (ring_mul f i1 z):B`] THEN
      REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        MATCH_MP_TAC RING_SPAN_NEG THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [CONJUNCT2 ring_setpow] THEN
        MATCH_MP_TAC RING_SPAN_SETMUL_LEFT THEN
        REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC);
        LFT_RING_LABELS ["ih"; "e3"] []]];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "axc" (fun th ->
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [th])) THEN
  DISCH_THEN(X_CHOOSE_THEN `y3:B`
    (CONJUNCTS_THEN2 (LABEL_TAC "xy") ASSUME_TAC)) THEN
  REMOVE_THEN "up" (X_CHOOSE_THEN `uu:B` (X_CHOOSE_THEN `zn:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "un")))) o SPEC `n':num`) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[SUBSET] RING_SPAN_SUBSET)) THEN
  SUBGOAL_THEN
   `x:B =
    ring_sub f
     (ring_mul f (ring_mul f (ring_mul f v9 y3) uu)
                 (ring_pow f io (SUC n')))
     (ring_mul f x zn)`
  SUBST1_TAC THENL
   [LFT_RING_LABELS ["w1"; "xy"; "un"]
     [ASSUME
       `ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) (ring_neg f c9)) =
        aq`];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_SUB THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_SPAN_SETPOW_IDEAL THEN
  EXISTS_TAC `a2:B->bool` THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC));;

(* ------------------------------------------------------------------------- *)
(* Invertible modules: the multiples s n' of an inverse, and roots: if the   *)
(* (n+1)-st power of q is c n' for an invertible (n,n') and c <> 0, then q   *)
(* is invertible with inverse {v | v q inside a}.                            *)
(* ------------------------------------------------------------------------- *)

let IMAGE_MUL_SUBMODULE = prove
 (`!(f:B ring) a nn nn' s.
        a subring_of f /\ ring_submodule f a nn' /\ s IN nn /\
        nn SUBSET ring_carrier f /\
        (!x y. x IN nn /\ y IN nn' ==> ring_mul f x y IN a)
        ==> ring_submodule f a (IMAGE (ring_mul f s) nn') /\
            (!x. x IN IMAGE (ring_mul f s) nn' ==> x IN a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[ring_submodule; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    LFT_MEM_TAC;
    EXISTS_TAC `ring_0 f:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `y2:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `ring_add f y1 y2:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    MAP_EVERY X_GEN_TAC [`c:B`; `x1:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `ring_mul f c y1:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    LFT_MEM_TAC]);;

let INVERTIBLE_ROOT = prove
 (`!r f (h:A->B) a nn nn' q cu i.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        chart_invertible (r,f) h a (nn,nn') /\
        ring_submodule f a q /\ ring_unit f cu /\
        ring_span (r,f) h (ring_setpow f q (SUC i)) =
        IMAGE (ring_mul f cu) nn'
        ==> chart_invertible (r,f) h a
             (q,{v | v IN ring_carrier f /\
                     !x. x IN q ==> ring_mul f v x IN a})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[chart_invertible; ring_unit] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 6; 7]) THEN
    LABEL_TAC "one" (el 5 l) THEN
    X_CHOOSE_THEN `ci:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cc1"))
     (el 8 l) THEN
    LABEL_TAC "rt" (el 9 l)) THEN
  SUBGOAL_THEN
   `(!z. z IN ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i))
         ==> ?y. y IN nn' /\ z = ring_mul f cu y) /\
    (!y. y IN nn'
         ==> ring_mul f cu y IN
             ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "rt1") (LABEL_TAC "rt2")) THENL
   [REMOVE_THEN "rt" (fun th -> REWRITE_TAC[th; IN_IMAGE]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  MP_TAC(ISPECL [`f:B ring`; `q:B->bool`; `i:num`] RING_SETPOW_SUBSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET] THEN DISCH_TAC] THEN
  ABBREV_TAC
   `qv = {v:B | v IN ring_carrier f /\
                !x. x IN q ==> ring_mul f v x IN a}` THEN
  SUBGOAL_THEN
   `!v:B. v IN qv <=>
          v IN ring_carrier f /\ !x. x IN q ==> ring_mul f v x IN a`
  (LABEL_TAC "qv") THENL
   [EXPAND_TAC "qv" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!v x:B. v IN qv /\ x IN q ==> ring_mul f v x IN a`
  ASSUME_TAC THENL
   [USE_THEN "qv" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:B. v IN qv ==> v IN ring_carrier f` ASSUME_TAC THENL
   [USE_THEN "qv" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_submodule; SUBSET] THEN
    USE_THEN "qv" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      LFT_MEM_TAC;
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`v1:B`; `v2:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      LFT_MEM_AS `ring_add f (ring_mul f v1 x) (ring_mul f v2 x):B`;
      MAP_EVERY X_GEN_TAC [`c:B`; `v1:B`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      LFT_MEM_AS `ring_mul f c (ring_mul f v1 x):B`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    LFT_MEM_AS `ring_mul f y x:B`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z:B. x IN nn /\
            z IN ring_span (r,f) (h:A->B) (ring_setpow f q (SUC i))
            ==> ring_mul f ci (ring_mul f x z) IN
                ring_span (r,f) h (ring_setmul f q qv)`
  (LABEL_TAC "ca") THENL
   [X_GEN_TAC `x:B` THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setpow f (q:B->bool) (SUC i)`;
      `{z:B | z IN ring_carrier f /\
              ring_mul f ci (ring_mul f x z) IN
              ring_span (r,f) (h:A->B) (ring_setmul f q qv)}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        LFT_MEM_AS `ring_0 f:B`;
        MAP_EVERY X_GEN_TAC [`z1:B`; `z2:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_add f (ring_mul f ci (ring_mul f x z1))
                                 (ring_mul f ci (ring_mul f x z2)):B`];
        MAP_EVERY X_GEN_TAC [`c:A`; `z1:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [LFT_MEM_TAC;
          LFT_MEM_AS `ring_mul f ((h:A->B) c)
                                 (ring_mul f ci (ring_mul f x z1))`];
        X_GEN_TAC `z1:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o REWRITE_RULE[ring_setpow; ring_setmul; IN_ELIM_THM])) THEN
        DISCH_THEN(X_CHOOSE_THEN `q1:B` (X_CHOOSE_THEN `z0:B`
          (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC))) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `ring_mul f ci (ring_mul f x z0):B IN qv`
        ASSUME_TAC THENL
         [USE_THEN "qv" (fun th -> REWRITE_TAC[th]) THEN
          CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
          X_GEN_TAC `q0:B` THEN DISCH_TAC THEN
          USE_THEN "rt1" (MP_TAC o SPEC `ring_mul f q0 z0:B`) THEN
          ANTS_TAC THENL
           [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
             [REWRITE_TAC[ring_setpow; ring_setmul; IN_ELIM_THM] THEN
              MAP_EVERY EXISTS_TAC [`q0:B`; `z0:B`] THEN ASM_REWRITE_TAC[];
              LFT_MEM_TAC];
            DISCH_THEN(X_CHOOSE_THEN `y0:B`
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0")))] THEN
          SUBGOAL_THEN
           `ring_mul f (ring_mul f ci (ring_mul f x z0)) q0:B =
            ring_mul f x y0`
          SUBST1_TAC THENL
           [LFT_RING_LABELS ["e0"; "cc1"] []; LFT_MEM_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul f ci (ring_mul f x (ring_mul f q1 z0)):B =
          ring_mul f q1 (ring_mul f ci (ring_mul f x z0))`
        SUBST1_TAC THENL [LFT_RING_WITH []; ALL_TAC] THEN
        MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
          MAP_EVERY EXISTS_TAC
           [`q1:B`; `ring_mul f ci (ring_mul f x z0):B`] THEN
          ASM_REWRITE_TAC[];
          LFT_MEM_TAC]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "one" MP_TAC THEN
  SPEC_TAC(`ring_1 f:B`,`u:B`) THEN REWRITE_TAC[GSYM SUBSET] THEN
  MATCH_MP_TAC RING_SPAN_MINIMAL THEN REPEAT CONJ_TAC THENL
   [LFT_MEM_TAC;
    REPEAT STRIP_TAC THEN LFT_MEM_TAC;
    REPEAT STRIP_TAC THEN LFT_MEM_TAC;
    REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `u:B` THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[ring_setmul; IN_ELIM_THM] o
      CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    SUBGOAL_THEN
     `ring_mul f x y:B = ring_mul f ci (ring_mul f x (ring_mul f cu y))`
    SUBST1_TAC THENL [LFT_RING_LABELS ["cc1"] []; ALL_TAC] THEN
    USE_THEN "ca" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "rt2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Transfer along the powers of an element c: if every generator x has some  *)
(* c^k x in the target, so has every product and every element of the span.  *)
(* ------------------------------------------------------------------------- *)

let RING_SETPOW_POWER_TRANSFER = prove
 (`!(f:B ring) c m m'.
        c IN ring_carrier f /\ m SUBSET ring_carrier f /\
        (!x. x IN m ==> ?k. ring_mul f (ring_pow f c k) x IN m')
        ==> !i x. x IN ring_setpow f m i
                  ==> ?k. ring_mul f (ring_pow f c k) x IN
                          ring_setpow f m' i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_setpow; IN_SING] THENL
   [X_GEN_TAC `x:B` THEN DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[ring_pow] THEN LFT_RING_WITH [];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B ring`; `m:B->bool`; `i:num`] RING_SETPOW_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  X_GEN_TAC `x:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k2:num` o C MATCH_MP
    (ASSUME `(z:B) IN ring_setpow f m i`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `k1:num` o C MATCH_MP
    (ASSUME `(y:B) IN m`)) THEN
  EXISTS_TAC `k1 + k2:num` THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul f (ring_pow f c k1) y:B`;
    `ring_mul f (ring_pow f c k2) z:B`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  LFT_RING_WITH [LFT_POW_ADD_THM `c:B` `k1:num` `k2:num`]);;

let RING_SPAN_POWER_TRANSFER = prove
 (`!r f (h:A->B) a m c t.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!d. d IN ring_carrier r ==> h d IN a) /\
        ring_submodule f a m /\ c IN a /\
        (!x. x IN t ==> ?k. ring_mul f (ring_pow f c k) x IN m)
        ==> !x. x IN ring_span (r,f) h t
                ==> ?k. ring_mul f (ring_pow f c k) x IN m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4]) THEN
    LABEL_TAC "gen" (el 5 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier f` ASSUME_TAC THENL
   [LFT_MEM_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `r:A ring`; `f:B ring`; `t:B->bool`;
    `{x:B | x IN ring_carrier f /\
            ?k. ring_mul f (ring_pow f c k) x IN m}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      EXISTS_TAC `0` THEN LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k2:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `k1 + k2:num` THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f c (k1 + k2)) (ring_add f x1 x2):B =
        ring_add f
         (ring_mul f (ring_pow f c k2) (ring_mul f (ring_pow f c k1) x1))
         (ring_mul f (ring_pow f c k1) (ring_mul f (ring_pow f c k2) x2))`
      SUBST1_TAC THENL
       [LFT_RING_WITH [LFT_POW_ADD_THM `c:B` `k1:num` `k2:num`];
        LFT_MEM_TAC];
      MAP_EVERY X_GEN_TAC [`d:A`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN EXISTS_TAC `k1:num` THEN
      LFT_MEM_AS
       `ring_mul f ((h:A->B) d) (ring_mul f (ring_pow f c k1) x1)`;
      X_GEN_TAC `x1:B` THEN STRIP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "gen" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th ->
      X_GEN_TAC `x:B` THEN DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Powers of an ideal: the span of the (i+1)-fold products is a submodule,   *)
(* it lies inside the ideal; powers of a multiple c m.                       *)
(* ------------------------------------------------------------------------- *)

let RING_SPAN_SETPOW_SUBMODULE = prove
 (`!r f (h:A->B) a m i.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        ring_submodule f a m
        ==> ring_submodule f a
             (ring_span (r,f) h (ring_setpow f m (SUC i)))`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [ring_submodule] THEN
  REWRITE_TAC[RING_SPAN_SUBSET; RING_SPAN_0; RING_SPAN_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_SETPOW_IDEAL THEN
  EXISTS_TAC `a:B->bool` THEN ASM_REWRITE_TAC[]);;

let RING_SETPOW_IDEAL_SUBSET = prove
 (`!r f (h:A->B) a m.
        ring_homomorphism (r,f) h /\ a subring_of f /\
        (!d. d IN ring_carrier r ==> h d IN a) /\
        ring_submodule f a m /\ (!x. x IN m ==> x IN a)
        ==> (!i x. x IN ring_setpow f m i ==> x IN a) /\
            (!i x. x IN ring_span (r,f) h (ring_setpow f m (SUC i))
                   ==> x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RULES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ring_setpow; IN_SING] THENL
     [X_GEN_TAC `x:B` THEN DISCH_THEN SUBST1_TAC THEN LFT_MEM_TAC;
      X_GEN_TAC `x:B` THEN REWRITE_TAC[ring_setmul; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
      LFT_MEM_TAC];
    DISCH_THEN(fun th ->
      X_GEN_TAC `i:num` THEN ASSUME_TAC(SPEC `i:num` th)) THEN
    REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC RING_SPAN_MINIMAL THEN REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      REWRITE_TAC[SUBSET; IN_INTER; ring_setpow; ring_setmul;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B`
        (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) o CONJUNCT2) THEN
      LFT_MEM_AS `ring_mul f z y:B`]]);;

let RING_SETPOW_IMAGE_MUL = prove
 (`!(f:B ring) c m i.
        c IN ring_carrier f /\ m SUBSET ring_carrier f
        ==> ring_setpow f (IMAGE (ring_mul f c) m) i =
            IMAGE (ring_mul f (ring_pow f c i)) (ring_setpow f m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ring_setpow; ring_pow] THENL
   [REWRITE_TAC[IMAGE_CLAUSES] THEN SIMP_TAC[RING_MUL_LID; RING_1];
    MATCH_MP_TAC RING_SETMUL_IMAGE_MUL THEN
    ASM_SIMP_TAC[RING_POW; RING_SETPOW_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The first chart: for an ideal il of a2 whose (i+1)-st power is the ideal  *)
(* (w^mm s) n2' of a section s that generates modulo p, the ideal            *)
(* {x in a1 | some w^k x in il} of a1 has (i+1)-st power s n1'.              *)
(* ------------------------------------------------------------------------- *)

let LFT_SUBMODULE_FOR (m:term) : tactic = fun (asl,w as gl) ->
  let ths = map snd asl in
  let mth = find (fun th ->
    can (term_match [] `ring_submodule (f:B ring) a m`) (concl th) &&
    rand(concl th) = m) ths in
  let a = rand(rator(concl mth)) in
  let sth = find (fun th ->
    can (term_match [] `(a:B->bool) subring_of (f:B ring)`) (concl th) &&
    lhand(concl th) = a) ths in
  STRIP_ASSUME_TAC (MATCH_MP RING_SUBMODULE_RULES (CONJ sth mth)) gl;;

let LIFT_ROOT_IDEAL_CHART1 = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' il s mm i.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        ring_submodule f a2 il /\ (!x. x IN il ==> x IN a2) /\
        s IN n1 /\
        (?y c. y IN n1' /\ c IN a1 /\
               ring_mul f s y =
               ring_add f (ring_1 f) (ring_mul f (h pu) c)) /\
        ring_span (r,f) h (ring_setpow f il (SUC i)) =
        IMAGE (ring_mul f (ring_mul f (ring_pow f w mm) s)) n2'
        ==> ring_submodule f a1
             {x | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il} /\
            (!x. x IN IMAGE (ring_mul f s) n1'
                 ==> x IN {x | x IN a1 /\
                               ?k. ring_mul f (ring_pow f w k) x IN il}) /\
            ring_span (r,f) h
             (ring_setpow f
               {x | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il}
               (SUC i)) =
            IMAGE (ring_mul f s) n1'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4]) THEN
    LABEL_TAC "dat" (el 0 l) THEN
    X_CHOOSE_THEN `y0:B` (X_CHOOSE_THEN `c0:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b1")))) (el 5 l) THEN
    LABEL_TAC "rt" (el 6 l)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`] LIFT_BUNDLE_DUAL_GLUE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dg") (LABEL_TAC "dg2")) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN ring_span (r,f) (h:A->B) (ring_setpow f il (SUC i))
         ==> ?y. y IN n2' /\
                 z = ring_mul f (ring_mul f (ring_pow f w mm) s) y) /\
    (!y. y IN n2'
         ==> ring_mul f (ring_mul f (ring_pow f w mm) s) y IN
             ring_span (r,f) (h:A->B) (ring_setpow f il (SUC i)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "rt1") (LABEL_TAC "rt2")) THENL
   [REMOVE_THEN "rt" (fun th -> REWRITE_TAC[th; IN_IMAGE]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a2:B->bool`; `il:B->bool`]
   RING_SETPOW_IDEAL_SUBSET) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SPEC `SUC i`)
    (LABEL_TAC "p1" o SPEC `i:num`)) THEN
  ABBREV_TAC
   `jl = {x:B | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il}` THEN
  SUBGOAL_THEN
   `!x:B. x IN jl <=>
          x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il`
  (LABEL_TAC "jl") THENL
   [EXPAND_TAC "jl" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN jl ==> x IN a1` ASSUME_TAC THENL
   [USE_THEN "jl" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `ring_submodule f a1 (jl:B->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_submodule; SUBSET] THEN
    USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN LFT_MEM_TAC;
      LFT_MEM_TAC;
      EXISTS_TAC `0` THEN LFT_MEM_AS `ring_0 f:B`;
      MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k2:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `k1 + k2:num` THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f w (k1 + k2)) (ring_add f x1 x2):B =
        ring_add f
         (ring_mul f (ring_pow f w k2) (ring_mul f (ring_pow f w k1) x1))
         (ring_mul f (ring_pow f w k1) (ring_mul f (ring_pow f w k2) x2))`
      SUBST1_TAC THENL
       [LFT_RING_WITH [LFT_POW_ADD_THM `w:B` `k1:num` `k2:num`];
        LFT_MEM_TAC];
      MAP_EVERY X_GEN_TAC [`c:B`; `x1:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k1:num`))) THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `?k2. ring_mul f (ring_pow f w k2) (c:B) IN a2`
      (X_CHOOSE_TAC `k2:num`) THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
      EXISTS_TAC `k2 + k1:num` THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f w (k2 + k1)) (ring_mul f c x1):B =
        ring_mul f (ring_mul f (ring_pow f w k2) c)
                   (ring_mul f (ring_pow f w k1) x1)`
      SUBST1_TAC THENL
       [LFT_RING_WITH [LFT_POW_ADD_THM `w:B` `k2:num` `k1:num`];
        LFT_MEM_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a1:B->bool`; `n1:B->bool`; `n1':B->bool`; `s:B`]
   IMAGE_MUL_SUBMODULE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN IMAGE (ring_mul f s) n1' ==> x IN jl`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    USE_THEN "dg" (X_CHOOSE_TAC `k:num` o C MATCH_MP
      (ASSUME `(y:B) IN n1'`)) THEN
    EXISTS_TAC `mm + k:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f w (mm + k)) (ring_mul f s y):B =
      ring_mul f (ring_mul f (ring_pow f w mm) s)
                 (ring_mul f (ring_pow f w k) y)`
    SUBST1_TAC THENL
     [LFT_RING_WITH [LFT_POW_ADD_THM `w:B` `mm:num` `k:num`]; ALL_TAC] THEN
    USE_THEN "p1" MATCH_MP_TAC THEN USE_THEN "rt2" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f s y0:B IN IMAGE (ring_mul f s) n1'`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `jl:B->bool`; `i:num`]
   RING_SPAN_SETPOW_SUBMODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `jl:B->bool`]
   RING_SETPOW_IDEAL_SUBSET) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SPEC `SUC i`)
    (ASSUME_TAC o SPEC `i:num`)) THEN
  MAP_EVERY LFT_SUBMODULE_FOR
   [`jl:B->bool`; `IMAGE (ring_mul f (s:B)) n1'`;
    `ring_span (r,f) (h:A->B) (ring_setpow f jl (SUC i))`] THEN
  SUBGOAL_THEN
   `!x. x IN ring_span (r,f) (h:A->B) (ring_setpow f jl (SUC i))
        ==> ?k. ring_mul f (ring_pow f j k) x IN
                IMAGE (ring_mul f s) n1'`
  (LABEL_TAC "f1") THENL
   [MATCH_MP_TAC RING_SPAN_POWER_TRANSFER THEN EXISTS_TAC `a1:B->bool` THEN
    REPLICATE_TAC 5 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `w:B`; `jl:B->bool`; `il:B->bool`]
      RING_SETPOW_POWER_TRANSFER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC;
        USE_THEN "jl" (fun th -> SIMP_TAC[th])];
      DISCH_THEN(MP_TAC o SPECL [`SUC i`; `x:B`])] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    USE_THEN "rt1" (MP_TAC o SPEC `ring_mul f (ring_pow f w k) x:B`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_SPAN_INC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC];
      DISCH_THEN(X_CHOOSE_THEN `y:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0")))] THEN
    USE_THEN "dg2" (X_CHOOSE_TAC `l:num` o C MATCH_MP
      (ASSUME `(y:B) IN n2'`)) THEN
    EXISTS_TAC `mm + l:num` THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `ring_mul f (ring_pow f j k) (ring_mul f (ring_pow f j l) y):B` THEN
    CONJ_TAC THENL [ALL_TAC; LFT_MEM_TAC] THEN
    LFT_RING_LABELS ["e0"]
     [LFT_POW_ADD_THM `j:B` `mm:num` `l:num`; LFT_JW_THM `k:num`;
      LFT_JW_THM `mm:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_span (r,f) (h:A->B) (ring_setpow f il (SUC i))
        ==> ?k. ring_mul f (ring_pow f j k) u IN
                ring_span (r,f) h (ring_setpow f jl (SUC i))`
  (LABEL_TAC "f2") THENL
   [MATCH_MP_TAC RING_SPAN_POWER_TRANSFER THEN EXISTS_TAC `a1:B->bool` THEN
    REPLICATE_TAC 5 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:B ring`; `j:B`; `il:B->bool`; `jl:B->bool`]
      RING_SETPOW_POWER_TRANSFER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN LFT_MEM_TAC;
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `?k. ring_mul f (ring_pow f j k) (y:B) IN a1`
        (X_CHOOSE_TAC `k:num`) THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
        EXISTS_TAC `k:num` THEN
        USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        EXISTS_TAC `k:num` THEN
        SUBGOAL_THEN
         `ring_mul f (ring_pow f w k)
                     (ring_mul f (ring_pow f j k) y):B = y`
        SUBST1_TAC THENL
         [LFT_RING_WITH [LFT_JW_THM `k:num`]; FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN(MP_TAC o SPECL [`SUC i`; `u:B`])] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
    MATCH_MP_TAC RING_SPAN_INC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN IMAGE (ring_mul f s) n1'
        ==> ?k. ring_mul f (ring_pow f j k) x IN
                ring_span (r,f) (h:A->B) (ring_setpow f jl (SUC i))`
  (LABEL_TAC "f3") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "dg" (X_CHOOSE_TAC `l:num` o C MATCH_MP
      (ASSUME `(y:B) IN n1'`)) THEN
    USE_THEN "f2" (MP_TAC o SPEC
     `ring_mul f (ring_mul f (ring_pow f w mm) s)
                 (ring_mul f (ring_pow f w l) y):B`) THEN
    ANTS_TAC THENL
     [USE_THEN "rt2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `k:num` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f j k) (ring_mul f s y):B =
      ring_mul f (ring_mul f (ring_pow f j mm) (ring_pow f j l))
       (ring_mul f (ring_pow f j k)
         (ring_mul f (ring_mul f (ring_pow f w mm) s)
                     (ring_mul f (ring_pow f w l) y)))`
    SUBST1_TAC THENL
     [LFT_RING_WITH [LFT_JW_THM `mm:num`; LFT_JW_THM `l:num`];
      LFT_MEM_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a1:B->bool`; `(h:A->B) pu`; `ring_mul f s y0:B`;
    `ring_1 f:B`; `c0:B`; `SUC i`] RING_POW_CONG_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_MEM_TAC; LFT_MEM_TAC;
      FIRST_ASSUM ACCEPT_TAC; USE_THEN "b1" ACCEPT_TAC];
    REWRITE_TAC[RING_POW_ONE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b2")))] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:B` THEN EQ_TAC THEN
  DISCH_TAC THENL
   [USE_THEN "f1" (X_CHOOSE_TAC `k:num` o C MATCH_MP (ASSUME
     `(x:B) IN ring_span (r,f) (h:A->B) (ring_setpow f jl (SUC i))`)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`;
      `a1:B->bool`; `a2:B->bool`; `a12:B->bool`;
      `IMAGE (ring_mul f (s:B)) n1'`; `x:B`; `k:num`]
     LIFT_CHART_J_REGULAR) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_mul f s y0:B`; `c0:B`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THENL [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC]];
    USE_THEN "f3" (X_CHOOSE_TAC `k:num` o C MATCH_MP (ASSUME
     `(x:B) IN IMAGE (ring_mul f s) n1'`)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`;
      `a1:B->bool`; `a2:B->bool`; `a12:B->bool`;
      `ring_span (r,f) (h:A->B) (ring_setpow f jl (SUC i))`; `x:B`;
      `k:num`]
     LIFT_CHART_J_REGULAR) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_pow f (ring_mul f s y0) (SUC i):B`; `c1:B`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_POW_IN_SETPOW THEN LFT_MEM_TAC; LFT_MEM_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "b2" ACCEPT_TAC];
      CONJ_TAC THENL [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The root bundle: (jl, its dual, j^m il, its dual) is a bundle whose       *)
(* (i+1)-st power is s (n1',n2').                                            *)
(* ------------------------------------------------------------------------- *)

let RING_SUBMODULE_IMAGE_MUL = prove
 (`!(f:B ring) a m c.
        a subring_of f /\ ring_submodule f a m /\ c IN ring_carrier f
        ==> ring_submodule f a (IMAGE (ring_mul f c) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_CLOSURE_RULES) THEN
  LFT_SUBMODULE_TAC THEN
  REWRITE_TAC[ring_submodule; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    LFT_MEM_TAC;
    EXISTS_TAC `ring_0 f:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    MAP_EVERY X_GEN_TAC [`x1:B`; `x2:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `y2:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `ring_add f y1 y2:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC];
    MAP_EVERY X_GEN_TAC [`d:B`; `x1:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y1:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    EXISTS_TAC `ring_mul f d y1:B` THEN
    CONJ_TAC THENL [LFT_RING_WITH []; LFT_MEM_TAC]]);;

let LIFT_ROOT_BUNDLE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' il s m i.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        ring_submodule f a2 il /\ (!x. x IN il ==> x IN a2) /\
        s IN n1 /\ ~(s = ring_0 f) /\
        (?y c. y IN n1' /\ c IN a1 /\
               ring_mul f s y =
               ring_add f (ring_1 f) (ring_mul f (h pu) c)) /\
        ring_span (r,f) h (ring_setpow f il (SUC i)) =
        IMAGE (ring_mul f (ring_mul f (ring_pow f w (m * SUC i)) s)) n2'
        ==> lift_bundle (r,f) h (j,w) (a1,a2)
             ({x | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il},
              {v | v IN ring_carrier f /\
                   !x. x IN {x | x IN a1 /\
                                 ?k. ring_mul f (ring_pow f w k) x IN il}
                       ==> ring_mul f v x IN a1},
              IMAGE (ring_mul f (ring_pow f j m)) il,
              {v | v IN ring_carrier f /\
                   !x. x IN IMAGE (ring_mul f (ring_pow f j m)) il
                       ==> ring_mul f v x IN a2}) /\
            (!x. x IN IMAGE (ring_mul f s) n1'
                 ==> x IN {x | x IN a1 /\
                               ?k. ring_mul f (ring_pow f w k) x IN il}) /\
            ring_span (r,f) h
             (ring_setpow f
               {x | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il}
               (SUC i)) =
            IMAGE (ring_mul f s) n1' /\
            ring_span (r,f) h
             (ring_setpow f (IMAGE (ring_mul f (ring_pow f j m)) il)
                            (SUC i)) =
            IMAGE (ring_mul f s) n2'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 3; 4; 5]) THEN
    LABEL_TAC "dat" (el 0 l) THEN LABEL_TAC "ex" (el 6 l) THEN
    LABEL_TAC "rt" (el 7 l)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `il:B->bool`; `s:B`; `m * SUC i`; `i:num`]
   LIFT_ROOT_IDEAL_CHART1) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `jl = {x:B | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r1"))) THEN
  SUBGOAL_THEN
   `!x:B. x IN jl <=>
          x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il`
  (LABEL_TAC "jl") THENL
   [EXPAND_TAC "jl" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [lift_bundle] th) in
    MAP_EVERY ASSUME_TAC c THEN
    MAP_EVERY (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible])
     [el 0 c; el 1 c]) THEN
  LFT_SETUP_TAC THEN LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN `ring_unit f (s:B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:B ring`; `s:B`] FIELD_UNIT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL [LFT_MEM_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `ql = IMAGE (ring_mul f (ring_pow f j m)) (il:B->bool)` THEN
  SUBGOAL_THEN
   `!x:B. x IN ql <=> ?u. u IN il /\ x = ring_mul f (ring_pow f j m) u`
  (LABEL_TAC "ql") THENL
   [EXPAND_TAC "ql" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_submodule f a2 (ql:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ql" THEN MATCH_MP_TAC RING_SUBMODULE_IMAGE_MUL THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC];
    ALL_TAC] THEN
  LFT_SUBMODULE_FOR `ql:B->bool` THEN
  SUBGOAL_THEN
   `ring_span (r,f) (h:A->B) (ring_setpow f ql (SUC i)) =
    IMAGE (ring_mul f s) n2'`
  (LABEL_TAC "r2") THENL
   [EXPAND_TAC "ql" THEN
    MP_TAC(ISPECL
     [`f:B ring`; `ring_pow f j m:B`; `il:B->bool`; `SUC i`]
     RING_SETPOW_IMAGE_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [LFT_MEM_TAC; REWRITE_TAC[SUBSET] THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setpow f (il:B->bool) (SUC i)`;
      `ring_pow f (ring_pow f j m) (SUC i):B`] RING_SPAN_IMAGE_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        LFT_MEM_TAC;
        MATCH_MP_TAC RING_SETPOW_SUBSET THEN REWRITE_TAC[SUBSET] THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rt" SUBST1_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `u:B` (CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
      EXISTS_TAC `y:B` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      LFT_RING_WITH
       [UNDISCH(ISPECL [`f:B ring`; `j:B`; `m:num`; `SUC i`] RING_POW_MUL);
        LFT_JW_THM `m * SUC i`];
      DISCH_THEN(X_CHOOSE_THEN `y:B`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      EXISTS_TAC
       `ring_mul f (ring_mul f (ring_pow f w (m * SUC i)) s) y:B` THEN
      CONJ_TAC THENL
       [LFT_RING_WITH
         [UNDISCH(ISPECL [`f:B ring`; `j:B`; `m:num`; `SUC i`]
            RING_POW_MUL);
          LFT_JW_THM `m * SUC i`];
        EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a1:B->bool`; `n1:B->bool`;
    `n1':B->bool`; `jl:B->bool`; `s:B`; `i:num`] INVERTIBLE_ROOT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `a2:B->bool`; `n2:B->bool`;
    `n2':B->bool`; `ql:B->bool`; `s:B`; `i:num`] INVERTIBLE_ROOT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  GEN_REWRITE_TAC I [lift_bundle] THEN
  REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k:num`)) THEN
    EXISTS_TAC `k:num` THEN USE_THEN "ql" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC
     `ring_mul f (ring_pow f w m) (ring_mul f (ring_pow f w k) x):B` THEN
    CONJ_TAC THENL [LFT_MEM_TAC; LFT_RING_WITH [LFT_JW_THM `m:num`]];
    X_GEN_TAC `x:B` THEN USE_THEN "ql" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `?k. ring_mul f (ring_pow f j k) (u:B) IN a1`
    (X_CHOOSE_TAC `k:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
    EXISTS_TAC `k:num` THEN USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [LFT_MEM_AS
       `ring_mul f (ring_pow f j m) (ring_mul f (ring_pow f j k) u):B`;
      EXISTS_TAC `k + m:num` THEN
      SUBGOAL_THEN
       `ring_mul f (ring_pow f w (k + m))
         (ring_mul f (ring_pow f j k) (ring_mul f (ring_pow f j m) u)):B =
        u`
      SUBST1_TAC THENL
       [LFT_RING_WITH
         [LFT_POW_ADD_THM `w:B` `k:num` `m:num`; LFT_JW_THM `k:num`;
          LFT_JW_THM `m:num`];
        FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* The trivialization of the root bundle modulo p: (b, 1, j^m io, t).        *)
(* ------------------------------------------------------------------------- *)

let LIFT_ROOT_TRIV = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 il m io c b cb.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        ring_submodule f a2 il /\ (!x. x IN il ==> x IN a2) /\
        (!z. z IN a2 /\ ring_mul f (h pu) z IN il ==> z IN il) /\
        (!x. x IN il
             ==> ?u v. u IN a2 /\ v IN a2 /\
                       x = ring_add f (ring_mul f (ring_pow f w m) u)
                                      (ring_mul f (h pu) v)) /\
        io IN il /\ c IN a2 /\
        io = ring_add f (ring_pow f w m) (ring_mul f (h pu) c) /\
        b IN {x | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il} /\
        cb IN a1 /\ b = ring_add f (ring_1 f) (ring_mul f (h pu) cb) /\
        chart_invertible (r,f) h a2
         (IMAGE (ring_mul f (ring_pow f j m)) il,
          {v | v IN ring_carrier f /\
               !x. x IN IMAGE (ring_mul f (ring_pow f j m)) il
                   ==> ring_mul f v x IN a2})
        ==> ?t. lift_triv f (h pu) j (a1,a2)
                 ({x | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il},
                  {v | v IN ring_carrier f /\
                       !x. x IN {x | x IN a1 /\
                                     ?k. ring_mul f (ring_pow f w k) x IN
                                         il}
                           ==> ring_mul f v x IN a1},
                  IMAGE (ring_mul f (ring_pow f j m)) il,
                  {v | v IN ring_carrier f /\
                       !x. x IN IMAGE (ring_mul f (ring_pow f j m)) il
                           ==> ring_mul f v x IN a2})
                 (b,ring_1 f,ring_mul f (ring_pow f j m) io,t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0; 1; 2; 5; 6; 9]) THEN
    LABEL_TAC "dat" (el 0 l) THEN LABEL_TAC "sat" (el 3 l) THEN
    LABEL_TAC "k0" (el 4 l) THEN LABEL_TAC "io" (SYM(el 7 l)) THEN
    LABEL_TAC "bj" (el 8 l) THEN LABEL_TAC "b1" (SYM(el 10 l)) THEN
    LABEL_TAC "inv" (el 11 l)) THEN
  ABBREV_TAC
   `jl = {x:B | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il}` THEN
  ABBREV_TAC `ql = IMAGE (ring_mul f (ring_pow f j m)) (il:B->bool)` THEN
  ABBREV_TAC
   `qv = {v:B | v IN ring_carrier f /\
                !x. x IN ql ==> ring_mul f v x IN a2}` THEN
  ABBREV_TAC
   `jv = {v:B | v IN ring_carrier f /\
                !x. x IN jl ==> ring_mul f v x IN a1}` THEN
  SUBGOAL_THEN
   `!x:B. x IN jl <=>
          x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il`
  (LABEL_TAC "jl") THENL
   [EXPAND_TAC "jl" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN jl ==> x IN a1` ASSUME_TAC THENL
   [USE_THEN "jl" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ql <=> ?u. u IN il /\ x = ring_mul f (ring_pow f j m) u`
  (LABEL_TAC "ql") THENL
   [EXPAND_TAC "ql" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:B. v IN jv <=>
          v IN ring_carrier f /\ !x. x IN jl ==> ring_mul f v x IN a1`
  (LABEL_TAC "jv") THENL
   [EXPAND_TAC "jv" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  USE_THEN "inv" (fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [chart_invertible] th) in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 2 l] THEN
    LABEL_TAC "one" (el 3 l)) THEN
  LFT_SETUP_TAC THEN LFT_SUBMODULE_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN il
          ==> ?u x'. u IN a2 /\ x' IN il /\
                     x = ring_add f (ring_mul f u io)
                                    (ring_mul f ((h:A->B) pu) x')`
  (LABEL_TAC "dec") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "k0" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))))) THEN
    MAP_EVERY EXISTS_TAC [`u:B`; `ring_sub f v (ring_mul f c u):B`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "sat" MATCH_MP_TAC THEN
      CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul f ((h:A->B) pu) (ring_sub f v (ring_mul f c u)) =
        ring_sub f x (ring_mul f u io)`
      SUBST1_TAC THENL [LFT_RING_LABELS ["xe"; "io"] []; LFT_MEM_TAC];
      LFT_RING_LABELS ["xe"; "io"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t ct. t IN qv /\ ct IN a2 /\
           ring_mul f (ring_mul f (ring_pow f j m) io) t =
           ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) ct)`
  (X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `ct:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t2"))))) THENL
   [MP_TAC(ISPECL
     [`h:A->B`; `r:A ring`; `f:B ring`; `ring_setmul f (ql:B->bool) qv`;
      `{z:B | z IN ring_carrier f /\
              ?y c'. y IN qv /\ c' IN a2 /\
                     z = ring_add f
                          (ring_mul f (ring_mul f (ring_pow f j m) io) y)
                          (ring_mul f ((h:A->B) pu) c')}`]
     RING_SPAN_MINIMAL) THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_INTER] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [LFT_MEM_TAC;
        MAP_EVERY EXISTS_TAC [`ring_0 f:B`; `ring_0 f:B`] THEN
        REPEAT CONJ_TAC THENL [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_WITH []];
        MAP_EVERY X_GEN_TAC [`z1:B`; `z2:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `y1:B` (X_CHOOSE_THEN `c1:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z1"))))))
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `y2:B` (X_CHOOSE_THEN `c2:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z2"))))))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`ring_add f y1 y2:B`; `ring_add f c1 c2:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["z1"; "z2"] []];
        MAP_EVERY X_GEN_TAC [`d:A`; `z1:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `y1:B` (X_CHOOSE_THEN `c1:B`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z1"))))))) THEN
        CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_mul f ((h:A->B) d) y1`; `ring_mul f ((h:A->B) d) c1`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["z1"] []];
        X_GEN_TAC `z:B` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (MP_TAC o REWRITE_RULE[ring_setmul; IN_ELIM_THM])) THEN
        DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `v:B`
         (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "xq") ASSUME_TAC)
           SUBST_ALL_TAC))) THEN
        USE_THEN "ql" (fun th ->
          REMOVE_THEN "xq" (X_CHOOSE_THEN `x0:B`
            (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) o
            REWRITE_RULE[th])) THEN
        USE_THEN "dec" (MP_TAC o SPEC `x0:B`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `x1:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))))) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`ring_mul f u v:B`;
          `ring_mul f (ring_mul f (ring_pow f j m) x1) v:B`] THEN
        REPEAT CONJ_TAC THENL
         [LFT_MEM_TAC;
          SUBGOAL_THEN `ring_mul f (ring_pow f j m) x1:B IN ql`
          ASSUME_TAC THENL
           [USE_THEN "ql" (fun th -> REWRITE_TAC[th]) THEN
            EXISTS_TAC `x1:B` THEN ASM_REWRITE_TAC[];
            LFT_MEM_TAC];
          LFT_RING_LABELS ["xe"] []]];
      DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`)] THEN
    ANTS_TAC THENL [USE_THEN "one" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` (X_CHOOSE_THEN `c1:B`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1" o SYM)))) o
     CONJUNCT2) THEN
    MAP_EVERY EXISTS_TAC [`t:B`; `ring_neg f c1:B`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_RING_LABELS ["t1"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?kt. ring_mul f (ring_pow f j kt)
           (ring_sub f cb (ring_mul f (ring_pow f j m) c)):B IN jl`
  (X_CHOOSE_TAC `kt:num`) THENL
   [ABBREV_TAC `zt = ring_sub f cb (ring_mul f (ring_pow f j m) c):B` THEN
    SUBGOAL_THEN `(zt:B) IN a12` ASSUME_TAC THENL
     [EXPAND_TAC "zt" THEN LFT_MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `?k1. ring_mul f (ring_pow f j k1) (zt:B) IN a1`
    (X_CHOOSE_TAC `k1:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `?k2. ring_mul f (ring_pow f w k2) (zt:B) IN a2`
    (X_CHOOSE_TAC `k2:num`) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "jl" (fun th ->
      USE_THEN "bj" (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `k3:num`) o
        REWRITE_RULE[th])) THEN
    EXISTS_TAC `k1:num` THEN USE_THEN "jl" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `(k2 + (k3 + m)) + k1` THEN
    SUBGOAL_THEN
     `ring_mul f (ring_pow f w ((k2 + (k3 + m)) + k1))
                 (ring_mul f (ring_pow f j k1) zt):B =
      ring_mul f (ring_mul f (ring_pow f w k3) (ring_pow f w m))
                 (ring_mul f (ring_pow f w k2) zt)`
    SUBST1_TAC THENL
     [LFT_RING_WITH
       [LFT_POW_ADD_THM `w:B` `k2 + (k3 + m)` `k1:num`;
        LFT_POW_ADD_THM `w:B` `k2:num` `k3 + m`;
        LFT_POW_ADD_THM `w:B` `k3:num` `m:num`; LFT_JW_THM `k1:num`];
      ALL_TAC] THEN
    USE_THEN "sat" MATCH_MP_TAC THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul f ((h:A->B) pu)
       (ring_mul f (ring_mul f (ring_pow f w k3) (ring_pow f w m))
                   (ring_mul f (ring_pow f w k2) zt)) =
      ring_sub f
       (ring_mul f (ring_mul f (ring_pow f w k2) (ring_pow f w m))
                   (ring_mul f (ring_pow f w k3) b))
       (ring_mul f (ring_mul f (ring_pow f w k2) (ring_pow f w k3)) io)`
    SUBST1_TAC THENL
     [EXPAND_TAC "zt" THEN
      LFT_RING_LABELS ["io"; "b1"] [LFT_JW_THM `m:num`];
      LFT_MEM_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `t:B` THEN REWRITE_TAC[lift_triv] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "bj" ACCEPT_TAC;
    USE_THEN "jv" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [LFT_MEM_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN LFT_MEM_AS `x:B`;
    USE_THEN "ql" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `io:B` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `cb:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_RING_LABELS ["b1"] []];
    EXISTS_TAC `ct:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "t2" ACCEPT_TAC];
    MAP_EVERY EXISTS_TAC
     [`ring_sub f cb (ring_mul f (ring_pow f j m) c):B`; `kt:num`] THEN
    REPEAT CONJ_TAC THENL
     [LFT_MEM_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      LFT_RING_LABELS ["io"; "b1"] [LFT_JW_THM `m:num`]]]);;

(* ------------------------------------------------------------------------- *)
(* The section is not zero: otherwise p would be invertible on both charts   *)
(* and the finite R-module a1 INTER a2 would be p times itself.              *)
(* ------------------------------------------------------------------------- *)

let LIFT_SECTION_NONZERO = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2' s d.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        (?t. t IN n1 /\ s = ring_add f g1 (ring_mul f (h pu) t)) /\
        (?t. t IN n2 /\
             ring_mul f (ring_pow f w d) s =
             ring_add f (ring_mul f (ring_pow f w d) g2)
                        (ring_mul f (h pu) t))
        ==> ~(s = ring_0 f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(LABEL_TAC "dat" o check (fun th ->
    can (term_match [] `lift_datum (r:A ring,f:B ring) h pu jw abc`)
        (concl th))) THEN
  LFT_SETUP_TAC THEN LFT_BUNDLE_TAC THEN
  SUBGOAL_THEN
   `?gd. FINITE gd /\ gd SUBSET ring_carrier f /\
         ring_span (r,f) (h:A->B) gd =
         {x | x IN a1 /\ ring_mul f (ring_pow f w 0) x IN a2}`
  (X_CHOOSE_THEN `gd:B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "o0")))) THENL
   [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_span (r,f) (h:A->B) gd <=> x IN a1 /\ x IN a2`
  (LABEL_TAC "o1") THENL
   [REMOVE_THEN "o0" (fun th -> REWRITE_TAC[th; IN_ELIM_THM; ring_pow]) THEN
    X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN a1` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul f (ring_1 f) x:B = x` SUBST1_TAC THENL
     [LFT_RING_WITH []; REFL_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let tr = CONJUNCTS(GEN_REWRITE_RULE I [lift_triv] (el 0 l)) in
    MAP_EVERY ASSUME_TAC [el 0 tr; el 1 tr; el 2 tr; el 3 tr] THEN
    X_CHOOSE_THEN `ct1:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))
     (el 4 tr) THEN
    X_CHOOSE_THEN `ct2:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2"))
     (el 5 tr) THEN
    X_CHOOSE_THEN `t1:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s1"))
     (el 1 l) THEN
    X_CHOOSE_THEN `t2:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s2"))
     (el 2 l)) THEN
  SUBGOAL_THEN `(s:B) IN n1` ASSUME_TAC THENL
   [USE_THEN "s1" SUBST1_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "s0") THEN
  ABBREV_TAC
   `z1 = ring_neg f (ring_add f (ring_mul f t1 g1') ct1):B` THEN
  SUBGOAL_THEN `(z1:B) IN a1` ASSUME_TAC THENL
   [EXPAND_TAC "z1" THEN LFT_MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f ((h:A->B) pu) z1 = ring_1 f`
  (LABEL_TAC "u1") THENL
   [EXPAND_TAC "z1" THEN LFT_RING_LABELS ["s1"; "s0"; "c1"] []; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `d:num`; `ring_1 f:B`;
    `ring_neg f (ring_add f (ring_mul f t2 g2')
                            (ring_mul f (ring_pow f w d) ct2)):B`]
   LIFT_W_REGULAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC; LFT_MEM_TAC;
      LFT_RING_LABELS ["s2"; "s0"; "c2"] []];
    DISCH_THEN(X_CHOOSE_THEN `z2:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u2" o SYM)))] THEN
  SUBGOAL_THEN `(z1:B) IN a2` ASSUME_TAC THENL
   [SUBGOAL_THEN `z1:B = z2` SUBST1_TAC THENL
     [LFT_RING_LABELS ["u1"; "u2"] []; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `gd:B->bool`;
    `{ring_0 f:B}`; `ring_span (r,f) (h:A->B) gd`]
   RING_SPAN_NAKAYAMA) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 5 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[SING_SUBSET; IN_SING; RING_0; RIGHT_EXISTS_AND_THM;
                UNWIND_THM2] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
      LFT_RING_WITH [];
      MAP_EVERY X_GEN_TAC [`c:A`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      LFT_RING_WITH [];
      X_GEN_TAC `x:B` THEN EQ_TAC THENL
       [DISCH_TAC THEN EXISTS_TAC `x:B` THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP
          (REWRITE_RULE[SUBSET] RING_SPAN_SUBSET)) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_RING_WITH []];
        DISCH_THEN(X_CHOOSE_THEN `z:B`
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP
          (REWRITE_RULE[SUBSET] RING_SPAN_SUBSET)) THEN
        SUBGOAL_THEN `ring_add f (ring_0 f) z:B = z` SUBST1_TAC THENL
         [LFT_RING_WITH []; FIRST_ASSUM ACCEPT_TAC]];
      X_GEN_TAC `x:B` THEN
      USE_THEN "o1" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      EXISTS_TAC `ring_mul f z1 x:B` THEN
      CONJ_TAC THENL
       [CONJ_TAC THEN LFT_MEM_TAC; LFT_RING_LABELS ["u1"] []]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 f:B`) THEN
  USE_THEN "o1" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  CONJ_TAC THENL [CONJ_TAC THEN LFT_MEM_TAC; ALL_TAC] THEN
  MATCH_MP_TAC FIELD_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE LIFTING THEOREM (abstract form). A bundle (n1,n1',n2,n2') on a lift   *)
(* datum that is trivial modulo p has, for every n that is a unit of r, a    *)
(* bundle (q1,q1',q2,q2'), trivial modulo p, and s <> 0 with q^n = s n':     *)
(* multiplication by s trivializes n (x) q^n, so n is the n-th power of the  *)
(* inverse of q.                                                             *)
(* ------------------------------------------------------------------------- *)

let LIFT_BUNDLE_CORE = prove
 (`!r f (h:A->B) pu j w a1 a2 a12 n1 n1' n2 n2' g1 g1' g2 g2' n.
        lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
        lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
        lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2') /\
        ~(n = 0) /\ ring_unit r (ring_of_num r n)
        ==> ?q1 q1' q2 q2' t1 t1' t2 t2' s.
                lift_bundle (r,f) h (j,w) (a1,a2) (q1,q1',q2,q2') /\
                lift_triv f (h pu) j (a1,a2) (q1,q1',q2,q2')
                          (t1,t1',t2,t2') /\
                s IN ring_carrier f /\ ~(s = ring_0 f) /\
                ring_span (r,f) h (ring_setpow f q1 n) =
                IMAGE (ring_mul f s) n1' /\
                ring_span (r,f) h (ring_setpow f q2 n) =
                IMAGE (ring_mul f s) n2'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC l THEN LABEL_TAC "dat" (el 0 l)) THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`] LIFT_OVERLAP_SPLIT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `m0:num` (LABEL_TAC "os"))] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`] LIFT_BUNDLE_SPLIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `m1:num` (LABEL_TAC "bs"))] THEN
  ABBREV_TAC `e = m0 + m1:num` THEN
  FIRST_ASSUM(fun th ->
    let tr = CONJUNCTS(GEN_REWRITE_RULE I [lift_triv] th) in
    MAP_EVERY ASSUME_TAC [el 0 tr; el 1 tr; el 2 tr; el 3 tr] THEN
    X_CHOOSE_THEN `ct1:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))
     (el 4 tr)) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [lift_bundle] th) in
    MAP_EVERY (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [chart_invertible])
     [el 0 c; el 1 c]) THEN
  LFT_SETUP_TAC THEN LFT_SUBMODULE_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `g1:B`; `g1':B`; `g2:B`; `g2':B`; `SUC i`; `SUC e`]
   LIFT_FORMAL_ROOT) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 5 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN USE_THEN "os" MATCH_MP_TAC THEN
    CONJ_TAC THENL [EXPAND_TAC "e" THEN ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:num->B` (X_CHOOSE_THEN `be:num->B`
   (fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; el 4 l; el 5 l; el 6 l] THEN
      LABEL_TAC "al0" (el 2 l) THEN LABEL_TAC "be0" (el 3 l)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `g1:B`; `g2:B`; `SUC i`; `SUC e * SUC i`; `al:num->B`;
    `be:num->B`] LIFT_SECTION) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 9 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `k:num`] THEN STRIP_TAC THEN
    USE_THEN "bs" MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "e" THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` (fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l] THEN
    LABEL_TAC "S1" (el 2 l) THEN LABEL_TAC "S2" (el 3 l))) THEN
  SUBGOAL_THEN
   `?t. t IN n1 /\ s = ring_add f g1 (ring_mul f ((h:A->B) pu) t)`
  (LABEL_TAC "s1") THENL
   [USE_THEN "S1" (X_CHOOSE_THEN `t:B`
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o SPEC `0`) THEN
    USE_THEN "al0" (fun th -> REWRITE_TAC[th; RING_POW_ONE; ring_pow]) THEN
    DISCH_THEN(LABEL_TAC "s0") THEN EXISTS_TAC `t:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; LFT_RING_LABELS ["s0"] []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. t IN n2 /\
        ring_mul f (ring_pow f w (SUC e * SUC i)) s =
        ring_add f (ring_mul f (ring_pow f w (SUC e * SUC i)) g2)
                   (ring_mul f ((h:A->B) pu) t)`
  (LABEL_TAC "s2") THENL
   [USE_THEN "be0" (fun th ->
      USE_THEN "S2" (X_CHOOSE_THEN `t:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0")) o
        REWRITE_RULE[th] o SPEC `0`)) THEN
    EXISTS_TAC `t:B` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    LFT_RING_LABELS ["s0"]
     [UNDISCH(ISPECL [`f:B ring`; `w:B`; `SUC e`; `SUC i`] RING_POW_MUL);
      REWRITE_RULE[ONE]
       (UNDISCH(ISPECL [`f:B ring`; `(h:A->B) pu`] RING_POW_1))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `g1:B`; `g1':B`; `g2:B`; `g2':B`; `s:B`;
    `SUC e * SUC i`] LIFT_SECTION_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `adic_cauchy f a2 ((h:A->B) pu) be` ASSUME_TAC THENL
   [REWRITE_TAC[adic_cauchy] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `g1:B`; `g1':B`; `g2:B`; `g2':B`; `SUC i`; `e:num`;
    `be:num->B`; `s:B`] LIFT_ROOT_IDEAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "rt")] THEN
  MP_TAC(ISPECL
   [`f:B ring`; `a2:B->bool`; `(h:A->B) pu`; `be:num->B`]
   ADIC_LIMIT_IDEAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN a2 /\
          ring_mul f ((h:A->B) pu) z IN adic_limit_ideal f a2 (h pu) be
          ==> z IN adic_limit_ideal f a2 (h pu) be`
  (LABEL_TAC "sat") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LIFT_LIMIT_IDEAL_SATURATED THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `j:B`; `w:B`; `a1:B->bool`; `a12:B->bool`; `SUC e`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN adic_limit_ideal f a2 ((h:A->B) pu) be
          ==> ?u v. u IN a2 /\ v IN a2 /\
                    x = ring_add f (ring_mul f (ring_pow f w (SUC e)) u)
                                   (ring_mul f (h pu) v)`
  (LABEL_TAC "k0") THENL
   [X_GEN_TAC `x:B` THEN REWRITE_TAC[adic_limit_ideal; IN_ELIM_THM] THEN
    USE_THEN "be0" (fun th ->
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B`
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x0")))) o
        REWRITE_RULE[th] o SPEC `0`))) THEN
    MAP_EVERY EXISTS_TAC [`u:B`; `v:B`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      LFT_RING_LABELS ["x0"]
       [REWRITE_RULE[ONE]
         (UNDISCH(ISPECL [`f:B ring`; `(h:A->B) pu`] RING_POW_1))]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `be:num->B`; `e:num`]
   LIFT_LIMIT_IDEAL_GENERATOR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "be0" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `io:B` (X_CHOOSE_THEN `c:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "io" o SYM))))) THEN
  ABBREV_TAC `il = adic_limit_ideal f a2 ((h:A->B) pu) be` THEN
  SUBGOAL_THEN
   `?y c0. y IN n1' /\ c0 IN a1 /\
           ring_mul f s y =
           ring_add f (ring_1 f) (ring_mul f ((h:A->B) pu) c0)`
  (LABEL_TAC "ex") THENL
   [USE_THEN "s1" (X_CHOOSE_THEN `t:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0"))) THEN
    MAP_EVERY EXISTS_TAC
     [`g1':B`; `ring_add f ct1 (ring_mul f t g1'):B`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; LFT_MEM_TAC;
      LFT_RING_LABELS ["s0"; "c1"] []];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `n1:B->bool`; `n1':B->bool`; `n2:B->bool`;
    `n2':B->bool`; `il:B->bool`; `s:B`; `SUC e`; `i:num`]
   LIFT_ROOT_BUNDLE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "bE" (el 0 l) THEN LABEL_TAC "inc" (el 1 l) THEN
    LABEL_TAC "r1" (el 2 l) THEN LABEL_TAC "r2" (el 3 l)) THEN
  USE_THEN "ex" (X_CHOOSE_THEN `y0:B` (X_CHOOSE_THEN `c0:B`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b1"))))) THEN
  SUBGOAL_THEN
   `ring_mul f s y0:B IN
    {x | x IN a1 /\ ?k. ring_mul f (ring_pow f w k) x IN il}`
  ASSUME_TAC THENL
   [USE_THEN "inc" MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `y0:B` THEN
    CONJ_TAC THENL [REFL_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "bE" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS(GEN_REWRITE_RULE I [lift_bundle] th)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `f:B ring`; `h:A->B`; `pu:A`; `j:B`; `w:B`; `a1:B->bool`;
    `a2:B->bool`; `a12:B->bool`; `il:B->bool`; `SUC e`; `io:B`; `c:B`;
    `ring_mul f s y0:B`; `c0:B`] LIFT_ROOT_TRIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE USE_THEN "io" (ACCEPT_TAC o SYM));
    DISCH_THEN(X_CHOOSE_TAC `t:B`)] THEN
  (fun (asl,w as gl) ->
     let bth = snd(find (fun (l,_) -> l = "bE") asl) in
     let tms = striplist dest_pair (rand(concl bth)) in
     MAP_EVERY EXISTS_TAC
      (tms @ [`ring_mul f s y0:B`; `ring_1 f:B`;
              `ring_mul f (ring_pow f j (SUC e)) io:B`; `t:B`; `s:B`])
      gl) THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE LFT_MEM_TAC));;

(* ------------------------------------------------------------------------- *)
(* The span of a set inside a subring of f is the same taken in the          *)
(* subring or in f.                                                          *)
(* ------------------------------------------------------------------------- *)

let RING_SPAN_IN_SUBRING_GENERATED = prove
 (`!k (f:B ring) (h:A->B) u s.
        (!a. a IN ring_carrier k
             ==> h a IN ring_carrier(subring_generated f u)) /\
        s SUBSET ring_carrier(subring_generated f u)
        ==> ring_span (k,subring_generated f u) h s = ring_span (k,f) h s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier(subring_generated f u) ==> x IN ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_SPAN_MINIMAL THENL
   [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SPAN_0; RING_SPAN_ADD] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_MUL THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[]];
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`h:A->B`; `k:A ring`; `subring_generated (f:B ring) u`;
        `s:B->bool`] RING_SPAN_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MP_TAC(ISPECL
       [`h:A->B`; `k:A ring`; `subring_generated (f:B ring) u`;
        `s:B->bool`] RING_SPAN_ADD) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`h:A->B`; `k:A ring`; `subring_generated (f:B ring) u`;
        `s:B->bool`; `a:A`; `x:B`] RING_SPAN_MUL) THEN
      ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED];
      REWRITE_TAC[SUBSET; IN_INTER] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_SPAN_INC THEN ASM_SIMP_TAC[]]]);;

(* The same with the multiples s n' written as set comprehensions and the    *)
(* hypotheses on n before those on the bundle.                               *)

let LIFT_BUNDLE_CORE_ALT = prove
 (`!(r:A ring) (f:B ring) (h:A->B) pu j w a1 a2 a12 n
    n1 n1' n2 n2' g1 g1' g2 g2'.
       lift_datum (r,f) h pu (j,w) (a1,a2,a12) /\
       ~(n = 0) /\ ring_unit r (ring_of_num r n) /\
       lift_bundle (r,f) h (j,w) (a1,a2) (n1,n1',n2,n2') /\
       lift_triv f (h pu) j (a1,a2) (n1,n1',n2,n2') (g1,g1',g2,g2')
       ==> ?q1 q1' q2 q2' t1 t1' t2 t2' s.
             lift_bundle (r,f) h (j,w) (a1,a2) (q1,q1',q2,q2') /\
             lift_triv f (h pu) j (a1,a2) (q1,q1',q2,q2') (t1,t1',t2,t2') /\
             s IN ring_carrier f /\ ~(s = ring_0 f) /\
             ring_span (r,f) h (ring_setpow f q1 n) =
             {ring_mul f s x | x IN n1'} /\
             ring_span (r,f) h (ring_setpow f q2 n) =
             {ring_mul f s x | x IN n2'}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
  MATCH_MP_TAC LIFT_BUNDLE_CORE THEN
  MAP_EVERY EXISTS_TAC [`a12:B->bool`; `n1:B->bool`; `n2:B->bool`;
                        `g1:B`; `g1':B`; `g2:B`; `g2':B`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_lift_bundle3_saved_interface;;
type_invention_error := mg_lift_bundle3_saved_tie;;
