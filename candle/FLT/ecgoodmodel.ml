(* ========================================================================= *)
(* Good models of elliptic curves with inertia acting faithfully on the      *)
(* 2-torsion when 2 is a unit: the helpers (the roots of the 2-torsion       *)
(* cubic, their 2-torsion points, and inertia elements fixing a square root  *)
(* of a unit).                                                               *)
(*                                                                           *)
(* Three helpers of EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_TWO;               *)
(* EC_TWO_TORSION_SQRT_FIELD_GALOIS follows.                                 *)
(*                                                                           *)
(* Two statements on Weierstrass equations over a valuation subring, in the  *)
(* section after the needs lines: EC_VALUATION_Y_LE_ONE_OF_EQUATION and      *)
(* EC_VALUATION_DISC_EQ_CRITICAL_CENTRE.                                     *)
(*                                                                           *)
(* 2 P = 0 is membership of ec_tors (Elliptic/tatemod.ml) at 2; a unit x of  *)
(* v is x IN v /\ ring_inv l x IN v; the inertia group is inertia_group      *)
(* (ANT/decomposition.ml).                                                   *)
(*                                                                           *)
(* For EC_VALUATION_Y_LE_ONE_OF_EQUATION and                                 *)
(* EC_VALUATION_DISC_EQ_CRITICAL_CENTRE (any valuation subring b of a field  *)
(* k): v(x) <= 1 is x IN b; v(x) = 1 is x nonzero with ring_inv in b; v(x) < *)
(* 1 is x = 0 or ring_inv x not in b (the maximal ideal,                     *)
(* VALUATION_SUBRING_MAXIMAL_IDEAL); v(x) = v(y) is x = w * y for a unit w   *)
(* of b.                                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

needs "ANT/decomposition.ml";;
needs "ANT/valuation_ring.ml";;
needs "Elliptic/tatemod.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Library/galois.ml";;
needs "FLT/eclegendrevr.ml";;

(* ------------------------------------------------------------------------- *)
(* Helper: the three distinct roots of the 2-torsion cubic over an           *)
(* algebraically closed field, in ELL-D's form (hypotheses of                *)
(* EC_LEGENDRE_FORM_VALUATION_SUBRING).                                      *)
(* ------------------------------------------------------------------------- *)

(* A step of the proof of EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_TWO. *)
let EC_TWO_TORSION_ROOTS_ALGCLOSED =
  let EC_DISC_ROOTS = prove
   (`!k a1 a2 a3 a4 a6 e1 e2 e3:A.
          field k /\ ~(ring_char k = 2) /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
          a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          e1 IN ring_carrier k /\ e2 IN ring_carrier k /\
          e3 IN ring_carrier k /\
          ec_b2(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_add k e1
            (ring_add k e2 e3))) /\
          ec_b4(k,a1,a2,a3,a4,a6) =
          ring_mul k (ring_of_num k 2)
           (ring_add k (ring_mul k e1 e2)
                       (ring_add k (ring_mul k e1 e3) (ring_mul k e2 e3))) /\
          ec_b6(k,a1,a2,a3,a4,a6) =
          ring_neg k (ring_mul k (ring_of_num k 4) (ring_mul k e1
            (ring_mul k e2 e3)))
          ==> ec_disc(k,a1,a2,a3,a4,a6) =
              ring_mul k (ring_of_num k 16)
               (ring_pow k (ring_mul k (ring_sub k e1 e2)
                             (ring_mul k (ring_sub k e1 e3)
                               (ring_sub k e2 e3))) 2)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 4) (ec_disc(k,a1,a2,a3,a4,a6)) =
      ring_sub k
       (ring_add k
         (ring_mul k (ring_pow k (ec_b2(k,a1,a2,a3,a4,a6):A) 2) (ring_pow k
           (ec_b4(k,a1,a2,a3,a4,a6):A) 2))
         (ring_mul k (ring_of_num k 36) (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6):A)
           (ring_mul k (ec_b4(k,a1,a2,a3,a4,a6):A)
             (ec_b6(k,a1,a2,a3,a4,a6):A)))))
       (ring_add k (ring_mul k (ring_pow k (ec_b2(k,a1,a2,a3,a4,a6):A) 3)
         (ec_b6(k,a1,a2,a3,a4,a6):A))
         (ring_add k (ring_mul k (ring_of_num k 32) (ring_pow k
           (ec_b4(k,a1,a2,a3,a4,a6):A) 3))
                     (ring_mul k (ring_of_num k 108) (ring_pow k
                       (ec_b6(k,a1,a2,a3,a4,a6):A) 2))))`
    MP_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
       ALL_TAC] THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_of_num k 4 = ring_0 (k:A ring))` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 = 2 * 2`; RING_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM; FIELD_TWO_NZ];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring`
      INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    EXISTS_TAC `ring_of_num (k:A ring) 4` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      REWRITE_TAC[RING_OF_NUM];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      ASM_REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC]) in
  let UCB_ID_TAC =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    MP_TAC(ASSUME `~(ring_of_num f 2 = ring_0 (f:A ring))`) THEN
    MP_TAC(ASSUME `integral_domain (f:A ring)`) THEN
    W(fun (asl,w) ->
      let th = INTEGRAL_DOMAIN_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[])) in
  prove
  (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\ ~(ring_char f = 2) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ?e1 e2 e3.
              e1 IN ring_carrier f /\ e2 IN ring_carrier f /\
              e3 IN ring_carrier f /\
              ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
              ec_b2(f,a1,a2,a3,a4,a6) =
              ring_neg f (ring_mul f (ring_of_num f 4)
                (ring_add f e1 (ring_add f e2 e3))) /\
              ec_b4(f,a1,a2,a3,a4,a6) =
              ring_mul f (ring_of_num f 2)
               (ring_add f (ring_mul f e1 e2)
                 (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3))) /\
              ec_b6(f,a1,a2,a3,a4,a6) =
              ring_neg f (ring_mul f (ring_of_num f 4)
                (ring_mul f e1 (ring_mul f e2 e3)))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
      ec_b4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
      ec_b6(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?i:A. i IN ring_carrier f /\ ring_mul f (ring_of_num f 2) i = ring_1 f`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_inv f (ring_of_num f 2):A` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPEC `f:A ring` algebraically_closed_field) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ec_cubic(f,ring_0 f,
               ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f i i),
               ring_0 f,ring_mul f (ec_b4(f,a1,a2,a3,a4,a6)) i,
               ring_mul f (ec_b6(f,a1,a2,a3,a4,a6))
                (ring_mul f i i)):(1->num)->A`) THEN
    ASM_SIMP_TAC[EC_LINEAR_CUBIC; EC_CUBIC_DEG; RING_MUL; RING_0; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_SIMP_TAC[POLY_EVAL_EC_LINEAR_CUBIC; RING_MUL; RING_0] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`;
      `ring_sub f
        (ring_pow f (ring_add f
          (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f i i)) e1) 2)
        (ring_mul f (ring_of_num f 4)
          (ring_add f (ring_mul f (ec_b4(f,a1,a2,a3,a4,a6)) i)
            (ring_add f
              (ring_mul f
                (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f i i)) e1)
              (ring_pow f e1 2)))):A`;
      `2`] ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`e1:A`;
      `ring_mul f (ring_sub f s (ring_add f
         (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f i i)) e1)) i:A`;
      `ring_mul f (ring_sub f (ring_neg f s) (ring_add f
         (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f i i)) e1)) i:A`] THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b /\ c) /\ (x /\ y /\ z) /\
      ((a /\ b /\ c) /\ (x /\ y /\ z) ==> d /\ e /\ g)
      ==> a /\ b /\ c /\ d /\ e /\ g /\ x /\ y /\ z`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC;
      UCB_ID_TAC; UCB_ID_TAC; UCB_ID_TAC;
      STRIP_TAC THEN
      UNDISCH_TAC `~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring))` THEN
      MP_TAC(ISPECL
       [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e1:A`;
        `ring_mul f (ring_sub f s (ring_add f
           (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f i i)) e1)) i:A`;
        `ring_mul f (ring_sub f (ring_neg f s) (ring_add f
           (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f i i)) e1))
           i:A`] EC_DISC_ROOTS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      DISCH_TAC THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN UCB_ID_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Helper: a root e of the 2-torsion cubic gives a 2-torsion point.          *)
(* ------------------------------------------------------------------------- *)

(* A step of the proof of EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_TWO. *)
let EC_TWO_TORSION_ROOT_POINT =
  let UCB_ID_TAC =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    MP_TAC(ASSUME `~(ring_of_num f 2 = ring_0 (f:A ring))`) THEN
    MP_TAC(ASSUME `integral_domain (f:A ring)`) THEN
    W(fun (asl,w) ->
      let th = INTEGRAL_DOMAIN_RULE w in
      MATCH_ACCEPT_TAC th ORELSE
      (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
       ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0])) in
  prove
  (`!f a1 a2 a3 a4 a6 e:A.
        field f /\ ~(ring_char f = 2) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\ e IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f e 3))
         (ring_add f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f e 2))
           (ring_add f
             (ring_mul f (ring_of_num f 2)
               (ring_mul f (ec_b4(f,a1,a2,a3,a4,a6)) e))
             (ec_b6(f,a1,a2,a3,a4,a6)))) = ring_0 f
        ==> SOME(e,ring_div f (ring_neg f (ring_add f (ring_mul f a1 e) a3))
                              (ring_of_num f 2))
            IN ec_tors(f,a1,a2,a3,a4,a6) 2`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6; ring_div] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?i:A. i IN ring_carrier f /\ ring_mul f (ring_of_num f 2) i = ring_1 f /\
            ring_inv f (ring_of_num f 2) = i`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_inv f (ring_of_num f 2):A` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o rand o concl)) THEN
    SUBGOAL_THEN
     `ring_add f (ring_mul f (ring_neg f (ring_add f (ring_mul f a1 e) a3)) i)
       (ring_add f
         (ring_mul f (ring_neg f (ring_add f (ring_mul f a1 e) a3)) i)
         (ring_add f (ring_mul f a1 e) a3)) = ring_0 (f:A ring)`
    ASSUME_TAC THENL [UCB_ID_TAC; ALL_TAC] THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; UCB_ID_TAC];
      REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow] THEN
      ASM_SIMP_TAC[EC_GROUP; ec_add]]);;

(* ------------------------------------------------------------------------- *)
(* Helper (general valuation lemma): an inertia element fixing x^2, a unit   *)
(* of v, fixes x when 2 is a unit of v.                                      *)
(* ------------------------------------------------------------------------- *)

let INERTIA_GROUP_FIX_SQRT_UNIT = prove
 (`!(h:A->B) k l v q g x.
        field_extension(k,l) h /\ valuation_subring l v /\
        maximal_ideal (subring_generated l v) q /\
        ring_inv l (ring_of_num l 2) IN v /\
        g IN group_carrier(inertia_group(k,l) h (subring_generated l v) q) /\
        x IN ring_carrier l /\ ring_pow l x 2 IN v /\
        ring_inv l (ring_pow l x 2) IN v /\
        g(ring_pow l x 2) = ring_pow l x 2
        ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (v:B->bool)) = v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `subring_generated l (v:B->bool)`; `q:B->bool`]
           (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM;
                   MAXIMAL_IMP_RING_IDEAL; SUBSET_REFL];
      DISCH_TAC THEN
      UNDISCH_TAC
       `(g:B->B) IN
        group_carrier
         (inertia_group(k,l) (h:A->B) (subring_generated l v) q)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM_CASES_TAC `x = ring_0 (l:B ring)` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN v` ASSUME_TAC THENL
     [MP_TAC(SPEC `x:B` (ASSUME
       `!x. x IN ring_carrier l /\ ~(x = ring_0 l)
            ==> x IN v \/ ring_inv l (x:B) IN v`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `x = ring_mul l (ring_pow l x 2) (ring_inv l (x:B))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(RING_RULE
         `!l x y:B. x IN ring_carrier l /\ y IN ring_carrier l /\
                    ring_mul l x y = ring_1 l
                    ==> ring_mul l (ring_pow l x 2) y = x`) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
        ASM_SIMP_TAC[IN_SUBRING_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->B) x IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(l,l) (g:B->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l ((g:B->B) x) 2 = ring_pow l x 2` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:B`; `2`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l ((g:B->B) x) x IN q` ASSUME_TAC THENL
     [MATCH_MP_TAC(ASSUME `!x. x IN v ==> ring_sub l ((g:B->B) x) x IN q`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(g:B->B) x = x` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add l ((g:B->B) x) x = ring_0 l` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `ring_sub l ((g:B->B) x) x`;
                     `ring_add l ((g:B->B) x) x`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_SUB_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC(RING_RULE
       `!l x y:B. x IN ring_carrier l /\ y IN ring_carrier l /\
                  ring_pow l y 2 = ring_pow l x 2
                  ==> ring_mul l (ring_sub l y x) (ring_add l y x) =
                      ring_0 l`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_of_num l 2 = ring_0 (l:B ring)` THENL
     [MATCH_MP_TAC(RING_RULE
       `!l x y:B. x IN ring_carrier l /\ y IN ring_carrier l /\
                  ring_mul l (ring_of_num l 2) x = ring_0 l /\
                  ring_add l y x = ring_0 l
                  ==> y = x`) THEN
      EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 l IN (q:B->bool)` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_1 l =
        ring_mul l
         (ring_mul l (ring_neg l (ring_inv l (ring_of_num l 2)))
                     (ring_mul l x (ring_inv l (ring_pow l x 2))))
         (ring_sub l ((g:B->B) x) x)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!l x y i j:B.
            x IN ring_carrier l /\ y IN ring_carrier l /\
            i IN ring_carrier l /\ j IN ring_carrier l /\
            ring_mul l (ring_of_num l 2) i = ring_1 l /\
            ring_mul l (ring_pow l x 2) j = ring_1 l /\
            ring_add l y x = ring_0 l
            ==> ring_1 l =
                ring_mul l (ring_mul l (ring_neg l i) (ring_mul l x j))
                           (ring_sub l y x)`) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM; RING_POW;
                     INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ];
        MP_TAC(ISPECL
         [`subring_generated l (v:B->bool)`; `q:B->bool`;
          `ring_mul l (ring_neg l (ring_inv l (ring_of_num l 2)))
                      (ring_mul l x (ring_inv l (ring_pow l x 2))):B`;
          `ring_sub l ((g:B->B) x) x`] IN_RING_IDEAL_LMUL) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED;
                     IN_SUBRING_MUL; IN_SUBRING_NEG]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
      RING_IDEAL_EQ_CARRIER) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
      MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Helper: k(e1,e2,e3, all square roots of the six differences) is a finite  *)
(* Galois subfield.                                                          *)
(* ------------------------------------------------------------------------- *)

(* A step of the proof of EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_TWO; the     *)
(* UCB_ helpers are local lemmas.                                            *)
let EC_TWO_TORSION_SQRT_FIELD_GALOIS =
  let UCB_SQRT_SEPARABLE = prove
   (`!(h:A->B) k l x.
          field_extension(k,l) h /\ ~(ring_char k = 2) /\
          x IN ring_carrier l /\ algebraic_over(k,l) h x /\
          separable_element(k,l) h (ring_pow l x 2)
          ==> separable_element(k,l) h x`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `ring_char(k:A ring) = 0` THENL
     [ASM_MESON_TAC[SEPARABLE_ELEMENT_CHAR0]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `prime(ring_char(k:A ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      SEPARABLE_ELEMENT_POW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    SUBGOAL_THEN `ODD(ring_char(k:A ring) EXP n)` MP_TAC THENL
     [ASM_MESON_TAC[ODD_EXP; PRIME_ODD]; ALL_TAC] THEN
    REWRITE_TAC[ODD_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `m:num`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      SUBFIELD_OF_SEPARABLE_CLOSURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN separable_closure(k,l) (h:A->B)` MP_TAC THENL
     [ALL_TAC; SIMP_TAC[IN_SEPARABLE_CLOSURE]] THEN
    SUBGOAL_THEN
     `ring_pow l (x:B) 2 IN separable_closure(k,l) (h:A->B) /\
      ring_pow l x (SUC(2 * m)) IN separable_closure(k,l) h`
    MP_TAC THENL [ASM_SIMP_TAC[IN_SEPARABLE_CLOSURE; RING_POW]; ALL_TAC] THEN
    ABBREV_TAC `t = separable_closure(k:A ring,l:B ring) h` THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `x = ring_0 l:B` THENL
     [ASM_SMT_TAC[subring_of; SUBFIELD_IMP_SUBRING_OF]; ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_pow l (ring_pow l (x:B) 2) j IN t` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[ring_pow] THEN
      ASM_SMT_TAC[subring_of; SUBFIELD_IMP_SUBRING_OF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow l (x:B) (SUC(2 * m)) =
      ring_mul l x (ring_pow l (ring_pow l x 2) m)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_SIMP_TAC[ring_pow; RING_POW_POW]; ALL_TAC] THEN
    ABBREV_TAC `z = ring_pow l (ring_pow l (x:B) 2) m` THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier l /\ ~(z = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `x:B = ring_mul l (ring_mul l x z) (ring_inv l z)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    EXPAND_TAC "z" THEN
    ASM_SMT_TAC[subring_of; SUBFIELD_IMP_SUBRING_OF; IN_SUBFIELD_INV]) in
  let UCB_MEMB_TAC = REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB
        ORELSE
        MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC
            RING_NEG) THEN
        REPEAT CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_0; RING_1; RING_ADD; RING_SUB; RING_MUL;
          RING_POW; RING_NEG;
        POLY_CONST; POLY_VAR_UNIV] in
  let UCB_ADDM_TAC ring ty = W(fun (_,w) ->
      let ts = setify Term.(<=) (find_terms (fun t -> type_of t = ty &&
        (match strip_comb t with (Const(c,_),fr::_::_) ->
           mem c ["ring_add";"ring_sub";"ring_mul";"ring_pow";"ring_neg"] && fr
               =
               ring | _ -> false)) w) in
      MAP_EVERY (fun t -> TRY(SUBGOAL_THEN (vsubst [t,mk_var("x",ty)]
          (mk_comb(mk_comb(mk_const("IN",[ty,aty]),mk_var("x",ty)),
              mk_icomb(`ring_carrier:(B)ring->B->bool`,ring))))
        ASSUME_TAC THENL [UCB_MEMB_TAC THEN NO_TAC; ALL_TAC])) ts) in
  let UCB_LPOLY = prove
     (`!(f:A ring) x. x IN ring_carrier(poly_ring f (:1)) ==> ring_polynomial f
         x`,
      REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN (MESON_TAC[] ORELSE
          SIMP_TAC[])) in
  let UCB_LDEG3 = prove
     (`!(f:A ring) c3 c2 c1 c0.
         c3 IN ring_carrier f /\ c2 IN ring_carrier f /\ c1 IN ring_carrier f /\
             c0 IN ring_carrier f
         ==> poly_deg f
              (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_const f c3) (ring_pow
                    (poly_ring f (:1)) (poly_var f one) 3))
                (ring_add (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1)) (poly_const f c2) (ring_pow
                      (poly_ring f (:1)) (poly_var f one) 2))
                  (ring_add (poly_ring f (:1))
                    (ring_mul (poly_ring f (:1)) (poly_const f c1) (poly_var f
                        one))
                    (poly_const f c0)))) <= 3`,
      REPEAT STRIP_TAC THEN
      REPEAT(MATCH_MP_TAC POLY_DEG_RING_ADD_LE THEN REPEAT CONJ_TAC) THEN
      TRY(UCB_MEMB_TAC THEN NO_TAC) THEN
      REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_CONST; LE_0] THEN
      TRY(W(fun (_,w) -> MP_TAC(PART_MATCH (lhand o rand)
          POLY_DEG_CONST_VARPOW_LE (lhand w))) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC) THEN
      MP_TAC(ISPECL [`f:A ring`; `poly_const f c1:(1->num)->A`; `poly_var f
          one:(1->num)->A`]
        POLY_DEG_MUL_LE) THEN
      ASM_SIMP_TAC[UCB_LPOLY; POLY_CONST; POLY_VAR_UNIV; POLY_DEG_CONST;
          POLY_DEG_VAR] THEN
      COND_CASES_TAC THEN ARITH_TAC) in
  let UCB_ADDMP = UCB_ADDM_TAC `poly_ring (k:A ring) (:1)` `:(1->num)->A` in
  let UCB_CUBIC_EXPANDED = prove
   (`!(l:B ring) e1 e2 e3 t.
       e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
       e3 IN ring_carrier l /\ t IN ring_carrier l
       ==> ring_add l (ring_mul l (ring_1 l) (ring_pow l t 3))
            (ring_add l
              (ring_mul l (ring_neg l (ring_add l e1 (ring_add l e2 e3)))
                (ring_pow l t 2))
              (ring_add l
                (ring_mul l (ring_add l (ring_mul l e1 e2)
                   (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))) t)
                (ring_neg l (ring_mul l e1 (ring_mul l e2 e3))))) =
           ring_mul l (ring_sub l t e1)
            (ring_mul l (ring_sub l t e2) (ring_sub l t e3))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let UCB_CARD3 = prove
   (`!e1 e2 e3:B. ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) ==> CARD {e1,e2,e3} =
       3`,
    REPEAT STRIP_TAC THEN
    PURE_ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                      NOT_IN_EMPTY; COND_CLAUSES; OR_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let UCB_CUBIC_SEPARABLE = prove
   (`!(h:A->B) k l e1 e2 e3.
          algebraic_extension(k,l) h /\ algebraically_closed_field l /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
          e3 IN ring_carrier l /\
          ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
          ring_add l e1 (ring_add l e2 e3) IN IMAGE h (ring_carrier k) /\
          ring_add l (ring_mul l e1 e2)
           (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))
          IN IMAGE h (ring_carrier k) /\
          ring_mul l e1 (ring_mul l e2 e3) IN IMAGE h (ring_carrier k)
          ==> separable_element(k,l) h e1 /\ separable_element(k,l) h e2 /\
              separable_element(k,l) h e3`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (l:B ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?a1 a2 a3. a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
                 a3 IN ring_carrier k /\
                 (h:A->B) a1 = ring_add l e1 (ring_add l e2 e3) /\
                 h a2 = ring_add l (ring_mul l e1 e2)
                         (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3)) /\
                 h a3 = ring_mul l e1 (ring_mul l e2 e3)`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_IMAGE]) THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?c. c IN ring_carrier(poly_ring k (:1)) /\ poly_deg k c <= 3 /\
          !t. t IN ring_carrier l
              ==> poly_extend (k,l) (h:A->B) (\v:1. t) c =
                  ring_mul l (ring_sub l t e1)
                   (ring_mul l (ring_sub l t e2) (ring_sub l t e3))`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC
       `ring_add (poly_ring k (:1))
         (ring_mul (poly_ring k (:1)) (poly_const k (ring_1 k))
           (ring_pow (poly_ring k (:1)) (poly_var k one) 3))
         (ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1)) (poly_const k (ring_neg k a1))
             (ring_pow (poly_ring k (:1)) (poly_var k one) 2))
           (ring_add (poly_ring k (:1))
             (ring_mul (poly_ring k (:1)) (poly_const k a2) (poly_var k one))
             (poly_const k (ring_neg k (a3:A)))))` THEN
      REPEAT CONJ_TAC THENL
       [UCB_MEMB_TAC;
        MATCH_MP_TAC UCB_LDEG3 THEN ASM_SIMP_TAC[RING_1; RING_NEG];
        X_GEN_TAC `t:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `poly_var k (one:1) IN ring_carrier(poly_ring (k:A ring) (:1)) /\
          poly_const k (ring_1 k) IN ring_carrier(poly_ring k (:1)) /\
          poly_const k (ring_neg k a1) IN ring_carrier(poly_ring k (:1)) /\
          poly_const k a2 IN ring_carrier(poly_ring k (:1)) /\
          poly_const k (ring_neg k a3) IN ring_carrier(poly_ring k (:1))`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[POLY_CONST; POLY_VAR; IN_UNIV; RING_1; RING_NEG];
          ALL_TAC] THEN
        UCB_ADDMP THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (t:B)`]
          RING_HOMOMORPHISM_POLY_EXTEND) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[IN_UNIV]; ALL_TAC] THEN
        DISCH_THEN(fun hm -> ASM_SIMP_TAC(map (C MATCH_MP hm)
          [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
           RING_HOMOMORPHISM_POW])) THEN
        ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_1; RING_NEG] THEN
        ASM_SIMP_TAC(map (C MATCH_MP (ASSUME `ring_homomorphism(k,l) (h:A->B)`))
          [RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG]) THEN
        ASM_SIMP_TAC[UCB_CUBIC_EXPANDED]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier l /\
           poly_eval l ((h:A->B) o (c:(1->num)->A)) x = ring_0 l} =
      {e1,e2,e3}`
    ASSUME_TAC THENL
     [REWRITE_TAC[poly_eval; GSYM(MATCH_MP POLY_EXTEND_EVALUATE
        (ASSUME `ring_homomorphism(k,l) (h:A->B)`))] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:B` THEN ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_MUL;
                   RING_SUB_EQ_0] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?t:B. t IN ring_carrier l /\ ~(t IN {e1,e2,e3})`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE
       (ASSUME `algebraically_closed_field (l:B ring)`)) THEN
      REWRITE_TAC[INFINITE] THEN
      MESON_TAC[FINITE_SUBSET; SUBSET; FINITE_INSERT; FINITE_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((c:(1->num)->A) = poly_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(:1)`; `h:A->B`; `\v:1. (t:B)`]
        RING_HOMOMORPHISM_POLY_EXTEND) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[IN_UNIV]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      ASM_SIMP_TAC[POLY_RING_CLAUSES; INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB;
                   RING_MUL; RING_SUB_EQ_0] THEN
      ASM_SMT_TAC[IN_INSERT; NOT_IN_EMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_separable k (c:(1->num)->A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:(1->num)->A`]
        POLY_ROOT_BOUND_EXTENSION) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:(1->num)->A`]
        POLY_SEPARABLE_ROOT_COUNT_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `CARD {e1,e2,e3:B} = 3` SUBST1_TAC THENL
       [MATCH_MP_TAC UCB_CARD3 THEN ASM_REWRITE_TAC[];
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[separable_element] THEN
    TRY(CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    MATCH_MP_TAC POLY_SEPARABLE_DIVISOR THEN EXISTS_TAC `c:(1->num)->A` THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER; MINIMAL_POLYNOMIAL_DIVIDES;
                 RING_SUB_REFL; RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB;
                 RING_MUL]) in
  let UCB_CUBIC_IDENTITY = prove
   (`!(l:B ring) e1 e2 e3 t.
       e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
       e3 IN ring_carrier l /\ t IN ring_carrier l
       ==> ring_mul l (ring_sub l t e1)
            (ring_mul l (ring_sub l t e2) (ring_sub l t e3)) =
           ring_sub l
            (ring_add l (ring_pow l t 3)
              (ring_mul l (ring_add l (ring_mul l e1 e2)
                            (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3)))
                                t))
            (ring_add l (ring_mul l (ring_add l e1 (ring_add l e2 e3))
                          (ring_pow l t 2))
              (ring_mul l e1 (ring_mul l e2 e3)))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let UCB_CUBIC_ROOTS_PERMUTED = prove
   (`!(l:B ring) f e1 e2 e3 y.
          integral_domain l /\ ring_homomorphism(l,l) f /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
          e3 IN ring_carrier l /\
          f(ring_add l e1 (ring_add l e2 e3)) = ring_add l e1 (ring_add l e2
              e3) /\
          f(ring_add l (ring_mul l e1 e2)
             (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))) =
          ring_add l (ring_mul l e1 e2)
            (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3)) /\
          f(ring_mul l e1 (ring_mul l e2 e3)) = ring_mul l e1 (ring_mul l e2
              e3) /\
          y IN {e1,e2,e3}
          ==> f y IN {e1,e2,e3}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_INSERT; NOT_IN_EMPTY]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) y IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l e1 (ring_add l e2 e3) IN ring_carrier l /\
      ring_add l (ring_mul l e1 e2)
       (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3)) IN ring_carrier l /\
      ring_mul l e1 (ring_mul l e2 (e3:B)) IN ring_carrier l`
    MP_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `e1:B`; `e2:B`; `e3:B`] UCB_CUBIC_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th)))) THEN
    ABBREV_TAC `s1 = ring_add l e1 (ring_add l e2 (e3:B))` THEN
    ABBREV_TAC `s2 = ring_add l (ring_mul l e1 e2)
                      (ring_add l (ring_mul l e1 e3) (ring_mul l e2 (e3:B)))`
                          THEN
    ABBREV_TAC `s3 = ring_mul l e1 (ring_mul l e2 (e3:B))` THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!t:B. t IN ring_carrier l
            ==> (t IN {e1,e2,e3} <=>
                 ring_sub l (ring_add l (ring_pow l t 3) (ring_mul l s2 t))
                  (ring_add l (ring_mul l s1 (ring_pow l t 2)) s3) =
                 ring_0 l)`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(t:B) IN ring_carrier l`))]) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB;
                   RING_SUB_EQ_0] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(y:B) IN ring_carrier l`)) THEN
      REWRITE_TAC[MATCH_MP th (ASSUME `(f:B->B) y IN ring_carrier l`)]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `f:B->B`) THEN
    SUBGOAL_THEN
     `ring_add l (ring_pow l y 3) (ring_mul l s2 (y:B)) IN ring_carrier l /\
      ring_add l (ring_mul l s1 (ring_pow l y 2)) s3 IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW]; ALL_TAC] THEN
    FIRST_ASSUM(fun hm -> REWRITE_TAC[MATCH_MP
     (MATCH_MP RING_HOMOMORPHISM_SUB hm)
     (CONJ (ASSUME `ring_add l (ring_pow l y 3) (ring_mul l s2 (y:B))
                    IN ring_carrier l`)
           (ASSUME `ring_add l (ring_mul l s1 (ring_pow l y 2)) (s3:B)
                    IN ring_carrier l`))]) THEN
    FIRST_ASSUM(fun hm -> ASM_SIMP_TAC(map (C MATCH_MP hm)
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW] @ [RING_ADD; RING_MUL; RING_POW]))) in
  let UCB_SQUARE_ROOTS_FINITE = prove
   (`!l (d:B). field l ==> FINITE {x | x IN ring_carrier l /\ ring_pow l x 2 =
       d}`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `?w:B. w IN ring_carrier l /\ ring_pow l w 2 = d` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `w:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{w:B, ring_neg l w}` THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_mul l (ring_sub l x w) (ring_sub l x (ring_neg l w)) =
        ring_sub l (ring_pow l x 2) (ring_pow l (w:B) 2)`
      MP_TAC THENL [RING_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_NEG;
                       RING_SUB_EQ_0];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:B->bool` THEN
      REWRITE_TAC[FINITE_EMPTY] THEN ASM SET_TAC[]]) in
  let UCB_SQRT_SET_FINITE = prove
   (`!l (e1:B) e2 e3.
          field l
          ==> FINITE {x | x IN ring_carrier l /\
                          ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                                ~(y = z) /\ ring_pow l x 2 = ring_sub l y z}`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `q = \d:B. {x | x IN ring_carrier l /\ ring_pow l x 2 = d}` THEN
    SUBGOAL_THEN `!d:B. FINITE((q:B->B->bool) d)` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN BETA_TAC THEN ASM_SIMP_TAC[UCB_SQUARE_ROOTS_FINITE];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(q:B->B->bool)(ring_sub l e1 e2) UNION q(ring_sub l e1 e3) UNION
      q(ring_sub l e2 e1) UNION q(ring_sub l e2 e3) UNION
      q(ring_sub l e3 e1) UNION q(ring_sub l e3 e2)` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN
    EXPAND_TAC "q" THEN BETA_TAC THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    SMT_TAC[]) in
  let UCB_FINITE_GENERATED_ALGEBRAIC = prove
   (`!(h:A->B) k l b.
          algebraic_extension(k,l) h /\ FINITE b /\ b SUBSET ring_carrier l
          ==> finite_extension
               (k,subfield_generated l (IMAGE h (ring_carrier k) UNION b)) h`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(k:A ring,l:B ring) h` THEN
      SIMP_TAC[ring_monomorphism; ring_homomorphism];
      ALL_TAC] THEN
    ABBREV_TAC `s = IMAGE (h:A->B) (ring_carrier k) UNION b` THEN
    SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier(subfield_generated l s)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension(k,subfield_generated l s) (h:A->B)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED] THEN
      ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FINITE_EQ_FINITELY_GENERATED_ALGEBRAIC_EXTENSION] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[finitely_generated_extension] THEN
      EXISTS_TAC `b:B->bool` THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[algebraic_extension] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                     `ring_carrier(subfield_generated l (s:B->bool))`; `x:B`]
                    ALGEBRAIC_OVER_SUBFIELD_GENERATED) THEN
      REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; FIRST_ASSUM MATCH_MP_TAC] THEN
      MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      ASM SET_TAC[]]) in
  let UCB_SQRT_FIELD_FINITE = prove
   (`!(h:A->B) k l e1 e2 e3.
          algebraic_extension(k,l) h /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\ e3 IN ring_carrier l
          ==> finite_extension
               (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION {e1,e2,e3} UNION
                  {x | x IN ring_carrier l /\
                       ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                             ~(y = z) /\ ring_pow l x 2 = ring_sub l y z})) h`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MATCH_MP_TAC UCB_FINITE_GENERATED_ALGEBRAIC THEN
    ASM_REWRITE_TAC[FINITE_UNION; FINITE_INSERT; FINITE_EMPTY; UNION_SUBSET;
                    INSERT_SUBSET; EMPTY_SUBSET] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[UCB_SQRT_SET_FINITE]; SET_TAC[]]) in
  let UCB_SQRT_FIELD_SEPARABLE = prove
   (`!(h:A->B) k l e1 e2 e3.
          algebraic_extension(k,l) h /\ algebraically_closed_field l /\
          ~(ring_char k = 2) /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
          e3 IN ring_carrier l /\
          ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
          ring_add l e1 (ring_add l e2 e3) IN IMAGE h (ring_carrier k) /\
          ring_add l (ring_mul l e1 e2)
           (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))
          IN IMAGE h (ring_carrier k) /\
          ring_mul l e1 (ring_mul l e2 e3) IN IMAGE h (ring_carrier k)
          ==> separable_extension
               (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION {e1,e2,e3} UNION
                  {x | x IN ring_carrier l /\
                       ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                             ~(y = z) /\ ring_pow l x 2 = ring_sub l y z})) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e1:B`; `e2:B`; `e3:B`]
      UCB_CUBIC_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      SUBFIELD_OF_SEPARABLE_CLOSURE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!w:B. w IN {e1,e2,e3} ==> w IN separable_closure(k,l)
        (h:A->B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN_SEPARABLE_CLOSURE] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B. x IN {x | x IN ring_carrier l /\
                      ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                            ~(y = z) /\ ring_pow l x 2 = ring_sub l y z}
            ==> separable_element(k,l) (h:A->B) x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `separable_element(k,l) (h:A->B) (ring_sub l y z)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_sub l y z IN separable_closure(k,l) (h:A->B)`
        MP_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
          REWRITE_TAC[subring_of; ring_sub] THEN ASM_SMT_TAC[];
          SIMP_TAC[IN_SEPARABLE_CLOSURE]];
        ALL_TAC] THEN
      MATCH_MP_TAC UCB_SQRT_SEPARABLE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `subring_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION {e1,e2,e3} UNION
        {x | x IN ring_carrier l /\
             ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                   ~(y = z) /\ ring_pow l x 2 = ring_sub l y z}) =
      subfield_generated l
       (IMAGE (h:A->B) (ring_carrier k) UNION {e1,e2,e3} UNION
        {x | x IN ring_carrier l /\
             ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                   ~(y = z) /\ ring_pow l x 2 = ring_sub l y z})`
    (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC SUBRING_EQ_SUBFIELD_GENERATED THEN
      MATCH_MP_TAC FIELD_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_UNION; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SEPARABLE_EXTENSION_GENERATED_BY_SEPARABLE THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_INSERT; FINITE_EMPTY;
                   UCB_SQRT_SET_FINITE];
      REWRITE_TAC[IN_UNION] THEN ASM_SMT_TAC[IN_SEPARABLE_CLOSURE]]) in
  let UCB_GALOIS_STABLE_GENERATED = prove
   (`!(h:A->B) k l s.
          normal_extension(k,l) h /\ field l /\ s SUBSET ring_carrier l /\
          IMAGE h (ring_carrier k) SUBSET s /\
          (!f. f IN group_carrier(galois_group(k,l) h) ==> IMAGE f s SUBSET s)
          ==> normal_extension(k,subfield_generated l s) h`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `ring_carrier(subfield_generated l (s:B->bool))`]
      NORMAL_EXTENSION_EQ_GALOIS_STABLE) THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_automorphism l (f:B->B)` THEN
      REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ring_monomorphism] THEN ASM_MESON_TAC[PERMUTES_INJECTIVE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`; `s:B->bool`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM_REWRITE_TAC[]) in
  let UCB_SQRT_FIELD_NORMAL = prove
   (`!(h:A->B) k l e1 e2 e3.
          algebraic_extension(k,l) h /\ algebraically_closed_field l /\
          ~(ring_char k = 2) /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
          e3 IN ring_carrier l /\
          ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
          ring_add l e1 (ring_add l e2 e3) IN IMAGE h (ring_carrier k) /\
          ring_add l (ring_mul l e1 e2)
           (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))
          IN IMAGE h (ring_carrier k) /\
          ring_mul l e1 (ring_mul l e2 e3) IN IMAGE h (ring_carrier k)
          ==> normal_extension
               (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION {e1,e2,e3} UNION
                  {x | x IN ring_carrier l /\
                       ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                             ~(y = z) /\ ring_pow l x 2 = ring_sub l y z})) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MATCH_MP_TAC UCB_GALOIS_STABLE_GENERATED THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `ring_monomorphism(k:A ring,l:B ring) h` THEN
        SIMP_TAC[ring_monomorphism; ring_homomorphism];
        SET_TAC[]];
      SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `f:B->B` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l,l) (f:B->B)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_automorphism l (f:B->B)` THEN
      REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w:B. w IN {e1,e2,e3} ==> w IN ring_carrier l`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v. v IN IMAGE (h:A->B) (ring_carrier k) ==> (f:B->B) v = v`
    ASSUME_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!w. w IN {e1,e2,e3} ==> (f:B->B) w IN {e1,e2,e3}`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC UCB_CUBIC_ROOTS_PERMUTED THEN
      EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `u:B` THEN
    REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      DISJ2_TAC THEN DISJ2_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[PERMUTES_IN_IMAGE]; ALL_TAC] THEN
    EXISTS_TAC `(f:B->B) y` THEN EXISTS_TAC `(f:B->B) z` THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l /\ (z:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INJECTIVE th]) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                     GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)])]) in
  let UCB_GENERATED_CONTAINS = prove
   (`!l (s:B->bool) t.
          t SUBSET ring_carrier l /\ t SUBSET s
          ==> t SUBSET ring_carrier(subfield_generated l s)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `s:B->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[]) in
  prove
   (`!(h:A->B) k l e1 e2 e3.
          algebraic_extension(k,l) h /\ algebraically_closed_field l /\
          ~(ring_char k = 2) /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
          e3 IN ring_carrier l /\
          ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
          ring_add l e1 (ring_add l e2 e3) IN IMAGE h (ring_carrier k) /\
          ring_add l (ring_mul l e1 e2)
           (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))
          IN IMAGE h (ring_carrier k) /\
          ring_mul l e1 (ring_mul l e2 e3) IN IMAGE h (ring_carrier k)
          ==> ring_carrier
               (subfield_generated l
                 (IMAGE h (ring_carrier k) UNION {e1,e2,e3} UNION
                  {x | x IN ring_carrier l /\
                       ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                             ~(y = z) /\ ring_pow l x 2 = ring_sub l y z}))
              IN finite_galois_subfields(k,l) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
      MATCH_MP_TAC UCB_GENERATED_CONTAINS THEN CONJ_TAC THENL
       [UNDISCH_TAC `ring_monomorphism(k:A ring,l:B ring) h` THEN
        SIMP_TAC[ring_monomorphism; ring_homomorphism];
        SET_TAC[]];
      MATCH_MP_TAC UCB_SQRT_FIELD_FINITE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[galois_extension] THEN CONJ_TAC THENL
       [MATCH_MP_TAC UCB_SQRT_FIELD_NORMAL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC UCB_SQRT_FIELD_SEPARABLE THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: M = subfield_generated l m; (v,q) a valuation subring *)
(* of M and its maximal ideal (the FLT/galrep.ml convention); 2 and j(E) in  *)
(* v.                                                                        *)
(* ------------------------------------------------------------------------- *)

(* OPS and the UCB_ helpers are local lets.                                  *)
let EC_GALOIS_GOOD_MODEL_INERTIA_FAITHFUL_TWO =
  let OPS = tl(CONJUNCTS SUBFIELD_GENERATED) @
      [RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
       RING_OF_NUM_SUBFIELD_GENERATED; RING_CHAR_SUBFIELD_GENERATED] in
  let UCB_EC_INVARIANTS_MAP = prove
   (`!k l (h:A->B) a1 a2 a3 a4 a6.
          field k /\ ring_homomorphism(k,l) h /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k
              /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k
          ==> ec_b2(l,h a1,h a2,h a3,h a4,h a6) = h(ec_b2(k,a1,a2,a3,a4,a6)) /\
              ec_b4(l,h a1,h a2,h a3,h a4,h a6) = h(ec_b4(k,a1,a2,a3,a4,a6)) /\
              ec_b6(l,h a1,h a2,h a3,h a4,h a6) = h(ec_b6(k,a1,a2,a3,a4,a6)) /\
              ec_jinv(l,h a1,h a2,h a3,h a4,h a6) =
              h(ec_jinv(k,a1,a2,a3,a4,a6))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_c4(l,h a1,h a2,h a3,h a4,h a6) = (h:A->B)(ec_c4(k,a1,a2,a3,a4,a6))`
    ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_b2] THEN
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
      CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_b4] THEN
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
      CONV_TAC SYM_CONV THEN REWRITE_TAC[ec_b6] THEN
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
      ALL_TAC] THEN
    REWRITE_TAC[ec_jinv; ring_div] THEN ASM_SIMP_TAC[EC_DISC_MAP] THEN
    SUBGOAL_THEN
     `ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring) /\
      ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV)
        THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_POW;
        RING_INV]) in
  let UCB_SYM_IMAGE = prove
   (`!(h:A->B) k l a1 a2 a3 a4 a6 e1 e2 e3.
          field k /\ field l /\ ring_homomorphism(k,l) h /\
          ~(ring_char k = 2) /\ ~(ring_char l = 2) /\
          a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k
              /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\ e3 IN ring_carrier l
              /\
          ec_b2(l,h a1,h a2,h a3,h a4,h a6) =
          ring_neg l (ring_mul l (ring_of_num l 4)
            (ring_add l e1 (ring_add l e2 e3))) /\
          ec_b4(l,h a1,h a2,h a3,h a4,h a6) =
          ring_mul l (ring_of_num l 2)
           (ring_add l (ring_mul l e1 e2)
             (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))) /\
          ec_b6(l,h a1,h a2,h a3,h a4,h a6) =
          ring_neg l (ring_mul l (ring_of_num l 4)
            (ring_mul l e1 (ring_mul l e2 e3)))
          ==> ring_add l e1 (ring_add l e2 e3) IN IMAGE h (ring_carrier k) /\
              ring_add l (ring_mul l e1 e2)
               (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))
              IN IMAGE h (ring_carrier k) /\
              ring_mul l e1 (ring_mul l e2 e3) IN IMAGE h (ring_carrier k)`,
    SUBGOAL_THEN
     `!l c y:B. field l /\ c IN ring_carrier l /\ y IN ring_carrier l /\
                ~(c = ring_0 l)
              ==> ring_div l (ring_mul l c y) c = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
      TRANS_TAC EQ_TRANS `ring_mul l (ring_mul l (ring_inv l c) c) (y:B)` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `ring_inv l c IN ring_carrier (l:B ring)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_INV]; RING_TAC];
        ASM_SIMP_TAC[FIELD_MUL_LINV; RING_MUL_LID]];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] UCB_EC_INVARIANTS_MAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_DIV)
        THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_NEG) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!n x (y:B). x IN ring_carrier k /\ y IN ring_carrier l /\
            ~(ring_of_num l n = ring_0 l) /\ ~(ring_of_num k n = ring_0 k) /\
            ((h:A->B) x = ring_mul l (ring_of_num l n) y \/
             h x = ring_neg l (ring_mul l (ring_of_num l n) y))
            ==> y IN IMAGE h (ring_carrier k)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THENL
       [EXISTS_TAC `ring_div k x (ring_of_num k n):A`;
        EXISTS_TAC `ring_div k (ring_neg k x) (ring_of_num k n):A`] THEN
      ASM_SIMP_TAC[RING_OF_NUM; RING_NEG; RING_DIV; RING_NEG_NEG; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring) /\
      ec_b4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
      ec_b6(k,a1,a2,a3,a4,a6) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_of_num l 2 = ring_0 (l:B ring)) /\
      ~(ring_of_num l 4 = ring_0 (l:B ring)) /\
      ~(ring_of_num k 2 = ring_0 (k:A ring)) /\
      ~(ring_of_num k 4 = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_TWO_NZ] THEN
      REWRITE_TAC[ARITH_RULE `4 = 2 * 2`; RING_OF_NUM_MUL] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM; FIELD_TWO_NZ];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`4`; `ec_b2(k,a1,a2,a3,a4,a6):A`];
      MAP_EVERY EXISTS_TAC [`2`; `ec_b4(k,a1,a2,a3,a4,a6):A`];
      MAP_EVERY EXISTS_TAC [`4`; `ec_b6(k,a1,a2,a3,a4,a6):A`]] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL]) in
  let UCB_FIX_W = prove
   (`!(h:A->B) k l v q g w.
          field_extension(k,l) h /\ valuation_subring l v /\
          maximal_ideal (subring_generated l v) q /\
          ring_inv l (ring_of_num l 2) IN v /\
          g IN group_carrier(inertia_group(k,l) h (subring_generated l v) q) /\
          w IN ring_carrier l /\ ~(w = ring_0 l) /\
          g(ring_pow l w 2) = ring_pow l w 2 /\
          ring_sub l (ring_mul l (ring_inv l (g w)) w) (ring_1 l) IN q
          ==> g w = w`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring])
          THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
      SUBGOAL_THEN `ring_carrier(subring_generated l (v:B->bool)) = v`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                     `subring_generated l (v:B->bool)`; `q:B->bool`]
             (CONJUNCT1 INERTIA_GROUP)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM;
                     MAXIMAL_IMP_RING_IDEAL; SUBSET_REFL];
        DISCH_TAC THEN
        UNDISCH_TAC
         `(g:B->B) IN
          group_carrier
           (inertia_group(k,l) (h:A->B) (subring_generated l v) q)` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      SUBGOAL_THEN `(g:B->B) w IN ring_carrier l` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(l,l) (g:B->B)` THEN
        REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow l ((g:B->B) w) 2 = ring_pow l w 2` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`]
          RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`w:B`; `2`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      ASM_CASES_TAC `(g:B->B) w = w` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_add l ((g:B->B) w) w = ring_0 l` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `ring_sub l ((g:B->B) w) w`;
                       `ring_add l ((g:B->B) w) w`] INTEGRAL_DOMAIN_MUL_EQ_0)
                           THEN
        ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_SUB_EQ_0] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
        MATCH_MP_TAC(RING_RULE
         `!l w y:B. w IN ring_carrier l /\ y IN ring_carrier l /\
                    ring_pow l y 2 = ring_pow l w 2
                    ==> ring_mul l (ring_sub l y w) (ring_add l y w) =
                        ring_0 l`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `ring_of_num l 2 = ring_0 (l:B ring)` THENL
       [MATCH_MP_TAC(RING_RULE
         `!l w y:B. w IN ring_carrier l /\ y IN ring_carrier l /\
                    ring_mul l (ring_of_num l 2) w = ring_0 l /\
                    ring_add l y w = ring_0 l
                    ==> y = w`) THEN
        EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[RING_MUL_LZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((g:B->B) w = ring_0 l)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `ring_add l ((g:B->B) w) w = ring_0 l` THEN
        ASM_SIMP_TAC[RING_ADD_LZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_1 l IN (q:B->bool)` MP_TAC THENL
       [SUBGOAL_THEN
         `ring_1 l =
          ring_mul l (ring_neg l (ring_inv l (ring_of_num l 2)))
           (ring_sub l (ring_mul l (ring_inv l ((g:B->B) w)) w) (ring_1 l))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(RING_RULE
           `!l w y i j:B.
              w IN ring_carrier l /\ y IN ring_carrier l /\
              i IN ring_carrier l /\ j IN ring_carrier l /\
              ring_mul l (ring_of_num l 2) i = ring_1 l /\
              ring_mul l j y = ring_1 l /\
              ring_add l y w = ring_0 l
              ==> ring_1 l =
                  ring_mul l (ring_neg l i)
                   (ring_sub l (ring_mul l j w) (ring_1 l))`) THEN
          EXISTS_TAC `(g:B->B) w` THEN
          ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_MUL_LINV; RING_OF_NUM];
          MP_TAC(ISPECL
           [`subring_generated l (v:B->bool)`; `q:B->bool`;
            `ring_neg l (ring_inv l (ring_of_num l 2)):B`;
            `ring_sub l (ring_mul l (ring_inv l ((g:B->B) w)) w) (ring_1 l)`]
                IN_RING_IDEAL_LMUL) THEN
          ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED;
                       IN_SUBRING_NEG]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
        RING_IDEAL_EQ_CARRIER) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `q:B->bool`]
        MAXIMAL_IMP_PROPER_IDEAL) THEN
      ASM_REWRITE_TAC[proper_ideal; PSUBSET] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]) in
  let UCB_FIX_ROOTS = prove
   (`!f a1 a2 a3 a4 a6 e1 e2 e3 (g:A->A).
          field f /\ ~(ring_char f = 2) /\
          a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
          a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
          a6 IN ring_carrier f /\
          ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
          e1 IN ring_carrier f /\ e2 IN ring_carrier f /\
          e3 IN ring_carrier f /\
          ec_b2(f,a1,a2,a3,a4,a6) =
          ring_neg f (ring_mul f (ring_of_num f 4)
            (ring_add f e1 (ring_add f e2 e3))) /\
          ec_b4(f,a1,a2,a3,a4,a6) =
          ring_mul f (ring_of_num f 2)
           (ring_add f (ring_mul f e1 e2)
             (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3))) /\
          ec_b6(f,a1,a2,a3,a4,a6) =
          ring_neg f (ring_mul f (ring_of_num f 4)
            (ring_mul f e1 (ring_mul f e2 e3))) /\
          (!P. P IN ec_tors(f,a1,a2,a3,a4,a6) 2 ==> ec_map g P = P)
          ==> g e1 = e1 /\ g e2 = e2 /\ g e3 = e3`,
    let fix_tac e =
      MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; e]
        EC_TWO_TORSION_ROOT_POINT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        RING_TAC;
        DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o C MATCH_MP th)) THEN
        SIMP_TAC[ec_map; option_INJ; PAIR_EQ]] in
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [fix_tac `e1:A`; fix_tac `e2:A`; fix_tac `e3:A`]) in
  let UCB_FIX_SQRT_OTHER = prove
   (`!(h:A->B) k l v q g w x.
          field_extension(k,l) h /\ valuation_subring l v /\
          maximal_ideal (subring_generated l v) q /\
          ring_inv l (ring_of_num l 2) IN v /\
          g IN group_carrier(inertia_group(k,l) h (subring_generated l v) q) /\
          w IN ring_carrier l /\ ~(w = ring_0 l) /\ g w = w /\
          x IN ring_carrier l /\
          ring_pow l (ring_div l x w) 2 IN v /\
          ring_inv l (ring_pow l (ring_div l x w) 2) IN v /\
          g(ring_pow l (ring_div l x w) 2) = ring_pow l (ring_div l x w) 2
          ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `q:B->bool`;
                   `g:B->B`; `ring_div l x (w:B)`] INERTIA_GROUP_FIX_SQRT_UNIT)
                       THEN
    ASM_SIMP_TAC[RING_DIV] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN `ring_carrier(subring_generated l (v:B->bool)) = v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `subring_generated l (v:B->bool)`; `q:B->bool`]
           (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM;
                   MAXIMAL_IMP_RING_IDEAL; SUBSET_REFL];
      DISCH_TAC THEN
      UNDISCH_TAC
       `(g:B->B) IN
        group_carrier
         (inertia_group(k,l) (h:A->B) (subring_generated l v) q)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(g:B->B) x IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(l,l) (g:B->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`] FIELD_HOMOMORPHISM_DIV)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(g:B->B)(ring_div l x w) = ring_div l x w` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_div] THEN DISCH_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!l a b w i:B. a IN ring_carrier l /\ b IN ring_carrier l /\
                    w IN ring_carrier l /\ i IN ring_carrier l /\
                    ring_mul l w i = ring_1 l /\
                    ring_mul l a i = ring_mul l b i ==> a = b`) THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `w:B`; `ring_inv l (w:B)`] THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]) in
  let UCB_FIXED_GENERATED = prove
   (`!(g:B->B) l m t.
          field l /\ m subfield_of l /\
          ring_homomorphism(subfield_generated l m,subfield_generated l m) g /\
          t SUBSET m /\ (!x. x IN t ==> g x = x)
          ==> !x. x IN ring_carrier(subfield_generated l t) ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `g:B->B`]
      SUBFIELD_OF_FIXPOINTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; ring_endomorphism]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_SUBFIELD_GENERATED_REV) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `{x:B | x IN m /\ g x = x}`; `t:B->bool`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SET_TAC[]]) in
  let UCB_FIX_SQRTS = prove
   (`!(h:A->B) k l v q g w e1 e2 e3 x y z.
          field_extension(k,l) h /\ valuation_subring l v /\
          maximal_ideal (subring_generated l v) q /\
          ring_inv l (ring_of_num l 2) IN v /\
          g IN group_carrier(inertia_group(k,l) h (subring_generated l v) q) /\
          ring_homomorphism(l,l) g /\
          e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
          e3 IN ring_carrier l /\ ~(e1 = e2) /\
          g e1 = e1 /\ g e2 = e2 /\ g e3 = e3 /\
          w IN ring_carrier l /\ ring_pow l w 2 = ring_sub l e2 e1 /\ g w = w /\
          ring_div l (ring_sub l e3 e1) (ring_sub l e2 e1) IN v /\
          ring_inv l (ring_div l (ring_sub l e3 e1) (ring_sub l e2 e1)) IN v /\
          ring_sub l (ring_1 l) (ring_div l (ring_sub l e3 e1) (ring_sub l e2
              e1))
          IN v /\
          ring_inv l (ring_sub l (ring_1 l)
            (ring_div l (ring_sub l e3 e1) (ring_sub l e2 e1))) IN v /\
          x IN ring_carrier l /\ y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
          ~(y = z) /\ ring_pow l x 2 = ring_sub l y z
          ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l /\ z IN ring_carrier l /\
                  (g:B->B) y = y /\ g z = z` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(y:B) IN {e1,e2,e3}`; `(z:B) IN {e1,e2,e3}`] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l e2 e1 IN ring_carrier l /\
                  ~(ring_sub l e2 e1:B = ring_0 l)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
      UNDISCH_TAC `~(e1:B = e2)` THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_pow l (w:B) 2 = ring_sub l e2 e1` THEN
      ASM_REWRITE_TAC[RING_RULE `ring_pow l (ring_0 l:B) 2 = ring_0 l`] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow l (ring_div l x w) 2 =
      ring_div l (ring_sub l y z) (ring_sub l e2 e1:B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MATCH_MP_TAC(RING_RULE
       `!l x w iw y z d i:B.
          x IN ring_carrier l /\ w IN ring_carrier l /\ iw IN ring_carrier l /\
          y IN ring_carrier l /\ z IN ring_carrier l /\ d IN ring_carrier l /\
          i IN ring_carrier l /\
          ring_mul l w iw = ring_1 l /\ ring_mul l d i = ring_1 l /\
          ring_pow l w 2 = d /\ ring_pow l x 2 = ring_sub l y z
          ==> ring_pow l (ring_mul l x iw) 2 = ring_mul l (ring_sub l y z) i`)
              THEN
      MAP_EVERY EXISTS_TAC [`w:B`; `ring_sub l e2 e1:B`] THEN
      ASM_SIMP_TAC[RING_INV; RING_SUB; FIELD_MUL_RINV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`] FIELD_HOMOMORPHISM_DIV)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `g:B->B`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:B->B)(ring_div l (ring_sub l y z) (ring_sub l e2 e1)) =
      ring_div l (ring_sub l y z) (ring_sub l e2 e1)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:B. a IN v /\ ring_inv l a IN v
            ==> ring_neg l a IN v /\ ring_inv l (ring_neg l a) IN v`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:B` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `a = ring_0 l:B` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[RING_INV_0]) THEN
        ASM_REWRITE_TAC[RING_NEG_0; RING_INV_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv l (ring_neg l a) = ring_neg l (ring_inv l a:B)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_RINV_UNIQUE THEN
        ASM_SIMP_TAC[RING_NEG; RING_INV; RING_MUL_LNEG; RING_MUL_RNEG;
                     RING_NEG_NEG; FIELD_MUL_RINV; RING_1];
        ASM_SIMP_TAC[RING_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div l (ring_sub l y z) (ring_sub l e2 e1:B) IN v /\
      ring_inv l (ring_div l (ring_sub l y z) (ring_sub l e2 e1)) IN v`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_div l (ring_sub l e2 e1) (ring_sub l e2 e1:B) = ring_1 l /\
        ring_div l (ring_sub l e1 e2) (ring_sub l e2 e1) =
        ring_neg l (ring_1 l) /\
        ring_div l (ring_sub l e1 e3) (ring_sub l e2 e1) =
        ring_neg l (ring_div l (ring_sub l e3 e1) (ring_sub l e2 e1)) /\
        ring_div l (ring_sub l e3 e2) (ring_sub l e2 e1) =
        ring_neg l (ring_sub l (ring_1 l)
          (ring_div l (ring_sub l e3 e1) (ring_sub l e2 e1))) /\
        ring_div l (ring_sub l e2 e3) (ring_sub l e2 e1) =
        ring_sub l (ring_1 l) (ring_div l (ring_sub l e3 e1) (ring_sub l e2
            e1))`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ring_div] THEN
        MATCH_MP_TAC(RING_RULE
         `!l e1 e2 e3 i:B.
            e1 IN ring_carrier l /\ e2 IN ring_carrier l /\
            e3 IN ring_carrier l /\ i IN ring_carrier l /\
            ring_mul l (ring_sub l e2 e1) i = ring_1 l
            ==> ring_mul l (ring_sub l e2 e1) i = ring_1 l /\
                ring_mul l (ring_sub l e1 e2) i = ring_neg l (ring_1 l) /\
                ring_mul l (ring_sub l e1 e3) i =
                ring_neg l (ring_mul l (ring_sub l e3 e1) i) /\
                ring_mul l (ring_sub l e3 e2) i =
                ring_neg l (ring_sub l (ring_1 l)
                  (ring_mul l (ring_sub l e3 e1) i)) /\
                ring_mul l (ring_sub l e2 e3) i =
                ring_sub l (ring_1 l) (ring_mul l (ring_sub l e3 e1) i)`) THEN
        ASM_SIMP_TAC[RING_INV; RING_SUB; FIELD_MUL_RINV];
        ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [`~(y:B = z)`; `(y:B) IN {e1,e2,e3}`; `(z:B) IN {e1,e2,e3}`] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RING_INV_1] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_INV_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:B->bool`; `q:B->bool`;
                   `g:B->B`; `w:B`; `x:B`] UCB_FIX_SQRT_OTHER) THEN
    ASM_REWRITE_TAC[]) in
  let UCB_LEGENDRE_AT_M = prove
   (`!(l:B ring) m v a1 a2 a3 a4 a6 e1 e2 e3 w.
          field l /\ m subfield_of l /\ ~(ring_char l = 2) /\
          valuation_subring (subfield_generated l m) v /\
          ring_inv l (ring_of_num l 2) IN v /\
          a1 IN m /\ a2 IN m /\ a3 IN m /\ a4 IN m /\ a6 IN m /\
          ~(ec_disc(subfield_generated l m,a1,a2,a3,a4,a6) = ring_0 l) /\
          ec_jinv(subfield_generated l m,a1,a2,a3,a4,a6) IN v /\
          e1 IN m /\ e2 IN m /\ e3 IN m /\
          ec_b2(subfield_generated l m,a1,a2,a3,a4,a6) =
          ring_neg l (ring_mul l (ring_of_num l 4)
            (ring_add l e1 (ring_add l e2 e3))) /\
          ec_b4(subfield_generated l m,a1,a2,a3,a4,a6) =
          ring_mul l (ring_of_num l 2) (ring_add l (ring_mul l e1 e2)
            (ring_add l (ring_mul l e1 e3) (ring_mul l e2 e3))) /\
          ec_b6(subfield_generated l m,a1,a2,a3,a4,a6) =
          ring_neg l (ring_mul l (ring_of_num l 4)
            (ring_mul l e1 (ring_mul l e2 e3))) /\
          w IN m /\ ring_pow l w 2 = ring_sub l e2 e1
          ==> ?r z t b1 b2 b3 b4 b6.
                (w,r,z,t) IN ec_covs(subfield_generated l m) /\
                ec_cov(subfield_generated l m,a1,a2,a3,a4,a6) (w,r,z,t) =
                (subfield_generated l m,b1,b2,b3,b4,b6) /\
                b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
                ~(ec_disc(subfield_generated l m,b1,b2,b3,b4,b6) = ring_0 l) /\
                ring_inv l (ec_disc(subfield_generated l m,b1,b2,b3,b4,b6))
                IN v /\
                ring_div (subfield_generated l m) (ring_sub l e3 e1)
                  (ring_sub l e2 e1) IN v /\
                ring_inv (subfield_generated l m)
                  (ring_div (subfield_generated l m) (ring_sub l e3 e1)
                    (ring_sub l e2 e1)) IN v /\
                ring_sub l (ring_1 l)
                  (ring_div (subfield_generated l m) (ring_sub l e3 e1)
                    (ring_sub l e2 e1)) IN v /\
                ring_inv (subfield_generated l m)
                  (ring_sub l (ring_1 l)
                    (ring_div (subfield_generated l m) (ring_sub l e3 e1)
                      (ring_sub l e2 e1))) IN v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(subfield_generated l (m:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (subfield_generated l m) (ring_of_num l 2) =
      ring_inv l (ring_of_num l 2:B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[FIELD_TWO_NZ; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `2`] RING_OF_NUM) THEN
      ASM_SIMP_TAC[RING_OF_NUM_SUBFIELD_GENERATED;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `v:B->bool`;
      `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`; `e1:B`; `e2:B`; `e3:B`; `w:B`]
      EC_LEGENDRE_FORM_VALUATION_SUBRING) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: OPS); ALL_TAC] THEN
    REWRITE_TAC[UNWIND_THM2; ec_legendre] THEN REWRITE_TAC OPS THEN
    ABBREV_TAC
     `lam = ring_div (subfield_generated l m) (ring_sub l e3 e1)
              (ring_sub l e2 e1):B` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE OPS) THEN
    SUBGOAL_THEN `ring_neg l (ring_add l (ring_1 l) lam):B IN v`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (subfield_generated l m)
        (ec_disc(subfield_generated l m,ring_0 l,
                 ring_neg l (ring_add l (ring_1 l) lam),ring_0 l,lam,
                 ring_0 l)) =
      ring_inv l
        (ec_disc(subfield_generated l (m:B->bool),ring_0 l,
                 ring_neg l (ring_add l (ring_1 l) lam),ring_0 l,lam,
                 ring_0 l))`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `!s t x:B. s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`e1:B`;
      `ring_div (subfield_generated l m) (ring_neg l a1) (ring_of_num l 2):B`;
      `ring_div (subfield_generated l m)
         (ring_neg l (ring_add l a3 (ring_mul l e1 a1))) (ring_of_num l 2):B`;
      `ring_0 l:B`; `ring_neg l (ring_add l (ring_1 l) lam):B`;
      `ring_0 l:B`; `lam:B`; `ring_0 l:B`] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(h:A->B) k l a1 a2 a3 a4 a6.
      algebraic_extension(k,l) h /\ algebraically_closed_field l /\
      ~(ring_char k = 2) /\
      a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
      a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
      ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
      ==> ?s. s IN finite_galois_subfields(k,l) h /\
              !m v q.
                m subfield_of l /\ s SUBSET m /\
                valuation_subring (subfield_generated l m) v /\
                maximal_ideal (subring_generated (subfield_generated l m) v) q
                    /\
                ring_inv l (ring_of_num l 2) IN v /\
                h(ec_jinv(k,a1,a2,a3,a4,a6)) IN v
                ==> ?u r z t b1 b2 b3 b4 b6.
                      (u,r,z,t) IN ec_covs(subfield_generated l m) /\
                      ec_cov(subfield_generated l m,h a1,h a2,h a3,h a4,h a6)
                            (u,r,z,t) =
                      (subfield_generated l m,b1,b2,b3,b4,b6) /\
                      b1 IN v /\ b2 IN v /\ b3 IN v /\ b4 IN v /\ b6 IN v /\
                      ~(ec_disc(subfield_generated l m,b1,b2,b3,b4,b6) =
                        ring_0 l) /\
                      ring_inv l (ec_disc(subfield_generated l m,b1,b2,b3,b4,
                          b6))
                      IN v /\
                      !g. g IN group_carrier
                                (inertia_group(k,subfield_generated l m) h
                                  (subring_generated (subfield_generated l m) v)
                                  q) /\
                          (!P. P IN ec_tors(subfield_generated l m,h a1,h a2,
                                            h a3,h a4,h a6) 2
                               ==> ec_map g P = P) /\
                          (?u1 r1 z1 t1.
                             ec_cov_mul (subfield_generated l m)
                               (ec_cov_inv (subfield_generated l m)
                                 (g u,g r,g z,g t)) (u,r,z,t) = (u1,r1,z1,t1) /\
                             u1 IN v /\ ring_inv l u1 IN v /\
                             r1 IN v /\ z1 IN v /\ t1 IN v /\
                             ring_sub l u1 (ring_1 l) IN q /\
                             r1 IN q /\ z1 IN q /\ t1 IN q)
                          ==> !x. x IN s ==> g x = x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B)(ec_disc(k,a1,a2,a3,a4,a6)) = ring_0 l)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
            RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`]
           EC_TWO_TORSION_ROOTS_ALGCLOSED) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e1:B`; `e2:B`; `e3:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `e1:B`; `e2:B`; `e3:B`] UCB_SYM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e1:B`; `e2:B`; `e3:B`]
           EC_TWO_TORSION_SQRT_FIELD_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `gens = IMAGE (h:A->B) (ring_carrier k) UNION {e1,e2,e3} UNION
             {x | x IN ring_carrier l /\
                  ?y z. y IN {e1,e2,e3} /\ z IN {e1,e2,e3} /\
                        ~(y = z) /\ ring_pow l x 2 = ring_sub l y z}` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(gens:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "gens" THEN
      REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `ring_sub l e2 e1:B`; `2`]
           ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ASM_SIMP_TAC[RING_SUB; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(e2:B = e1)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o GSYM); ALL_TAC] THEN
    SUBGOAL_THEN `(w:B) IN gens` ASSUME_TAC THENL
     [EXPAND_TAC "gens" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
      DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`e2:B`; `e1:B`] THEN ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow l (ring_0 l) 2 = ring_sub l e2 (e1:B)` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[RING_SUB_EQ_0];
      ALL_TAC] THEN
    EXISTS_TAC `ring_carrier(subfield_generated l (gens:B->bool))` THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`m:B->bool`; `v:B->bool`; `q:B->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(gens:B->bool) SUBSET m` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `gens:B->bool`]
             SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      UNDISCH_TAC
       `ring_carrier(subfield_generated l (gens:B->bool)) SUBSET m` THEN
      UNDISCH_TAC `(gens:B->bool) SUBSET ring_carrier l` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN m` ASSUME_TAC THENL
     [MP_TAC(ASSUME `(gens:B->bool) SUBSET m`) THEN EXPAND_TAC "gens" THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e1:B) IN m /\ e2 IN m /\ e3 IN m /\ w IN m`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `(gens:B->bool) SUBSET m`) THEN
      MP_TAC(ASSUME `(w:B) IN gens`) THEN EXPAND_TAC "gens" THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field(subfield_generated l (m:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `field_extension(k,subfield_generated l m) (h:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,subfield_generated l m) (h:A->B)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension(k,subfield_generated l m) (h:A->B)` THEN
      SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_b2(subfield_generated l m,h a1,h a2,h a3,h a4,h a6) =
      ec_b2(l,(h:A->B) a1,h a2,h a3,h a4,h a6) /\
      ec_b4(subfield_generated l m,h a1,h a2,h a3,h a4,h a6) =
      ec_b4(l,h a1,h a2,h a3,h a4,h a6) /\
      ec_b6(subfield_generated l m,h a1,h a2,h a3,h a4,h a6) =
      ec_b6(l,h a1,h a2,h a3,h a4,h a6)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REWRITE_TAC OPS; ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_jinv(subfield_generated l m,h a1,h a2,h a3,h a4,h a6) =
      (h:A->B)(ec_jinv(k,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `subfield_generated l (m:B->bool)`;
                     `h:A->B`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
             UCB_EC_INVARIANTS_MAP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `m:B->bool`; `v:B->bool`; `(h:A->B) a1`;
                   `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
                   `e1:B`; `e2:B`; `e3:B`; `w:B`] UCB_LEGENDRE_AT_M) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EC_DISC_MAP; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`r0:B`; `z0:B`; `t0:B`; `b1:B`; `b2:B`; `b3:B`;
                         `b4:B`; `b6:B`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:B`; `r0:B`; `z0:B`; `t0:B`; `b1:B`; `b2:B`;
                          `b3:B`; `b4:B`; `b6:B`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SUBGOAL_THEN
     `ring_carrier(subring_generated (subfield_generated l m) (v:B->bool)) = v`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                   `subring_generated (subfield_generated l m) (v:B->bool)`;
                   `q:B->bool`] (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM;
                   MAXIMAL_IMP_RING_IDEAL; SUBSET_REFL];
      DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[th; IN_ELIM_THM] (ASSUME
       `(g:B->B) IN
        group_carrier
         (inertia_group(k,subfield_generated l m) (h:A->B)
           (subring_generated (subfield_generated l m) v) q)`))) THEN
      STRIP_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier k ==> (g:B->B)((h:A->B) x) = h x`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:B->B) IN
        group_carrier(galois_group(k,subfield_generated l m) (h:A->B))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (subfield_generated l m) (ring_of_num l 2) =
      ring_inv l (ring_of_num l 2:B)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[FIELD_TWO_NZ; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
      MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `2`] RING_OF_NUM) THEN
      ASM_SIMP_TAC[RING_OF_NUM_SUBFIELD_GENERATED;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated l (m:B->bool)`; `(h:A->B) a1`;
                   `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
                   `e1:B`; `e2:B`; `e3:B`; `g:B->B`] UCB_FIX_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: EC_DISC_MAP ::
                   RING_MONOMORPHISM_EQ_0 :: OPS);
      STRIP_TAC] THEN
    SUBGOAL_THEN `(g:B->B)(ring_sub l e2 e1) = ring_sub l e2 e1` ASSUME_TAC
        THENL
     [MP_TAC(SPECL [`e2:B`; `e1:B`] (MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
       `ring_homomorphism(subfield_generated l m,subfield_generated l m)
          (g:B->B)`))) THEN
      ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: OPS);
      ALL_TAC] THEN
    UNDISCH_TAC
     `ec_cov_mul (subfield_generated l m)
        (ec_cov_inv (subfield_generated l m) ((g:B->B) w,g r0,g z0,g t0))
        (w,r0,z0,t0) = (u1,r1,z1,t1)` THEN
    REWRITE_TAC([ec_cov_mul; ec_cov_inv; PAIR_EQ; LET_DEF; LET_END_DEF] @
                OPS) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                   `v:B->bool`; `q:B->bool`; `g:B->B`; `w:B`] UCB_FIX_W) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: OPS); DISCH_TAC] THEN
    MATCH_MP_TAC UCB_FIXED_GENERATED THEN
    EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN m` ASSUME_TAC THENL
     [MP_TAC(ASSUME `(gens:B->bool) SUBSET m`) THEN
      MP_TAC(ASSUME `(x:B) IN gens`) THEN SET_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(x:B) IN gens` THEN EXPAND_TAC "gens" THEN
    REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [UNDISCH_TAC `(x:B) IN IMAGE (h:A->B) (ring_carrier k)` THEN
      REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(x:B) IN {e1,e2,e3}` THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:B` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                     `v:B->bool`; `q:B->bool`; `g:B->B`; `w:B`; `e1:B`; `e2:B`;
                     `e3:B`; `x:B`; `y:B`; `z:B`] UCB_FIX_SQRTS) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC(CARRIER_SUBFIELD_GENERATED_SUBFIELD :: OPS);
        DISCH_THEN ACCEPT_TAC]]);;
