(* ========================================================================= *)
(* Unit Kummer => flat over Z_p. The setting is the local one: c is          *)
(* algebraically closed and algebraic over Q_p along h, g is a               *)
(* nonarchimedean absolute value on c whose unit ball is the integral        *)
(* closure of Z_p, Gc = galois_group(padic_integer_ring p,c) (h o            *)
(* padic_integer_inclusion p), and t in Gc is an inertia element when g(t y  *)
(* - y) < 1 whenever g y <= 1.                                               *)
(*                                                                           *)
(* FLAT_GALOIS_MODULE_PADIC_UNIT_KUMMER: for p odd, a representation rh of   *)
(* Gc on A^2 (A finite with p^N = 0) with open kernel, upper triangular      *)
(* [chi1, cc; 0, chi2] in a unimodular basis, chi2 = 1 on inertia, chi1      *)
(* chi2 cyclotomic and cc of unit Kummer form on inertia (cc t = sum_i       *)
(* k_i(t) a_i where t(x_i) = zeta^k_i(t) x_i, x_i^(p^N) = u_i, g(u_i) = 1,   *)
(* u_i inertia-fixed) is a flat_galois_module over Z_p.                      *)
(*                                                                           *)
(* Route: (1) a finite unramified Galois level L containing the u_i on which *)
(* chi2 = 1 (PADIC_UNRAMIFIED_LEVEL_EXISTS); (2) on Gal(c/L) the corner      *)
(* cocycle is the Kummer cocycle (PADIC_UNRAMIFIED_KUMMER_COCYCLE, by        *)
(* PADIC_INERTIA_MOVES_PRIME_ROOT_OF_UNITY); (3) over O_L a Hopf order from  *)
(* Kummer coordinates (HOPF_ORDER_KUMMER_COORDINATES,                        *)
(* FINITE_ABELIAN_GROUP_PRIME_POWER_CHARACTERS,                              *)
(* HOPF_ORDER_UNIT_KUMMER_EXTENSION); (4) the greatest Hopf order over O_L   *)
(* (hopforders.ml's HOPF_ORDER_GREATEST) is stable under the twists of all   *)
(* of Gc (HOPF_ORDER_TWIST, HOPF_ORDER_GREATEST_TWIST); (5) its              *)
(* Gc-equivariant elements form a Hopf order over Z_p                        *)
(* (HOPF_ORDER_TRACE_DESCENT, with the trace-dual basis of O_L:              *)
(* PADIC_UNRAMIFIED_TRACE_DESCENT_DATA,                                      *)
(* RING_HOMOMORPHISMS_TRACE_DUAL_TRANSPOSE); (6)                             *)
(* HOPF_ORDER_FLAT_GALOIS_MODULE at Z_p.                                     *)
(*                                                                           *)
(* The local lemmas of a proof are local lets (only the 12 theorems are      *)
(* bound).                                                                   *)
(*                                                                           *)
(* needs FLT/inertiakummer.ml, FLT/hopforders.ml (its closure has            *)
(* FLT/flatcoords.ml) and FLT/localfield_unrint.ml.                          *)
(* No definitions, no constants.                                             *)
(* ========================================================================= *)

needs "FLT/inertiakummer.ml";;
needs "FLT/hopforders.ml";;
needs "FLT/localfield_unrint.ml";;

(* ------------------------------------------------------------------------- *)
(* Hopf orders over a Galois-stable subring O: twists, the greatest one, and *)
(* descent by trace data.                                                    *)
(* ------------------------------------------------------------------------- *)

(* The twisted image s.B = {x |-> s(f(m(s^-1) x)) | f IN B} of a Hopf order  *)
(* B over (subring_generated w O,w) I is one, for s in galois_group(r,w) u   *)
(* with s(O), s^-1(O) SUBSET O and an action m of the Galois group by group  *)
(* homomorphisms. As HOPF_ORDER_AUTOMORPHISM; the finite_algebra clause by   *)
(* FINITE_ALGEBRA_EPIMORPHIC_IMAGE along const o inverse s.                  *)

let HOPF_ORDER_TWIST = prove
 (`!r w (u:A->W) (M:V group) m O B s.
        O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O /\
        s IN group_carrier(galois_group(r,w) u) /\
        (!y. y IN O ==> s y IN O /\ inverse s y IN O) /\
        group_action (galois_group(r,w) u) (group_carrier M) m /\
        (!t. t IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m t)) /\
        hopf_order (subring_generated w O,w) I M m B
        ==> hopf_order (subring_generated w O,w) I M m
              (IMAGE (\f. RESTRICTION (group_carrier M)
                            (\x. s(f(m (inverse s) x))))
                     B)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [group_action] th)) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mhom") MP_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [hopf_order] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "B1") (CONJUNCTS_THEN2
   (LABEL_TAC "B2") (CONJUNCTS_THEN2 (LABEL_TAC "B3") (CONJUNCTS_THEN2
   (LABEL_TAC "B4") (CONJUNCTS_THEN2 (LABEL_TAC "B5") (CONJUNCTS_THEN2
   (LABEL_TAC "B6") (LABEL_TAC "B7"))))))) THEN
  SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated w O) = (O:W->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inverse(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. (s:W->W)(inverse s y) = y) /\ (!y. inverse s ((s:W->W) y) = y)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC PERMUTES_INVERSES THEN
    EXISTS_TAC `ring_carrier(w:W ring)` THEN
    ASM_SMT_TAC[GALOIS_GROUP_PERMUTES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(w,w) (s:W->W) /\ ring_homomorphism(w,w) (inverse s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g h x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
            h IN group_carrier(galois_group(r,w) u) /\
            x IN group_carrier M
            ==> (m:(W->W)->V->V) (g o h) x = m g (m h x)`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier M:V->bool`;
                   `m:(W->W)->V->V`; `g:W->W`; `h:W->W`; `x:V`]
      GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> (m:(W->W)->V->V) (inverse s) x IN group_carrier M /\
            m s x IN group_carrier M /\
            m s (m (inverse s) x) = x /\ m (inverse s) (m s x) = x`
  (LABEL_TAC "act") THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier M:V->bool`;
                   `m:(W->W)->V->V`; `s:W->W`; `x:V`]
      GROUP_ACTION_LINV) THEN
    MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier M:V->bool`;
                   `m:(W->W)->V->V`; `s:W->W`; `x:V`]
      GROUP_ACTION_RINV) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (M,M) ((m:(W->W)->V->V) (inverse s))`
  ASSUME_TAC THENL
   [USE_THEN "mhom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN B /\ x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated w (O:W->bool)`; `w:W ring`; `I:W->W`;
                   `M:V group`; `m:(W->W)->V->V`; `B:(V->W)->bool`;
                   `f:V->W`; `x:V`] HOPF_ORDER_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the twist is a ring homomorphism of the product ring *)
  SUBGOAL_THEN
   `ring_homomorphism
      (product_ring (group_carrier M) (\x:V. (w:W ring)),
       product_ring (group_carrier M) (\x:V. w))
      (\f:V->W. RESTRICTION (group_carrier M)
                  (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `(s:W->W) o (\f:V->W. f((m:(W->W)->V->V) (inverse s) x))` THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `w:W ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\x:V. (w:W ring)`; `group_carrier M:V->bool`;
                   `(m:(W->W)->V->V) (inverse s) x`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    USE_THEN "act" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x)))) B
    subring_of product_ring (group_carrier M) (\x:V. w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `product_ring (group_carrier M) (\x:V. (w:W ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN O
        ==> RESTRICTION (group_carrier M)
              (\x. (s:W->W)(RESTRICTION (group_carrier M) (\x:V. I a)
                              ((m:(W->W)->V->V) (inverse s) x))) =
            RESTRICTION (group_carrier M) (\x. I (s a))`
  (LABEL_TAC "const") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    USE_THEN "act" (fun th -> ASM_SIMP_TAC[th; RESTRICTION; I_THM]);
    ALL_TAC] THEN
  (* the finite_algebra clause, through the base map const o inverse s *)
  SUBGOAL_THEN
   `finite_algebra (subring_generated w O,subring_generated w O)
                   (inverse(s:W->W))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHISM THEN
    ASM_SIMP_TAC[ring_epimorphism; RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated
      (product_ring (group_carrier M) (\x:V. (w:W ring))) B) = B /\
    ring_carrier(subring_generated
      (product_ring (group_carrier M) (\x:V. w))
      (IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x)))) B)) =
    IMAGE (\f:V->W. RESTRICTION (group_carrier M)
             (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x)))) B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (subring_generated
         (product_ring (group_carrier M) (\x:V. (w:W ring))) B,
       subring_generated (product_ring (group_carrier M) (\x:V. w))
         (IMAGE (\f:V->W. RESTRICTION (group_carrier M)
                   (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x)))) B))
      (\f:V->W. RESTRICTION (group_carrier M)
                  (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; SUBSET_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* now the seven clauses *)
  REWRITE_TAC[hopf_order] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* constants *)
    X_GEN_TAC `a:W` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier M) (\x:V. I(inverse (s:W->W) (a:W)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[] THEN
      USE_THEN "const" (fun th -> ASM_SIMP_TAC[th]);
      USE_THEN "B2" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    (* finite *)
    MATCH_MP_TAC(INST_TYPE [`:V->W`,`:B`] FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
    MAP_EVERY EXISTS_TAC
     [`subring_generated (product_ring (group_carrier M) (\x:V. (w:W ring)))
                         (B:(V->W)->bool)`;
      `(\a. RESTRICTION (group_carrier M) (\x:V. I a)) o inverse(s:W->W)`;
      `\f:V->W. RESTRICTION (group_carrier M)
                  (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x)))`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ALGEBRA_TRANS THEN
      EXISTS_TAC `subring_generated w (O:W->bool)` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
      X_GEN_TAC `a:W` THEN DISCH_TAC THEN
      USE_THEN "const" (fun th -> ASM_SIMP_TAC[th]);
      ASM_REWRITE_TAC[ring_epimorphism]];
    (* equivariance *)
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    X_GEN_TAC `t:W->W` THEN DISCH_TAC THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(t:W->W) IN group_carrier(galois_group(subring_generated w O,w) I)` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        (let c = snd(strip_forall(concl th)) in
         is_imp c && is_eq(rand c) && rator(lhs(rand c)) = `t:W->W`))) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(inverse s o t o s:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
    ASSUME_TAC THENL
     [REPEAT(MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(inverse s o t o s:W->W) IN
      group_carrier(galois_group(subring_generated w O,w) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(inverse s o t o s:W->W) IN
        group_carrier(galois_group(r,w) (u:A->W))` THEN
      UNDISCH_TAC
       `(t:W->W) IN group_carrier(galois_group(subring_generated w O,w) I)` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; I_THM; o_THM] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(m:(W->W)->V->V) (inverse s) (m t x) =
      m (inverse s o t o s) (m (inverse s) x)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(m:(W->W)->V->V) (inverse (s:W->W) o (t:W->W)) x` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "mul" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(m:(W->W)->V->V) ((inverse s o t o s) o inverse s) x` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[];
        USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "act" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))) THEN
    SUBGOAL_THEN `(m:(W->W)->V->V) t x IN group_carrier M` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    USE_THEN "B4" (fun th ->
      MP_TAC(SPECL [`f:V->W`; `inverse s o t o s:W->W`;
                    `(m:(W->W)->V->V) (inverse s) x`] th)) THEN
    ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[o_THM];
    (* comultiplication *)
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    USE_THEN "B5" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f1:num->V->W`
      (X_CHOOSE_THEN `f2:num->V->W` (CONJUNCTS_THEN2 (LABEL_TAC "f12")
        (LABEL_TAC "fco"))))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\i. RESTRICTION (group_carrier M)
             (\x. (s:W->W)((f1:num->V->W) i
                     ((m:(W->W)->V->V) (inverse s) x)))`;
      `\i. RESTRICTION (group_carrier M)
             (\x. (s:W->W)((f2:num->V->W) i
                     ((m:(W->W)->V->V) (inverse s) x)))`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      USE_THEN "f12" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `i < (n:num)`))) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `(f1:num->V->W) i`; EXISTS_TAC `(f2:num->V->W) i`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    USE_THEN "act" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:V) IN group_carrier M`))) THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    REWRITE_TAC[MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_MUL
      (ASSUME `group_homomorphism (M,M) ((m:(W->W)->V->V) (inverse s))`))
       (CONJ (ASSUME `(x:V) IN group_carrier M`)
             (ASSUME `(y:V) IN group_carrier M`))] THEN
    USE_THEN "fco" (fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (ASSUME `(m:(W->W)->V->V) (inverse s) x IN group_carrier M`)
             (ASSUME `(m:(W->W)->V->V) (inverse s) y IN group_carrier M`))])
    THEN
    MP_TAC(ISPECL [`w:W ring`; `w:W ring`; `s:W->W`; `{i:num | i < n}`;
      `\i. (f1:num->V->W) i ((m:(W->W)->V->V) (inverse s) x)`;
      `\i. (f2:num->V->W) i ((m:(W->W)->V->V) (inverse s) y)`]
      RING_HOMOMORPHISM_SUM_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "f12" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `i < (n:num)`))) THEN
    ASM_SIMP_TAC[];
    (* antipode *)
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier M) (\x:V. (f:V->W)(group_inv M x))` THEN
    CONJ_TAC THENL
     [ALL_TAC; USE_THEN "B6" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:V` THEN
    DISCH_TAC THEN
    USE_THEN "act" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))) THEN
    SUBGOAL_THEN `group_inv M (x:V) IN group_carrier M` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ACCEPT_TAC(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV
      (ASSUME `group_homomorphism (M,M) ((m:(W->W)->V->V) (inverse s))`))
        (ASSUME `(x:V) IN group_carrier M`));
    (* separation *)
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sep"))) THEN
    USE_THEN "act" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:V) IN group_carrier M`))) THEN
    SUBGOAL_THEN `(m:(W->W)->V->V) (inverse s) x = m (inverse s) y`
    MP_TAC THENL
     [USE_THEN "B7" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
      REMOVE_THEN "sep" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(h:V->W) IN B`))) THEN
      ASM_SIMP_TAC[RESTRICTION] THEN
      DISCH_THEN(MP_TAC o AP_TERM `inverse(s:W->W)`) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `(m:(W->W)->V->V) s`) THEN
      ASM_REWRITE_TAC[]]]);;

(* Hence the greatest Hopf order D over O (HOPF_ORDER_GREATEST) is stable    *)
(* under every twist: s.D is a Hopf order, so s.D SUBSET D.                  *)

let HOPF_ORDER_GREATEST_TWIST = prove
 (`!r w (u:A->W) (M:V group) m O D.
        O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O /\
        (!s y. s IN group_carrier(galois_group(r,w) u) /\ y IN O
               ==> s y IN O) /\
        group_action (galois_group(r,w) u) (group_carrier M) m /\
        (!t. t IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m t)) /\
        hopf_order (subring_generated w O,w) I M m D /\
        (!B. hopf_order (subring_generated w O,w) I M m B ==> B SUBSET D)
        ==> !s f. s IN group_carrier(galois_group(r,w) u) /\ f IN D
                  ==> RESTRICTION (group_carrier M)
                        (\x. s(f(m (inverse s) x))) IN D`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "gr") THEN
  MAP_EVERY X_GEN_TAC [`s:W->W`; `f:V->W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\f:V->W. RESTRICTION (group_carrier M)
             (\x. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x)))) D SUBSET
    (D:(V->W)->bool)`
  MP_TAC THENL
   [USE_THEN "gr" MATCH_MP_TAC THEN MATCH_MP_TAC HOPF_ORDER_TWIST THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`] THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* Descent of a twist-stable Hopf order D over O (a PID with the descent     *)
(* clause, integral over r, Galois-stable) to r, by trace data: R a finite   *)
(* set of representatives in Gc = galois_group(r,w) u of the restrictions to *)
(* O, b a basis of O over u(r) with sum_j b_j s(d_j) = [s fixes O] for s IN  *)
(* R, th IN O of trace 1, traces of O in u(r). The Gc-equivariant elements   *)
(* of D form a Hopf order over r: with the trace T(f)(x) = sum_{s IN R}      *)
(* s(f(m(s^-1) x)), T maps D into them (local lemmas P1-P3), every f in D is *)
(* sum_j b_j T(d_j f) (P4), every equivariant f is T(th f) (P5), hence a     *)
(* combination of the T(b_i e_l) for a free basis e_l of D over O (P8, P9),  *)
(* and the comultiplication has coefficients Tr(th b_j b_l) in u(r) (P7A,    *)
(* P7B); HOPF_ORDER_GENERATORS.                                              *)

let HOPF_ORDER_TRACE_DESCENT = prove
 (`!r w (u:A->W) (M:V group) m O D R n (b:num->W) d th.
        field w /\ ring_homomorphism(r,w) u /\
        O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O /\
        PID(subring_generated w O) /\
        ring_monomorphism(subring_generated w O,w) I /\
        (!y. y IN ring_carrier w /\
             (!t. t IN group_carrier
                        (galois_group(subring_generated w O,w) I)
                  ==> t y = y)
             ==> ?a c. a IN ring_carrier(subring_generated w O) /\
                       c IN ring_carrier(subring_generated w O) /\
                       ~(c = ring_0(subring_generated w O)) /\
                       ring_mul w (I c) y = I a) /\
        (!y. y IN O ==> integral_element (r,w) u y) /\
        (!s y. s IN group_carrier(galois_group(r,w) u) /\ y IN O
               ==> s y IN O) /\
        FINITE(group_carrier M) /\
        group_action (galois_group(r,w) u) (group_carrier M) m /\
        (!s. s IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m s)) /\
        hopf_order (subring_generated w O,w) I M m D /\
        (!s f. s IN group_carrier(galois_group(r,w) u) /\ f IN D
               ==> RESTRICTION (group_carrier M)
                     (\x. s(f(m (inverse s) x))) IN D) /\
        FINITE R /\ R SUBSET group_carrier(galois_group(r,w) u) /\
        (!t. t IN group_carrier(galois_group(r,w) u)
             ==> ?!s. s IN R /\ !y. y IN O ==> t y = s y) /\
        (!i. i < n ==> b i IN O /\ d i IN O) /\
        (!y. y IN O
             ==> ?z. (!i. i < n ==> z i IN ring_carrier r) /\
                     y = ring_sum w {i | i < n}
                           (\i. ring_mul w (u(z i)) (b i))) /\
        (!s. s IN R
             ==> ring_sum w {j | j < n} (\j. ring_mul w (b j) (s(d j))) =
                 if !y. y IN O ==> s y = y then ring_1 w else ring_0 w) /\
        th IN O /\ ring_sum w R (\s. s th) = ring_1 w /\
        (!y. y IN O ==> ring_sum w R (\s. s y) IN IMAGE u (ring_carrier r))
        ==> hopf_order (r,w) u M m
              {f | f IN D /\
                   !s x. s IN group_carrier(galois_group(r,w) u) /\
                         x IN group_carrier M
                         ==> f(m s x) = s(f x)}`,
  let K2_LOCAL_P1 = prove
   (`!r w (u:A->W) (M:V group) m O D s s' f x.
          O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O /\
          group_action (galois_group(r,w) u) (group_carrier M) m /\
          hopf_order (subring_generated w O,w) I M m D /\
          s IN group_carrier(galois_group(r,w) u) /\
          s' IN group_carrier(galois_group(r,w) u) /\
          (!y. y IN O ==> s y = s' y) /\ f IN D /\ x IN group_carrier M
          ==> s'(f(m (inverse s') x)) = s(f(m (inverse s) x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    ABBREV_TAC `h = inverse(s:W->W) o (s':W->W)` THEN
    SUBGOAL_THEN
     `inverse(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W)) /\
      inverse(s':W->W) IN group_carrier(galois_group(r,w) u) /\
      (h:W->W) IN group_carrier(galois_group(r,w) u) /\
      inverse(h:W->W) IN group_carrier(galois_group(r,w) u)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE; GALOIS_GROUP_COMPOSE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y. (s:W->W)(inverse s y) = y) /\ (!y. inverse s ((s:W->W) y) = y)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC PERMUTES_INVERSES THEN
      EXISTS_TAC `ring_carrier(w:W ring)` THEN
      ASM_MESON_TAC[GALOIS_GROUP_PERMUTES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:W->W) IN group_carrier(galois_group(subring_generated w O,w) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(h:W->W) IN group_carrier(galois_group(r,w) (u:A->W))` THEN
      REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN STRIP_TAC THEN
      X_GEN_TAC `y:W` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
      REWRITE_TAC[o_THM] THEN
      SUBGOAL_THEN `(s':W->W) y = s y` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y. (s':W->W) y = s((h:W->W) y)` (fun th -> REWRITE_TAC[th])
    THENL [EXPAND_TAC "h" THEN ASM_REWRITE_TAC[o_THM]; ALL_TAC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(m:(W->W)->V->V) (inverse s') x = m (inverse h) (m (inverse s) x)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier M:V->bool`;
                     `m:(W->W)->V->V`; `inverse(h:W->W)`; `inverse(s:W->W)`;
                     `x:V`] GROUP_ACTION_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
      DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(s':W->W) = s o (h:W->W)` SUBST1_TAC THENL
       [EXPAND_TAC "h" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `s:W->W`; `h:W->W`]
        GROUP_INV_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP));
                      CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(m:(W->W)->V->V) (inverse s) x IN group_carrier M /\
      m (inverse h) (m (inverse s) x) IN group_carrier M`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated w (O:W->bool)`; `w:W ring`; `I:W->W`;
                   `M:V group`; `m:(W->W)->V->V`; `D:(V->W)->bool`; `f:V->W`;
                   `h:W->W`; `(m:(W->W)->V->V) (inverse h) (m (inverse s) x)`]
      HOPF_ORDER_EQUIVARIANT) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier M:V->bool`;
                   `m:(W->W)->V->V`; `h:W->W`;
                   `(m:(W->W)->V->V) (inverse s) x`] GROUP_ACTION_RINV) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM)) in
  let K2_LOCAL_P3 = prove
   (`!r w (u:A->W) (M:V group) m O D R f g x.
          O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O /\
          (!s y. s IN group_carrier(galois_group(r,w) u) /\ y IN O
                 ==> s y IN O) /\
          group_action (galois_group(r,w) u) (group_carrier M) m /\
          hopf_order (subring_generated w O,w) I M m D /\
          FINITE R /\ R SUBSET group_carrier(galois_group(r,w) u) /\
          (!t. t IN group_carrier(galois_group(r,w) u)
               ==> ?!s. s IN R /\ !y. y IN O ==> t y = s y) /\
          f IN D /\ g IN group_carrier(galois_group(r,w) u) /\
          x IN group_carrier M
          ==> ring_sum w R (\s. s(f(m (inverse s) (m g x)))) =
              g(ring_sum w R (\s. s(f(m (inverse s) x))))`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    REWRITE_TAC[FORALL_AND_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `rep:(W->W)->W->W` (LABEL_TAC "rep"))
        (LABEL_TAC "uni")) THEN
    SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN R ==> (s:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `inverse(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W)) /\
      ring_homomorphism(w,w) (g:W->W)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!y. (g:W->W)(inverse g y) = y) /\ (!y. inverse g ((g:W->W) y) = y)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC PERMUTES_INVERSES THEN
      EXISTS_TAC `ring_carrier(w:W ring)` THEN
      ASM_SMT_TAC[GALOIS_GROUP_PERMUTES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s t y. s IN group_carrier(galois_group(r,w) (u:A->W)) /\
              t IN group_carrier(galois_group(r,w) u) /\
              y IN group_carrier M
              ==> (m:(W->W)->V->V) t y IN group_carrier M /\
                  (s:W->W)((f:V->W)(m t y)) IN ring_carrier w`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(m:(W->W)->V->V) t y IN group_carrier M` ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[]] THEN
      MP_TAC(ISPECL [`subring_generated w (O:W->bool)`; `w:W ring`; `I:W->W`;
                     `M:V group`; `m:(W->W)->V->V`; `D:(V->W)->bool`;
                     `f:V->W`;
                       `(m:(W->W)->V->V) t y`] HOPF_ORDER_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
      ALL_TAC] THEN
    (* push g inside the sum *)
    W(MP_TAC o PART_MATCH (lhand o rand)
       (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(w,w) (g:W->W)`)) o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`s:W->W`; `inverse(s:W->W)`; `x:V`] o
        check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
        can (find_term ((=) `f:V->W`)) (concl th))) THEN
      ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\s:W->W. (rep:(W->W)->W->W)(g o s)` THEN
    EXISTS_TAC `\s:W->W. (rep:(W->W)->W->W)(inverse g o s)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!t. t IN group_carrier(galois_group(r,w) (u:A->W))
          ==> (rep:(W->W)->W->W) t IN R /\
              !y. y IN O ==> t y = rep t y`
    (LABEL_TAC "rep'") THENL
     [USE_THEN "rep" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
    SUBGOAL_THEN
     `!t s. t IN group_carrier(galois_group(r,w) (u:A->W)) /\ s IN R /\
            (!y. y IN O ==> t y = s y)
            ==> (rep:(W->W)->W->W) t = s`
    (LABEL_TAC "uni'") THENL
     [REPEAT STRIP_TAC THEN
      REMOVE_THEN "uni" (MP_TAC o SPEC `t:W->W`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "rep" (fun th -> ASM_SMT_TAC[th]);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W)) /\
        (inverse (g:W->W) o (s:W->W)) IN group_carrier(galois_group(r,w) u)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "rep'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
        `(inverse (g:W->W) o (s:W->W)) IN
         group_carrier(galois_group(r,w) (u:A->W))`))) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "uni'" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `y:W` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=)
          `(rep:(W->W)->W->W)(inverse (g:W->W) o (s:W->W))`)) (concl th))) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W)) /\
      ((g:W->W) o (s:W->W)) IN group_carrier(galois_group(r,w) u)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "rep'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
      `((g:W->W) o (s:W->W)) IN group_carrier(galois_group(r,w) (u:A->W))`)))
    THEN
    SUBGOAL_THEN
     `(rep:(W->W)->W->W)((g:W->W) o (s:W->W)) IN
      group_carrier(galois_group(r,w) (u:A->W))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "uni'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `y:W` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=)
          `(rep:(W->W)->W->W)((g:W->W) o (s:W->W))`)) (concl th))) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the summands agree *)
    SUBGOAL_THEN `(m:(W->W)->V->V) g x IN group_carrier M` ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `O:W->bool`; `D:(V->W)->bool`;
                   `(g:W->W) o (s:W->W)`;
                   `(rep:(W->W)->W->W)((g:W->W) o (s:W->W))`; `f:V->W`;
                   `(m:(W->W)->V->V) g x`] K2_LOCAL_P1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `inverse((g:W->W) o (s:W->W)) = inverse s o inverse g`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `g:W->W`; `s:W->W`]
        GROUP_INV_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP));
                      CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier M:V->bool`;
                   `m:(W->W)->V->V`; `inverse(s:W->W)`; `inverse(g:W->W)`;
                   `(m:(W->W)->V->V) g x`] GROUP_ACTION_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier M:V->bool`;
                   `m:(W->W)->V->V`; `g:W->W`; `x:V`] GROUP_ACTION_LINV) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))]) in
  let K2_LOCAL_P5 = prove
   (`!r w (u:A->W) (M:V group) m O (R:(W->W)->bool) th (f:V->W) x.
          O subring_of w /\
          group_action (galois_group(r,w) u) (group_carrier M) m /\
          FINITE R /\ R SUBSET group_carrier(galois_group(r,w) u) /\
          th IN O /\ ring_sum w R (\s. s th) = ring_1 w /\
          (!x. x IN group_carrier M ==> f x IN ring_carrier w) /\
          (!s x. s IN group_carrier(galois_group(r,w) u) /\
                 x IN group_carrier M
                 ==> f(m s x) = s(f x)) /\
          x IN group_carrier M
          ==> ring_sum w R (\s. s(ring_mul w th (f(m (inverse s) x)))) = f x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(th:W) IN ring_carrier w` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_sum w R (\s:W->W. ring_mul w (s th) ((f:V->W) x))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W)) /\
        inverse s IN group_carrier(galois_group(r,w) u)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN ASM SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(m:(W->W)->V->V) (inverse s) x IN group_carrier M`
      ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM
          (ASSUME `(s:W->W) IN
                   group_carrier(galois_group(r,w) (u:A->W))`))) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM((fun th ->
        REWRITE_TAC[MATCH_MP th (CONJ
          (ASSUME `inverse(s:W->W) IN
                   group_carrier(galois_group(r,w) (u:A->W))`)
          (ASSUME `(x:V) IN group_carrier M`))]) o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 2 &&
          can (find_term ((=) `f:V->W`)) (concl th) &&
          can (find_term ((=) `m:(W->W)->V->V`)) (concl th))) THEN
      MATCH_ACCEPT_TAC(CONJUNCT1(MATCH_MP PERMUTES_INVERSES
        (MATCH_MP GALOIS_GROUP_PERMUTES
          (ASSUME `(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`))));
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`u:A->W`; `r:A ring`] THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID]) in
  let K2_LOCAL_P4 = prove
   (`!r w (u:A->W) (M:V group) m O D (R:(W->W)->bool) n (b:num->W) d f x.
          O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O /\
          group_action (galois_group(r,w) u) (group_carrier M) m /\
          hopf_order (subring_generated w O,w) I M m D /\
          FINITE R /\ R SUBSET group_carrier(galois_group(r,w) u) /\
          (!t. t IN group_carrier(galois_group(r,w) u)
               ==> ?!s. s IN R /\ !y. y IN O ==> t y = s y) /\
          (!i. i < n ==> b i IN O /\ d i IN O) /\
          (!s. s IN R
               ==> ring_sum w {j | j < n} (\j. ring_mul w (b j) (s(d j))) =
                   if !y. y IN O ==> s y = y then ring_1 w else ring_0 w) /\
          f IN D /\ x IN group_carrier M
          ==> ring_sum w {j | j < n}
                (\j. ring_mul w (b j)
                       (ring_sum w R
                          (\s. s(ring_mul w (d j) (f(m (inverse s) x)))))) =
              f x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. s IN R
          ==> (s:W->W) IN group_carrier(galois_group(r,w) (u:A->W)) /\
              ring_homomorphism(w,w) s /\
              (!y. y IN ring_carrier w ==> s y IN ring_carrier w) /\
              (m:(W->W)->V->V) (inverse s) x IN group_carrier M /\
              (f:V->W)(m (inverse s) x) IN ring_carrier w`
    (LABEL_TAC "Rs") THENL
     [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(m:(W->W)->V->V) (inverse s) x IN group_carrier M`
      ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN
        ASM_SMT_TAC[GALOIS_GROUP_INVERSE];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
        ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
        MP_TAC(ISPECL [`subring_generated w (O:W->bool)`; `w:W ring`; `I:W->W`;
                       `M:V group`; `m:(W->W)->V->V`; `D:(V->W)->bool`;
                       `f:V->W`; `(m:(W->W)->V->V) (inverse s) x`]
          HOPF_ORDER_IN_CARRIER) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < n ==> (b:num->W) j IN ring_carrier w /\
      (d:num->W) j IN ring_carrier w`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s j. s IN R /\ j < n
            ==> (s:W->W)((d:num->W) j) IN ring_carrier w /\
                s((f:V->W)((m:(W->W)->V->V) (inverse s) x)) IN ring_carrier w`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "Rs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:W->W) IN R`))) THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s j. s IN R /\ j < n
            ==> ring_mul w ((b:num->W) j)
                  (ring_mul w ((s:W->W)((d:num->W) j))
                     (s((f:V->W)((m:(W->W)->V->V) (inverse s) x)))) IN
                ring_carrier w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    (* rewrite the inner summand *)
    TRANS_TAC EQ_TRANS
     `ring_sum w {j | j < n}
        (\j. ring_sum w R
               (\s:W->W. ring_mul w ((b:num->W) j)
                   (ring_mul w (s((d:num->W) j))
                      (s((f:V->W)((m:(W->W)->V->V) (inverse s) x))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_TERM_TAC THEN
      USE_THEN "Rs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:W->W) IN R`))) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w,w) (s:W->W)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    (* the element s1 of R fixing O *)
    SUBGOAL_THEN `(I:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `galois_group(r,w) (u:A->W)` GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP
      (ASSUME `(I:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`) o
      check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_comb t && is_const(rator t) &&
        fst(dest_const(rator t)) = "?!")) (concl th))) THEN
    REWRITE_TAC[I_THM; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s1:W->W` STRIP_ASSUME_TAC)
      (LABEL_TAC "u1")) THEN
    SUBGOAL_THEN
     `!s. s IN R ==> ((!y. y IN O ==> (s:W->W) y = y) <=> s = s1)`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "u1" MATCH_MP_TAC THEN ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w R
        (\s:W->W. if s = s1 then s((f:V->W)((m:(W->W)->V->V) (inverse s) x))
                 else ring_0 w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul w (ring_sum w {j | j < n}
                     (\j. ring_mul w ((b:num->W) j) ((s:W->W)((d:num->W) j))))
                    (s((f:V->W)((m:(W->W)->V->V) (inverse s) x)))` THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b c:A. ring_mul r a (ring_mul r b c) =
                      ring_mul r (ring_mul r a b) c`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM((fun th ->
                     REWRITE_TAC[MATCH_MP th (ASSUME `(s:W->W) IN R`)])
        o check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t && fst(dest_const t) = "COND"))
            (concl th) &&
          can (find_term ((=) `b:num->W`)) (concl th))) THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `O:W->bool`; `D:(V->W)->bool`;
                   `I:W->W`; `s1:W->W`; `f:V->W`; `x:V`] K2_LOCAL_P1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM] THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[I_THM] THEN
    SUBGOAL_THEN `inverse(I:W->W) = I` SUBST1_TAC THENL
     [MATCH_MP_TAC INVERSE_UNIQUE_o THEN REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_action] o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_action"
        with Failure _ -> false)) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  let K2_LOCAL_P7A = prove
   (`!r w (u:A->W) (M:V group) m (h:V->W) nn n (b:num->W)
      (A:num->num->V->W) (B:num->num->V->W) f1 f2 s x y.
          group_action (galois_group(r,w) u) (group_carrier M) m /\
          (!g. g IN group_carrier(galois_group(r,w) u)
               ==> group_homomorphism (M,M) (m g)) /\
          s IN group_carrier(galois_group(r,w) u) /\
          (!j. j < n ==> b j IN ring_carrier w) /\
          (!g z. g IN group_carrier(galois_group(r,w) u) /\
                 z IN group_carrier M
                 ==> h(m g z) = g(h z)) /\
          (!z z'. z IN group_carrier M /\ z' IN group_carrier M
                  ==> h(group_mul M z z') =
                      ring_sum w {k | k < nn}
                        (\k. ring_mul w (f1 k z) (f2 k z'))) /\
          (!k z. k < nn /\ z IN group_carrier M
                 ==> f1 k z = ring_sum w {j | j < n}
                                (\j. ring_mul w (b j) (A k j z)) /\
                     f2 k z = ring_sum w {j | j < n}
                                (\j. ring_mul w (b j) (B k j z))) /\
          (!k j g z. k < nn /\ j < n /\
                     g IN group_carrier(galois_group(r,w) u) /\
                     z IN group_carrier M
                     ==> A k j (m g z) = g(A k j z) /\
                         B k j (m g z) = g(B k j z)) /\
          (!k j z. k < nn /\ j < n /\ z IN group_carrier M
                   ==> A k j z IN ring_carrier w /\
                     B k j z IN ring_carrier w) /\
          x IN group_carrier M /\ y IN group_carrier M
          ==> h(group_mul M x y) =
              ring_sum w {k | k < nn}
               (\k. ring_sum w {j | j < n}
                 (\j. ring_sum w {l | l < n}
                   (\l. ring_mul w (s(ring_mul w (b j) (b l)))
                          (ring_mul w (A k j x) (B k l y)))))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mh")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "heq") (CONJUNCTS_THEN2 (LABEL_TAC "hco")
     (CONJUNCTS_THEN2 (LABEL_TAC "exp") (CONJUNCTS_THEN2 (LABEL_TAC "ABeq")
     (CONJUNCTS_THEN2 (LABEL_TAC "ABin") STRIP_ASSUME_TAC))))))))) THEN
    SUBGOAL_THEN
     `(inverse(s:W->W)) IN group_carrier(galois_group(r,w) (u:A->W)) /\
      (!v. (s:W->W)((inverse s) v) = v) /\ ring_homomorphism(w,w) (s:W->W)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE] THEN
      CONJ_TAC THENL
       [MP_TAC(MATCH_MP PERMUTES_INVERSES (MATCH_MP GALOIS_GROUP_PERMUTES
          (ASSUME `(s:W->W) IN
                   group_carrier(galois_group(r,w) (u:A->W))`))) THEN
        SIMP_TAC[];
        ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(m:(W->W)->V->V) (inverse s) x IN group_carrier M /\
      m (inverse s) y IN group_carrier M /\
      m (inverse s) (group_mul M x y) = group_mul M (m (inverse s) x)
        (m (inverse s) y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[group_action]) THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL
        (MATCH_MP (ASSUME `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
                               ==> group_homomorphism (M,M)
                                 ((m:(W->W)->V->V) g)`)
                  (ASSUME `(inverse(s:W->W)) IN
                           group_carrier(galois_group(r,w) (u:A->W))`)))
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* h(xy) = s(h(m (inverse s) (xy))) *)
    TRANS_TAC EQ_TRANS
     `(s:W->W)((h:V->W)((m:(W->W)->V->V) (inverse s) (group_mul M x y)))` THEN
    CONJ_TAC THENL
     [USE_THEN "heq" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `(inverse(s:W->W)) IN
                 group_carrier(galois_group(r,w) (u:A->W))`)
        (MATCH_MP GROUP_MUL (CONJ (ASSUME `(x:V) IN group_carrier M`)
                                  (ASSUME `(y:V) IN group_carrier M`))))]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hco" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(m:(W->W)->V->V) (inverse s) x IN group_carrier M`)
      (ASSUME `(m:(W->W)->V->V) (inverse s) y IN group_carrier M`))]) THEN
    (* expand f1, f2 at the moved points and pull (inverse s) out of A, B *)
    SUBGOAL_THEN
     `!k. k < nn
          ==> ring_mul w ((f1:num->V->W) k ((m:(W->W)->V->V) (inverse s) x))
                         ((f2:num->V->W) k (m (inverse s) y)) =
              ring_sum w {j | j < n}
               (\j. ring_sum w {l | l < n}
                 (\l. ring_mul w
                       (ring_mul w ((b:num->W) j)
                          ((inverse(s:W->W))((A:num->num->V->W) k j x)))
                       (ring_mul w (b l)
                          ((inverse s)((B:num->num->V->W) k l y)))))`
    (LABEL_TAC "kk") THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "exp" (fun th ->
        REWRITE_TAC[CONJUNCT1(MATCH_MP th (CONJ (ASSUME `k < (nn:num)`)
          (ASSUME `(m:(W->W)->V->V) (inverse s) x IN group_carrier M`)));
                    CONJUNCT2(MATCH_MP th (CONJ (ASSUME `k < (nn:num)`)
          (ASSUME `(m:(W->W)->V->V) (inverse s) y IN group_carrier M`)))]) THEN
      SUBGOAL_THEN
       `!j. j < n
            ==> (A:num->num->V->W) k j ((m:(W->W)->V->V) (inverse s) x) =
              (inverse s)(A k j x) /\
                (B:num->num->V->W) k j (m (inverse s) y) =
                  (inverse s)(B k j y) /\
                (inverse s)(A k j x) IN ring_carrier w /\
                  (inverse s)(B k j y) IN ring_carrier w`
      ASSUME_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        USE_THEN "ABeq" (fun th ->
          REWRITE_TAC[CONJUNCT1(MATCH_MP th (CONJ (ASSUME `k < (nn:num)`)
            (CONJ (ASSUME `j < (n:num)`) (CONJ
              (ASSUME `(inverse(s:W->W)) IN
                       group_carrier(galois_group(r,w) (u:A->W))`)
              (ASSUME `(x:V) IN group_carrier M`)))));
                      CONJUNCT2(MATCH_MP th (CONJ (ASSUME `k < (nn:num)`)
            (CONJ (ASSUME `j < (n:num)`) (CONJ
              (ASSUME `(inverse(s:W->W)) IN
                       group_carrier(galois_group(r,w) (u:A->W))`)
              (ASSUME `(y:V) IN group_carrier M`)))))]) THEN
        CONJ_TAC THEN MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`u:A->W`; `r:A ring`] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul w
          (ring_sum w {j | j < n}
            (\j. ring_mul w ((b:num->W) j)
             ((inverse(s:W->W))((A:num->num->V->W) k j x))))
          (ring_sum w {j | j < n}
            (\j. ring_mul w (b j)
             ((inverse s)((B:num->num->V->W) k j y))))` THEN
      CONJ_TAC THENL
       [BINOP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_MUL_SUMS THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(s:W->W)(ring_sum w {k | k < nn}
        (\k. ring_sum w {j | j < n}
               (\j. ring_sum w {l | l < n}
                 (\l. ring_mul w
                       (ring_mul w ((b:num->W) j)
                          ((inverse(s:W->W))((A:num->num->V->W) k j x)))
                       (ring_mul w (b l)
                          ((inverse s)((B:num->num->V->W) k l y)))))))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "kk" (fun th -> SIMP_TAC[th]);
      ALL_TAC] THEN
    (* push s through the three sums *)
    SUBGOAL_THEN
     `!k j l. k < nn /\ j < n /\ l < n
              ==> ring_mul w (ring_mul w ((b:num->W) j)
                                ((inverse(s:W->W))((A:num->num->V->W) k j x)))
                             (ring_mul w (b l)
                              ((inverse s)((B:num->num->V->W) k l y)))
                  IN ring_carrier w /\
                  (s:W->W)(ring_mul w (ring_mul w (b j) ((inverse s)(A k j x)))
                                    (ring_mul w (b l) ((inverse s)(B k l y)))) =
                  ring_mul w (s(ring_mul w (b j) (b l)))
                             (ring_mul w (A k j x) (B k l y))`
    (LABEL_TAC "term") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(A:num->num->V->W) k j x IN ring_carrier w /\
        (B:num->num->V->W) k l y IN ring_carrier w /\
        (inverse(s:W->W))(A k j x) IN ring_carrier w /\
          (inverse s)(B k l y) IN ring_carrier w /\
        (b:num->W) j IN ring_carrier w /\ b l IN ring_carrier w`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER
        THEN MAP_EVERY EXISTS_TAC [`u:A->W`; `r:A ring`] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w,w) (s:W->W)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b c d:A. ring_mul r (ring_mul r a c) (ring_mul r b d) =
                      ring_mul r (ring_mul r a b) (ring_mul r c d)`) THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER
      THEN MAP_EVERY EXISTS_TAC [`u:A->W`; `r:A ring`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    (fun hs ->
      W(MP_TAC o PART_MATCH (lhand o rand) hs o lhand o snd) THEN
      ANTS_TAC THENL [REWRITE_TAC[FINITE_NUMSEG_LT; RING_SUM];
                      DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) hs o lhand o snd) THEN
      ANTS_TAC THENL [REWRITE_TAC[FINITE_NUMSEG_LT; RING_SUM];
                      DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) hs o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `l:num` THEN DISCH_TAC THEN
        USE_THEN "term" (fun th -> ASM_SIMP_TAC[th]);
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "term" (fun th -> ASM_SIMP_TAC[th]))
    (SPEC_ALL(MATCH_MP RING_HOMOMORPHISM_SUM
      (ASSUME `ring_homomorphism(w,w) (s:W->W)`)))) in
  let K2_LOCAL_P7B = prove
   (`!r w (u:A->W) (M:V group) m (R:(W->W)->bool) (h:V->W) nn n (b:num->W)
      (A:num->num->V->W) (B:num->num->V->W) f1 f2 th x y.
          group_action (galois_group(r,w) u) (group_carrier M) m /\
          (!g. g IN group_carrier(galois_group(r,w) u)
               ==> group_homomorphism (M,M) (m g)) /\
          FINITE R /\ R SUBSET group_carrier(galois_group(r,w) u) /\
          th IN ring_carrier w /\ ring_sum w R (\s. s th) = ring_1 w /\
          (!j. j < n ==> b j IN ring_carrier w) /\
          (!g z. g IN group_carrier(galois_group(r,w) u) /\
                 z IN group_carrier M
                 ==> h(m g z) = g(h z)) /\
          (!z. z IN group_carrier M ==> h z IN ring_carrier w) /\
          (!z z'. z IN group_carrier M /\ z' IN group_carrier M
                  ==> h(group_mul M z z') =
                      ring_sum w {k | k < nn}
                        (\k. ring_mul w (f1 k z) (f2 k z'))) /\
          (!k z. k < nn /\ z IN group_carrier M
                 ==> f1 k z = ring_sum w {j | j < n}
                                (\j. ring_mul w (b j) (A k j z)) /\
                     f2 k z = ring_sum w {j | j < n}
                                (\j. ring_mul w (b j) (B k j z))) /\
          (!k j g z. k < nn /\ j < n /\
                     g IN group_carrier(galois_group(r,w) u) /\
                     z IN group_carrier M
                     ==> A k j (m g z) = g(A k j z) /\
                         B k j (m g z) = g(B k j z)) /\
          (!k j z. k < nn /\ j < n /\ z IN group_carrier M
                   ==> A k j z IN ring_carrier w /\
                     B k j z IN ring_carrier w) /\
          x IN group_carrier M /\ y IN group_carrier M
          ==> h(group_mul M x y) =
              ring_sum w {k | k < nn}
               (\k. ring_sum w {j | j < n}
                 (\j. ring_sum w {l | l < n}
                   (\l. ring_mul w
                          (ring_sum w R
                             (\s. s(ring_mul w th (ring_mul w (b j) (b l)))))
                          (ring_mul w (A k j x) (B k l y)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!s. s IN R
          ==> (s:W->W) IN group_carrier(galois_group(r,w) (u:A->W)) /\
              ring_homomorphism(w,w) s /\
              (!v. v IN ring_carrier w ==> s v IN ring_carrier w)`
    (LABEL_TAC "Rs") THENL
     [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_IN_CARRIER];
      ALL_TAC] THEN
    ABBREV_TAC
     `X = \(s:W->W) k j l.
            ring_mul w (ring_mul w (s th) (s(ring_mul w ((b:num->W) j) (b l))))
                       (ring_mul w ((A:num->num->V->W) k j x)
                                   ((B:num->num->V->W) k l y))` THEN
    SUBGOAL_THEN
     `!s k j l. s IN R /\ k < nn /\ j < n /\ l < n
                ==> (X:(W->W)->num->num->num->W) s k j l IN ring_carrier w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "X" THEN
      USE_THEN "Rs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:W->W) IN R`))) THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    (* RHS = sum_s sum_k sum_j sum_l X s k j l *)
    TRANS_TAC EQ_TRANS
     `ring_sum w R
       (\s:W->W. ring_sum w {k | k < nn}
         (\k. ring_sum w {j | j < n}
           (\j. ring_sum w {l | l < n}
             (\l. (X:(W->W)->num->num->num->W) s k j l))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      EXPAND_TAC "X" THEN REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
        USE_THEN "Rs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:W->W) IN R`))) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "Rs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:W->W) IN R`))) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w,w) (s:W->W)`)) THEN
      DISCH_THEN(fun hm -> ASM_SIMP_TAC[hm; RING_MUL])] THEN
    (* LHS: h(xy) = sum_s s(th) h(xy) = sum_s s(th) (P7A) *)
    TRANS_TAC EQ_TRANS
     `ring_sum w R
       (\s:W->W. ring_mul w (s th) ((h:V->W)(group_mul M x y)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_RMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
        USE_THEN "Rs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `(s:W->W) IN R`))) THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LID; GROUP_MUL; RING_SUM];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "Rs" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(s:W->W) IN R`))) THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `h:V->W`; `nn:num`; `n:num`; `b:num->W`;
                   `A:num->num->V->W`; `B:num->num->V->W`;
                   `f1:num->V->W`; `f2:num->V->W`; `s:W->W`; `x:V`; `y:V`]
      K2_LOCAL_P7A) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    (* s(th) * sum_kjl = sum_kjl X *)
    SUBGOAL_THEN `(s:W->W) th IN ring_carrier w` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_SUM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN EXPAND_TAC "X" THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c:A. ring_mul r a (ring_mul r b c) =
                  ring_mul r (ring_mul r a b) c`) THEN
    ASM_SIMP_TAC[RING_MUL]) in
  let K2_LOCAL_P2 = prove
   (`!r w (u:A->W) (M:V group) m O D (R:(W->W)->bool) f.
          hopf_order (subring_generated w O,w) I M m D /\
          (!s f. s IN group_carrier(galois_group(r,w) u) /\ f IN D
                 ==> RESTRICTION (group_carrier M)
                       (\x. s(f(m (inverse s) x))) IN D) /\
          FINITE R /\ R SUBSET group_carrier(galois_group(r,w) u) /\ f IN D
          ==> RESTRICTION (group_carrier M)
                (\x. ring_sum w R (\s. s(f(m (inverse s) x)))) IN D`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [hopf_order]) THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier M)
        (\x. ring_sum w R
         (\s. (s:W->W)((f:V->W)((m:(W->W)->V->V) (inverse s) x)))) =
      ring_sum (product_ring (group_carrier M) (\x:V. w)) R
        (\s. RESTRICTION (group_carrier M) (\x. s(f(m (inverse s) x))))`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_RING o
        rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
        MATCH_MP_TAC(SET_RULE
         `!x s t. (x:V->W) IN s /\ s SUBSET t ==> x IN t`) THEN
        EXISTS_TAC `D:(V->W)->bool` THEN CONJ_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
          ASM_SMT_TAC[subring_of]];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM SET_TAC[]) in
  let K2_LOCAL_P8 = prove
   (`!r w (u:A->W) (M:V group) m O D (R:(W->W)->bool) n (b:num->W) th NN
      (e:num->V->W) f.
          O subring_of w /\ IMAGE u (ring_carrier r) SUBSET O /\
          group_action (galois_group(r,w) u) (group_carrier M) m /\
          hopf_order (subring_generated w O,w) I M m D /\
          FINITE R /\ R SUBSET group_carrier(galois_group(r,w) u) /\
          (!i. i < n ==> b i IN O) /\
          (!y. y IN O
               ==> ?z. (!i. i < n ==> z i IN ring_carrier r) /\
                       y = ring_sum w {i | i < n}
                             (\i. ring_mul w (u(z i)) (b i))) /\
          th IN O /\ ring_sum w R (\s. s th) = ring_1 w /\
          (!l. l < NN ==> e l IN D) /\
          (!g. g IN D
               ==> ?c. (!l. l < NN
                            ==> c l IN ring_carrier(subring_generated w O)) /\
                       !x. x IN group_carrier M
                           ==> g x = ring_sum w {l | l < NN}
                                       (\l. ring_mul w (I(c l)) (e l x))) /\
          f IN D /\
          (!s x. s IN group_carrier(galois_group(r,w) u) /\
                 x IN group_carrier M
                 ==> f(m s x) = s(f x))
          ==> ?z. (!l i. l < NN /\ i < n ==> z l i IN ring_carrier r) /\
                  !x. x IN group_carrier M
                      ==> f x =
                          ring_sum w {l | l < NN}
                            (\l. ring_sum w {i | i < n}
                              (\i. ring_mul w (u(z l i))
                                     (ring_sum w R
                                       (\s. s(ring_mul w (b i)
                                               (e l (m (inverse s) x)))))))`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "hO hu hact hD hR hRs hb span hth htr he eexp hf hfeq" THEN
    SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated w O) = (O:W->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!b. b IN ring_carrier r ==> (u:A->W) b IN ring_carrier w) /\
      (!s y. s IN R /\ y IN ring_carrier r ==> (s:W->W)(u y) = u y) /\
      (!s. s IN R ==> ring_homomorphism(w,w) (s:W->W)) /\
      (!s x. s IN R /\ x IN group_carrier M
             ==> (m:(W->W)->V->V) (inverse s) x IN group_carrier M)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        ASM_SMT_TAC[SUBSET; GALOIS_GROUP_FIXES];
        ASM_SMT_TAC[SUBSET; GALOIS_GROUP_RING_HOMOMORPHISM];
        REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_action]) THEN
        ASM_SMT_TAC[SUBSET; GALOIS_GROUP_INVERSE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!g x. g IN D /\ x IN group_carrier M
             ==> (g:V->W) x IN ring_carrier w) /\
      (!i. i < n ==> (b:num->W) i IN ring_carrier w)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER];
        ASM_SMT_TAC[SUBSET]];
      ALL_TAC] THEN
    (* th f IN D and its expansion *)
    SUBGOAL_THEN
     `RESTRICTION (group_carrier M) (\x. ring_mul w (th:W) ((f:V->W) x))
      IN D`
    ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_order] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "hopf_order" with Failure _ -> false)) THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M)
          (\x. ring_mul w (th:W) ((f:V->W) x)) =
        ring_mul (product_ring (group_carrier M) (\x. w))
          (RESTRICTION (group_carrier M) (\x. I th)) f`
      SUBST1_TAC THENL
       [REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
        SIMP_TAC[RESTRICTION; I_THM];
        ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [subring_of] o check (fun th ->
          try fst(dest_const(fst(strip_comb(rator(concl th))))) =
              "subring_of" with Failure _ -> false)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "eexp" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `RESTRICTION (group_carrier M) (\x. ring_mul w (th:W) ((f:V->W) x))
      IN D`)))
    THEN ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->W` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "cexp"))) THEN
    SUBGOAL_THEN
     `!l. l < NN
          ==> ?zl. (!i. i < n ==> (zl:num->A) i IN ring_carrier r) /\
                   (c:num->W) l = ring_sum w {i | i < n}
                                    (\i. ring_mul w (u(zl i)) (b i))`
    MP_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN USE_THEN "span" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:num->num->A` (LABEL_TAC "zc") o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    EXISTS_TAC `z:num->num->A` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    (* pointwise identity for each s IN R *)
    SUBGOAL_THEN
     `!s. s IN R
          ==> (s:W->W)(ring_mul w th
                        ((f:V->W)((m:(W->W)->V->V) (inverse s) x))) =
              ring_sum w {l | l < NN}
                (\l. ring_sum w {i | i < n}
                  (\i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                         (s(ring_mul w ((b:num->W) i)
                             ((e:num->V->W) l (m (inverse s) x))))))`
    (LABEL_TAC "pt") THENL
     [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(m:(W->W)->V->V) (inverse s) x IN group_carrier M` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul w (th:W) ((f:V->W)((m:(W->W)->V->V) (inverse s) x)) =
        ring_sum w {l | l < NN}
          (\l. ring_sum w {i | i < n}
            (\i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                   (ring_mul w ((b:num->W) i)
                      ((e:num->V->W) l (m (inverse s) x)))))`
      SUBST1_TAC THENL
       [USE_THEN "cexp" (fun th -> MP_TAC(MATCH_MP th (ASSUME
          `(m:(W->W)->V->V) (inverse s) x IN group_carrier M`))) THEN
        REWRITE_TAC[RESTRICTION; ASSUME
          `(m:(W->W)->V->V) (inverse s) x IN group_carrier M`] THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `l:num` THEN DISCH_TAC THEN
        USE_THEN "zc" (fun th -> MP_TAC(MATCH_MP th
          (ASSUME `l < (NN:num)`))) THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
        SUBGOAL_THEN
         `(e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x) IN ring_carrier w`
        ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `!i. i < n ==> ring_mul w ((u:A->W)((z:num->num->A) l i))
                                   ((b:num->W) i) IN ring_carrier w /\
                        u(z l i) IN ring_carrier w`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN
          ASM_SMT_TAC[];
          ALL_TAC] THEN
        W(fun (asl,w) -> MP_TAC(ISPECL
          [`w:W ring`; `\i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                                       ((b:num->W) i)`;
           `(e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x)`;
           `{i:num | i < n}`] RING_SUM_RMUL)) THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
        [`\l. ring_sum w {i | i < n}
                (\i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                       (ring_mul w ((b:num->W) i)
                          ((e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x))))`;
         `{l:num | l < NN}`]
        (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`))) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM; o_DEF] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x) IN ring_carrier w`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "zc" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `l < (NN:num)`))) THEN
      SUBGOAL_THEN
       `!i. i < n ==> ring_mul w ((u:A->W)((z:num->num->A) l i))
                 (ring_mul w ((b:num->W) i)
                    ((e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x))) IN
               ring_carrier w /\
               u(z l i) IN ring_carrier w /\
               ring_mul w (b i) (e l (m (inverse s) x)) IN ring_carrier w`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
        [`\i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                 (ring_mul w ((b:num->W) i)
                    ((e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x)))`;
         `{i:num | i < n}`]
        (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`))) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`)];
      ALL_TAC] THEN
    (* sum over R and swap *)
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `O:W->bool`; `R:(W->W)->bool`;
                   `th:W`; `f:V->W`; `x:V`] K2_LOCAL_P5) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w R
       (\s. ring_sum w {l | l < NN}
         (\l. ring_sum w {i | i < n}
           (\i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                  ((s:W->W)(ring_mul w ((b:num->W) i)
                     ((e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x)))))))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!s l i. s IN R /\ l < NN /\ i < n
              ==> ring_mul w ((u:A->W)((z:num->num->A) l i))
                    ((s:W->W)(ring_mul w ((b:num->W) i)
                       ((e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x))))
                  IN ring_carrier w`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC
      THEN MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`w:W ring`;
       `\s l. ring_sum w {i | i < n}
                (\i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                  ((s:W->W)(ring_mul w ((b:num->W) i)
                     ((e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x)))))`;
       `R:(W->W)->bool`; `{l:num | l < NN}`] RING_SUM_SWAP)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`w:W ring`;
       `\s i. ring_mul w ((u:A->W)((z:num->num->A) l i))
                  ((s:W->W)(ring_mul w ((b:num->W) i)
                     ((e:num->V->W) l ((m:(W->W)->V->V) (inverse s) x))))`;
       `R:(W->W)->bool`; `{i:num | i < n}`] RING_SUM_SWAP)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC
    THEN MATCH_MP_TAC RING_MUL THEN ASM_SMT_TAC[]) in
  let K2_LOCAL_P9 = prove
   (`!(w:W ring) (s:num->bool) (t:num->bool) (G:num->num->W).
          FINITE s /\ FINITE t /\
          (!k j. k IN s /\ j IN t ==> G k j IN ring_carrier w)
          ==> ring_sum w (s CROSS t) (\p. G (FST p) (SND p)) =
              ring_sum w s (\k. ring_sum w t (\j. G k j))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `s:num->bool`; `\k:num. (t:num->bool)`;
                   `G:num->num->W`] RING_SUM_SUM_PRODUCT) THEN
    ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CROSS] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC ("hw hu hO huO hpid hmono hdesc hint hstab hfin hact hmh hD " ^
             "htw hR hRs hreps hbd hspan htrans hth htr htrace") THEN
  (* ---------- basic facts ---------- *)
  SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated w O) = (O:W->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r ==> (u:A->W) a IN O) /\
    (!a. a IN ring_carrier r ==> (u:A->W) a IN ring_carrier w) /\
    (!i. i < n ==> (b:num->W) i IN ring_carrier w /\
                   (d:num->W) i IN ring_carrier w) /\
    (th:W) IN ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier(galois_group(r,w) (u:A->W))
         ==> ring_homomorphism(w,w) s) /\
    (!s a. s IN group_carrier(galois_group(r,w) (u:A->W)) /\
           a IN ring_carrier r ==> s(u a) = u a) /\
    (!s x. s IN group_carrier(galois_group(r,w) (u:A->W)) /\
           x IN group_carrier M
           ==> (m:(W->W)->V->V) s x IN group_carrier M) /\
    (!s x. s IN group_carrier(galois_group(r,w) (u:A->W)) /\
           x IN group_carrier M
           ==> (m:(W->W)->V->V) s (group_inv M x) = group_inv M (m s x)) /\
    (!s. s IN R ==> s IN group_carrier(galois_group(r,w) (u:A->W)) /\
                    inverse s IN group_carrier(galois_group(r,w) u))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      MESON_TAC[GALOIS_GROUP_FIXES];
      USE_THEN "hact" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_action]) THEN MESON_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `group_homomorphism (M,M) ((m:(W->W)->V->V) s)` MP_TAC
      THENL [USE_THEN "hmh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th]);
      ASM_SMT_TAC[SUBSET; GALOIS_GROUP_INVERSE]];
    ALL_TAC] THEN
  (* ---------- D's clauses ---------- *)
  USE_THEN "hD" (fun th -> MP_TAC(GEN_REWRITE_RULE I [hopf_order] th)) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D1") (CONJUNCTS_THEN2
    (LABEL_TAC "D2") (CONJUNCTS_THEN2 (LABEL_TAC "D3") (CONJUNCTS_THEN2
    (LABEL_TAC "D4") (CONJUNCTS_THEN2 (LABEL_TAC "D5") (CONJUNCTS_THEN2
    (LABEL_TAC "D6") (LABEL_TAC "D7"))))))) THEN
  SUBGOAL_THEN
   `(!f x. f IN D /\ x IN group_carrier M ==> (f:V->W) x IN ring_carrier w) /\
    (!f. f IN D ==> f IN EXTENSIONAL (group_carrier M)) /\
    D SUBSET ring_carrier(product_ring (group_carrier M) (\x. (w:W ring)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "Dw") (CONJUNCTS_THEN2 (LABEL_TAC "Dext")
    (LABEL_TAC "DP"))) THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[HOPF_ORDER_IN_CARRIER];
      ASM_SMT_TAC[HOPF_ORDER_EXTENSIONAL];
      ASM_SMT_TAC[subring_of]];
    ALL_TAC] THEN
  (* ---------- the free basis of D over O ---------- *)
  MP_TAC(ISPECL [`subring_generated w (O:W->bool)`; `w:W ring`; `I:W->W`;
                 `M:V group`; `m:(W->W)->V->V`; `D:(V->W)->bool`]
    HOPF_ORDER_FREE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g:W->W) IN group_carrier
                     (galois_group(subring_generated w O,w) I)` THEN
      ASM_REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:V` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:V` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
      THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`galois_group(r,w) (u:A->W)`; `group_carrier(M:V group)`;
                   `m:(W->W)->V->V`; `g:W->W`] GROUP_ACTION_BIJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:V`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->V->W` (CONJUNCTS_THEN2 (LABEL_TAC "eD")
    (CONJUNCTS_THEN2 (LABEL_TAC "eexp") (K ALL_TAC)))) THEN
  (* ---------- the trace tr, scalar multiples mc, and D0 ---------- *)
  ABBREV_TAC
   `tr = \f:V->W. RESTRICTION (group_carrier M)
           (\x. ring_sum w R
                  (\s. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x))))` THEN
  ABBREV_TAC
   `mc = \(c:W) (f:V->W).
           RESTRICTION (group_carrier M) (\x. ring_mul w c (f x))` THEN
  ABBREV_TAC
   `D0 = {f | f IN D /\
              !s x. s IN group_carrier(galois_group(r,w) (u:A->W)) /\
                    x IN group_carrier M
                    ==> (f:V->W)((m:(W->W)->V->V) s x) = s(f x)}` THEN
  SUBGOAL_THEN
   `(!f x. x IN group_carrier M
           ==> (tr:(V->W)->V->W) f x =
               ring_sum w R
                 (\s. (s:W->W)(f((m:(W->W)->V->V) (inverse s) x)))) /\
    (!c f x. x IN group_carrier M
             ==> (mc:W->(V->W)->V->W) c f x = ring_mul w c (f x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "treval") (LABEL_TAC "mceval")) THENL
   [MAP_EVERY EXPAND_TAC ["tr"; "mc"] THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c f. c IN O /\ f IN D ==> (mc:W->(V->W)->V->W) c f IN D`
  (LABEL_TAC "mcD") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(mc:W->(V->W)->V->W) c f =
      ring_mul (product_ring (group_carrier M) (\x. w))
        (RESTRICTION (group_carrier M) (\x. c)) f`
    SUBST1_TAC THENL
     [EXPAND_TAC "mc" THEN REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    USE_THEN "D1" (MATCH_MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [subring_of]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN D ==> (tr:(V->W)->V->W) f IN D` (LABEL_TAC "trD")
  THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN EXPAND_TAC "tr" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC K2_LOCAL_P2 THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `O:W->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g x. f IN D /\ g IN group_carrier(galois_group(r,w) (u:A->W)) /\
            x IN group_carrier M
            ==> (tr:(V->W)->V->W) f ((m:(W->W)->V->V) g x) = g(tr f x)`
  (LABEL_TAC "treq") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC K2_LOCAL_P3 THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`; `O:W->bool`;
                          `D:(V->W)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN D0 <=>
        f IN D /\
        !s x. s IN group_carrier(galois_group(r,w) (u:A->W)) /\
              x IN group_carrier M
              ==> (f:V->W)((m:(W->W)->V->V) s x) = s(f x)`
  (LABEL_TAC "inD0") THENL
   [EXPAND_TAC "D0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN D ==> (tr:(V->W)->V->W) f IN D0` (LABEL_TAC "trD0")
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inD0" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* ---------- D0 is a subring of the product ring ---------- *)
  SUBGOAL_THEN
   `!f (g:V->W) x.
        x IN group_carrier M
        ==> ring_add (product_ring (group_carrier M) (\x. w)) f g x =
            ring_add w (f x) (g x) /\
            ring_mul (product_ring (group_carrier M) (\x. w)) f g x =
            ring_mul w (f x) (g x) /\
            ring_neg (product_ring (group_carrier M) (\x. w)) f x =
            ring_neg w (f x) /\
            ring_0 (product_ring (group_carrier M) (\x. w)) x = ring_0 w /\
            ring_1 (product_ring (group_carrier M) (\x. (w:W ring))) x =
            ring_1 w`
  (LABEL_TAC "Peval") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[PRODUCT_RING] THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(D0:(V->W)->bool) subring_of
    product_ring (group_carrier(M:V group)) (\x. (w:W ring))`
  (LABEL_TAC "D0sub") THENL
   [USE_THEN "D1" (MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    USE_THEN "inD0" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:W->W`; `z:V`] THEN
      STRIP_TAC THEN USE_THEN "Peval" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`)];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`s:W->W`; `z:V`] THEN
      STRIP_TAC THEN USE_THEN "Peval" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`)];
      X_GEN_TAC `f:V->W` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`s:W->W`; `z:V`] THEN STRIP_TAC THEN
      USE_THEN "Peval" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
        (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`)];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`s:W->W`; `z:V`] THEN STRIP_TAC THEN
      USE_THEN "Peval" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`)];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`s:W->W`; `z:V`] THEN STRIP_TAC THEN
      USE_THEN "Peval" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `ring_homomorphism(w:W ring,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w:W ring,w) (s:W->W)`)]];
    ALL_TAC] THEN
  (* ---------- the generators Sg ---------- *)
  ABBREV_TAC
   `Sg = IMAGE (\p. (tr:(V->W)->V->W)
                      ((mc:W->(V->W)->V->W) ((b:num->W) (FST p))
                                             ((e:num->V->W) (SND p))))
               ({i:num | i < n} CROSS
                {l:num | l < CARD(group_carrier(M:V group))})` THEN
  SUBGOAL_THEN
   `(!h. h IN Sg <=>
         ?i l. i < n /\ l < CARD(group_carrier(M:V group)) /\
               h = (tr:(V->W)->V->W)
                     ((mc:W->(V->W)->V->W) ((b:num->W) i) ((e:num->V->W) l)))
    /\ FINITE (Sg:(V->W)->bool)`
  (CONJUNCTS_THEN2 (LABEL_TAC "inSg") ASSUME_TAC) THENL
   [EXPAND_TAC "Sg" THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
      MESON_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_CROSS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!h. h IN Sg ==> (h:V->W) IN D0` (LABEL_TAC "SgD0") THENL
   [GEN_TAC THEN USE_THEN "inSg" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `l:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
    THEN USE_THEN "trD0" MATCH_MP_TAC THEN USE_THEN "mcD" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Sg:(V->W)->bool) UNION
    IMAGE (\a. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a))
          (ring_carrier r) SUBSET
    ring_carrier(product_ring (group_carrier M) (\x. (w:W ring))) /\
    IMAGE (\a. RESTRICTION (group_carrier M) (\x. (u:A->W) a))
          (ring_carrier r) SUBSET (D0:(V->W)->bool)`
  (CONJUNCTS_THEN2 (LABEL_TAC "SP") (LABEL_TAC "cstD0")) THENL
   [MATCH_MP_TAC(SET_RULE
     `!(P:(V->W)->bool) D D0 Sg C.
                    D0 SUBSET D /\ D SUBSET P /\ Sg SUBSET D0 /\
                    C SUBSET D0 ==> (Sg UNION C) SUBSET P /\ C SUBSET D0`) THEN
    EXISTS_TAC `D:(V->W)->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN USE_THEN "inD0" (fun th -> SIMP_TAC[th]);
      REWRITE_TAC[SUBSET] THEN USE_THEN "SgD0" ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
      DISCH_TAC THEN USE_THEN "inD0" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [USE_THEN "D2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  (* G1: the generated subring lies in D0 *)
  SUBGOAL_THEN `ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x. (w:W ring)))
       ((Sg:(V->W)->bool) UNION
        IMAGE (\a. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a))
              (ring_carrier r))) SUBSET (D0:(V->W)->bool)`
  (LABEL_TAC "G1") THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN USE_THEN "SgD0" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the generators evaluated *)
  SUBGOAL_THEN
   `!c (g:V->W) x.
        x IN group_carrier M
        ==> (tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) c g) x =
            ring_sum w R
              (\s. (s:W->W)(ring_mul w c (g((m:(W->W)->V->V) (inverse s) x))))`
  (LABEL_TAC "trmc") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "treval" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:V) IN group_carrier M`)]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN USE_THEN "mceval" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN ring_carrier(product_ring (group_carrier M) (\x. (w:W ring)))
         ==> g IN EXTENSIONAL (group_carrier(M:V group))) /\
    (!g y. g IN ring_carrier(product_ring (group_carrier M) (\x. (w:W ring)))
           /\ y IN group_carrier M
           ==> (g:V->W) y IN ring_carrier w) /\
    (!a. a IN ring_carrier r
         ==> RESTRICTION (group_carrier M) (\x. (u:A->W) a) IN
             ring_carrier(product_ring (group_carrier M) (\x. w))) /\
    (!i l. i < n /\ l < CARD(group_carrier M)
           ==> (tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((b:num->W) i)
                                    ((e:num->V->W) l)) IN
               ring_carrier(product_ring (group_carrier M) (\x. w)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "PEXT") (CONJUNCTS_THEN2 (LABEL_TAC "Pval")
    (CONJUNCTS_THEN2 (LABEL_TAC "cstP") (LABEL_TAC "trP")))) THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN SIMP_TAC[IN];
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `(D:(V->W)->bool) SUBSET
        ring_carrier(product_ring (group_carrier(M:V group))
                                  (\x. (w:W ring)))`))
      THEN
      USE_THEN "D2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `(D:(V->W)->bool) SUBSET
        ring_carrier(product_ring (group_carrier(M:V group))
                                  (\x. (w:W ring)))`))
      THEN
      USE_THEN "trD" MATCH_MP_TAC THEN USE_THEN "mcD" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* G2: D0 lies in the generated subring *)
  SUBGOAL_THEN `(D0:(V->W)->bool) SUBSET ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x. (w:W ring)))
       ((Sg:(V->W)->bool) UNION
        IMAGE (\a. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a))
              (ring_carrier r)))` (LABEL_TAC "G2") THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:V->W` THEN
    USE_THEN "inD0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "feq")) THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `O:W->bool`; `D:(V->W)->bool`;
                   `R:(W->W)->bool`; `n:num`; `b:num->W`; `th:W`;
                   `CARD(group_carrier(M:V group))`; `e:num->V->W`; `f:V->W`]
      K2_LOCAL_P8) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:num->num->A`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fz")))] THEN
    SUBGOAL_THEN
     `!l i. l < CARD(group_carrier M) /\ i < n
            ==> ring_mul (product_ring (group_carrier M) (\x. (w:W ring)))
                  (RESTRICTION (group_carrier M)
                     (\x. (u:A->W)((z:num->num->A) l i)))
                  ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W)
                     ((b:num->W) i) ((e:num->V->W) l))) IN
                ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x. (w:W ring)))
       ((Sg:(V->W)->bool) UNION
        IMAGE (\a. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a))
              (ring_carrier r)))`
    (LABEL_TAC "termG") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `subring_generated
        (product_ring (group_carrier M) (\x. (w:W ring)))
        ((Sg:(V->W)->bool) UNION
         IMAGE (\a. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a))
               (ring_carrier r))` RING_MUL) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      USE_THEN "SP" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THENL
       [DISJ2_TAC THEN EXISTS_TAC `(z:num->num->A) l i` THEN ASM_SIMP_TAC[];
        DISJ1_TAC THEN USE_THEN "inSg" (fun th -> REWRITE_TAC[th]) THEN
        MAP_EVERY EXISTS_TAC [`i:num`; `l:num`] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `f = ring_sum (product_ring (group_carrier M) (\x. (w:W ring)))
            {l | l < CARD(group_carrier(M:V group))}
            (\l. ring_sum (product_ring (group_carrier M) (\x. w)) {i | i < n}
              (\i. ring_mul (product_ring (group_carrier M) (\x. w))
                     (RESTRICTION (group_carrier M)
                        (\x. (u:A->W)((z:num->num->A) l i)))
                     ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W)
                        ((b:num->W) i) ((e:num->V->W) l)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(M:V group)` THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        USE_THEN "PEXT" MATCH_MP_TAC THEN REWRITE_TAC[RING_SUM];
        ALL_TAC] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      USE_THEN "fz" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(x:V) IN group_carrier M`)]) THEN
      CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[PRODUCT_RING_SUM_EVAL; FINITE_NUMSEG_LT; RING_SUM] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i. i < n
            ==> ring_mul (product_ring (group_carrier M) (\x. (w:W ring)))
                  (RESTRICTION (group_carrier M)
                     (\x. (u:A->W)((z:num->num->A) l i)))
                  ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W)
                     ((b:num->W) i) ((e:num->V->W) l))) IN
                ring_carrier(product_ring (group_carrier M) (\x. w))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [USE_THEN "cstP" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          USE_THEN "trP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[PRODUCT_RING_SUM_EVAL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "Peval" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(x:V) IN group_carrier M`)]) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN AP_TERM_TAC THEN
      USE_THEN "trmc" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(x:V) IN group_carrier M`)]);
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED; IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "termG" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ---------- the conditions of HOPF_ORDER_GENERATORS ---------- *)
  SUBGOAL_THEN `!h. h IN Sg ==> (h:V->W) IN D` (LABEL_TAC "SgD") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "SgD0" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(h:V->W) IN Sg`))) THEN
    USE_THEN "inD0" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h x. h IN Sg /\ x IN group_carrier M
          ==> integral_element (r,w) (u:A->W) ((h:V->W) x)`
  (LABEL_TAC "C6") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:V->W) IN D` ASSUME_TAC THENL
     [USE_THEN "SgD" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated w (O:W->bool)`; `w:W ring`; `I:W->W`;
                   `M:V group`; `m:(W->W)->V->V`; `D:(V->W)->bool`;
                   `h:V->W`; `x:V`] HOPF_ORDER_VALUES_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated w (O:W->bool)`; `w:W ring`;
                   `u:A->W`; `I:W->W`; `(h:V->W) x`]
      INTEGRAL_ELEMENT_TRANS) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h g x. h IN Sg /\ g IN group_carrier(galois_group(r,w) (u:A->W)) /\
            x IN group_carrier M
            ==> (h:V->W)((m:(W->W)->V->V) g x) = g(h x)`
  (LABEL_TAC "C7") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "SgD0" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(h:V->W) IN Sg`))) THEN
    USE_THEN "inD0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN Sg
        ==> RESTRICTION (group_carrier M) (\x. (h:V->W)(group_inv M x)) IN D0`
  (LABEL_TAC "C9") THENL
   [X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
    USE_THEN "SgD0" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(h:V->W) IN Sg`))) THEN
    USE_THEN "inD0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "heq")) THEN
    CONJ_TAC THENL [USE_THEN "D6" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:W->W`; `x:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(m:(W->W)->V->V) s x IN group_carrier M /\
      group_inv M x IN group_carrier M`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_inv M ((m:(W->W)->V->V) s x) = m s (group_inv M x)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "heq" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN Sg
        ==> ?(ix:num#num->bool) g1 g2.
              FINITE ix /\
              (!t. t IN ix ==> g1 t IN D0 /\ g2 t IN D0) /\
              !x y. x IN group_carrier M /\ y IN group_carrier M
                    ==> (h:V->W)(group_mul M x y) =
                        ring_sum w ix (\t. ring_mul w (g1 t x) (g2 t y))`
  (LABEL_TAC "C10") THENL
   [X_GEN_TAC `h:V->W` THEN DISCH_TAC THEN
    USE_THEN "SgD0" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(h:V->W) IN Sg`))) THEN
    USE_THEN "inD0" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "heq")) THEN
    USE_THEN "D5" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(h:V->W) IN D`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `nn:num` (X_CHOOSE_THEN `f1:num->V->W`
      (X_CHOOSE_THEN `f2:num->V->W` (CONJUNCTS_THEN2 (LABEL_TAC "f12D")
        (LABEL_TAC "hco"))))) THEN
    (* the traces of th b_j b_l are constants of r *)
    SUBGOAL_THEN
     `!j l. j < n /\ l < n
            ==> ?cc. cc IN ring_carrier r /\
                     ring_sum w R
                       (\s. (s:W->W)(ring_mul w th
                              (ring_mul w ((b:num->W) j) (b l)))) =
                     (u:A->W) cc`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "htrace" (MP_TAC o SPEC
       `ring_mul w (th:W) (ring_mul w ((b:num->W) j) (b l))`) THEN
      ANTS_TAC THENL
       [USE_THEN "hO" (fun th ->
          let mul = last(CONJUNCTS(GEN_REWRITE_RULE I [subring_of] th)) in
          MATCH_MP_TAC mul THEN CONJ_TAC THENL
           [ASM_REWRITE_TAC[]; MATCH_MP_TAC mul THEN ASM_SIMP_TAC[]]);
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `c:num->num->A` (LABEL_TAC "cjl") o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    (* facts on A k j = T(d_j f1_k) and B k l = T(d_l f2_k) *)
    SUBGOAL_THEN
     `(!k j. k < nn /\ j < n
             ==> (tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((d:num->W) j)
                    ((f1:num->V->W) k)) IN D /\
                 tr (mc (d j) ((f2:num->V->W) k)) IN D /\
                 tr (mc (d j) (f1 k)) IN D0 /\ tr (mc (d j) (f2 k)) IN D0) /\
      (!k j z. k < nn /\ j < n /\ z IN group_carrier M
               ==> tr (mc (d j) (f1 k)) z IN ring_carrier w /\
                   tr (mc (d j) (f2 k)) z IN ring_carrier w)`
    (CONJUNCTS_THEN2 (LABEL_TAC "ABD") (LABEL_TAC "ABw")) THENL
     [CONJ_TAC THEN (REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(mc:W->(V->W)->V->W) ((d:num->W) j) ((f1:num->V->W) k) IN D /\
        mc (d j) ((f2:num->V->W) k) IN D`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "mcD" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN USE_THEN "Dw" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!k j z. k < nn /\ j < n /\ z IN group_carrier M
               ==> (tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((d:num->W) j)
                     ((f1:num->V->W) k)) z IN ring_carrier w) /\
      (!k j z. k < nn /\ j < n /\ z IN group_carrier M
               ==> tr (mc (d j) ((f2:num->V->W) k)) z IN ring_carrier w)`
    (CONJUNCTS_THEN2 (LABEL_TAC "Aw") (LABEL_TAC "Bw")) THENL
     [USE_THEN "ABw" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`{k:num | k < nn} CROSS {j:num | j < n}`;
      `\p:num#num. (tr:(V->W)->V->W) ((mc:W->(V->W)->V->W)
                     ((d:num->W) (SND p)) ((f1:num->V->W) (FST p)))`;
      `\p:num#num. ring_sum (product_ring (group_carrier M) (\x. (w:W ring)))
         {l:num | l < n}
         (\l. ring_mul (product_ring (group_carrier M) (\x. w))
                (RESTRICTION (group_carrier M)
                   (\x. (u:A->W)((c:num->num->A) (SND p) l)))
                ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((d:num->W) l)
                   ((f2:num->V->W) (FST p)))))`] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_CROSS THEN REWRITE_TAC[FINITE_NUMSEG_LT];
      MAP_EVERY X_GEN_TAC [`k:num`; `j:num`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN
      USE_THEN "D0sub" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      USE_THEN "D0sub" (MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [subring_of]) THEN
      CONJ_TAC THENL
       [USE_THEN "cstD0" (MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE])
        THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `R:(W->W)->bool`; `h:V->W`; `nn:num`;
                   `n:num`; `b:num->W`;
                   `\k j. (tr:(V->W)->V->W) ((mc:W->(V->W)->V->W)
                            ((d:num->W) j) ((f1:num->V->W) k))`;
                   `\k j. (tr:(V->W)->V->W) ((mc:W->(V->W)->V->W)
                            ((d:num->W) j) ((f2:num->V->W) k))`;
                   `f1:num->V->W`; `f2:num->V->W`; `th:W`; `x:V`; `y:V`]
      K2_LOCAL_P7B) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        USE_THEN "trmc" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(z:V) IN group_carrier M`)]) THEN
        CONJ_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC K2_LOCAL_P4 THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `u:A->W`; `M:V group`;
                              `O:W->bool`; `D:(V->W)->bool`] THEN
        ASM_SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
        USE_THEN "treq" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`w:W ring`; `{k:num | k < nn}`; `{j:num | j < n}`;
      `\k j. ring_mul w ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W)
                ((d:num->W) j) ((f1:num->V->W) k)) x)
              (ring_sum (product_ring (group_carrier M) (\x. (w:W ring)))
                 {l:num | l < n}
                 (\l. ring_mul (product_ring (group_carrier M) (\x. w))
                        (RESTRICTION (group_carrier M)
                           (\x. (u:A->W)((c:num->num->A) j l)))
                        (tr (mc (d l) ((f2:num->V->W) k)))) y)`]
      K2_LOCAL_P9) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        USE_THEN "Pval" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_SUM]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!l. l < n
          ==> ring_mul (product_ring (group_carrier M) (\x. (w:W ring)))
                (RESTRICTION (group_carrier M)
                   (\x. (u:A->W)((c:num->num->A) j l)))
                ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((d:num->W) l)
                   ((f2:num->V->W) k))) IN
              ring_carrier(product_ring (group_carrier M) (\x. w)) /\
              u(c j l) IN ring_carrier w /\
              ring_sum w R
                (\s. (s:W->W)(ring_mul w th (ring_mul w ((b:num->W) j) (b l))))
              = u(c j l)`
    (LABEL_TAC "jl") THENL
     [REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [USE_THEN "cstP" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
           `(D:(V->W)->bool) SUBSET
            ring_carrier(product_ring (group_carrier(M:V group))
                                      (\x. (w:W ring)))`)) THEN
          ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`w:W ring`; `group_carrier(M:V group)`; `{l:num | l < n}`;
      `\l. ring_mul (product_ring (group_carrier M) (\x. (w:W ring)))
             (RESTRICTION (group_carrier M)
                (\x. (u:A->W)((c:num->num->A) j l)))
             ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((d:num->W) l)
                ((f2:num->V->W) k)))`; `y:V`] PRODUCT_RING_SUM_EVAL) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM;
                ASSUME `(y:V) IN group_carrier M`] THEN
    ANTS_TAC THENL
     [USE_THEN "jl" (fun th -> SIMP_TAC[th]); DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "Peval" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(y:V) IN group_carrier M`)]) THEN
    REWRITE_TAC[RESTRICTION; ASSUME `(y:V) IN group_carrier M`] THEN
    MP_TAC(BETA_RULE(ISPECL [`w:W ring`;
      `\l. ring_mul w ((u:A->W)((c:num->num->A) j l))
             ((tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((d:num->W) l)
                ((f2:num->V->W) k)) y)`;
      `(tr:(V->W)->V->W) ((mc:W->(V->W)->V->W) ((d:num->W) j)
         ((f1:num->V->W) k)) x`;
      `{l:num | l < n}`] RING_SUM_LMUL)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
       [USE_THEN "Aw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `l:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
        CONJ_TAC THENL
         [USE_THEN "jl" (fun th -> SIMP_TAC[MATCH_MP th
            (ASSUME `l < (n:num)`)]);
          USE_THEN "Bw" (fun th -> SIMP_TAC[th; ASSUME `k < (nn:num)`;
            ASSUME `l < (n:num)`; ASSUME `(y:V) IN group_carrier M`])]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "jl" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `l < (n:num)`)]) THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r
                  ==> ring_mul r a (ring_mul r b c) =
                      ring_mul r b (ring_mul r a c)`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "jl" (fun th -> SIMP_TAC[MATCH_MP th (ASSUME `l < (n:num)`)]);
      USE_THEN "Aw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "Bw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* C8 last: its conclusion x = y must stay out of simp contexts *)
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\
          (!h. h IN Sg ==> (h:V->W) x = h y)
          ==> x = y`
  (LABEL_TAC "C8") THENL
   [MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "hxy"))) THEN
    USE_THEN "D7" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!g. g IN D0 ==> (g:V->W) x = g y` (LABEL_TAC "D0xy") THENL
     [X_GEN_TAC `g:V->W` THEN USE_THEN "inD0" (fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `O:W->bool`; `D:(V->W)->bool`;
                   `R:(W->W)->bool`; `n:num`; `b:num->W`; `th:W`;
                   `CARD(group_carrier(M:V group))`; `e:num->V->W`;
                   `g:V->W`] K2_LOCAL_P8) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:num->num->A`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gz"))) THEN
      USE_THEN "gz" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(x:V) IN group_carrier M`); MATCH_MP th
        (ASSUME `(y:V) IN group_carrier M`)]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "trmc" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (ASSUME `(x:V) IN group_carrier M`)); GSYM(MATCH_MP th
        (ASSUME `(y:V) IN group_carrier M`)); ETA_AX]) THEN
      USE_THEN "hxy" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      USE_THEN "inSg" (fun th -> REWRITE_TAC[th]) THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `l:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `O:W->bool`; `D:(V->W)->bool`;
                   `R:(W->W)->bool`; `n:num`; `b:num->W`; `d:num->W`;
                   `f:V->W`; `y:V`] K2_LOCAL_P4) THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                   `m:(W->W)->V->V`; `O:W->bool`; `D:(V->W)->bool`;
                   `R:(W->W)->bool`; `n:num`; `b:num->W`; `d:num->W`;
                   `f:V->W`; `x:V`] K2_LOCAL_P4) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "trmc" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(x:V) IN group_carrier M`)); GSYM(MATCH_MP th
      (ASSUME `(y:V) IN group_carrier M`)); ETA_AX]) THEN
    USE_THEN "D0xy" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "trD0" MATCH_MP_TAC THEN USE_THEN "mcD" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* ---------- the order D0 ---------- *)
  SUBGOAL_THEN
   `(Sg:(V->W)->bool) SUBSET
    ring_carrier(product_ring (group_carrier(M:V group)) (\x. (w:W ring)))`
  ASSUME_TAC THENL
   [USE_THEN "SP" (MP_TAC o REWRITE_RULE[UNION_SUBSET]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `Sg:(V->W)->bool`]
    (INST_TYPE [`:num#num`,`:J`] HOPF_ORDER_GENERATORS)) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated
       (product_ring (group_carrier M) (\x. (w:W ring)))
       ((Sg:(V->W)->bool) UNION
        IMAGE (\a. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a))
              (ring_carrier r))) = (D0:(V->W)->bool)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
    USE_THEN "G1" (fun th1 -> USE_THEN "G2" (fun th2 ->
      REWRITE_TAC[th1; th2]));
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hopf orders from Kummer coordinates.                                      *)
(* ------------------------------------------------------------------------- *)

(* The several-unit form of flatcoords.ml's FLAT_GALOIS_MODULE_KUMMER: M     *)
(* finite abelian with an action by group homomorphisms, be : M -> Q a       *)
(* Galois-invariant homomorphism to a finite group, and functions F_j (j IN  *)
(* J) with integral values, F_j(m g x) = g(F_j x) and F_j(xy) = u(cf j (be   *)
(* x) (be y)) F_j(x) F_j(y), separating points together with be. Then M has  *)
(* a Hopf order over (r,w) u (HOPF_ORDER_GENERATORS with the F_j, the F_j o  *)
(* inv and the coset indicators of be).                                      *)

let HOPF_ORDER_KUMMER_COORDINATES = prove
 (`!r w (u:A->W) (M:V group) m (Q:Y group) be (J:K->bool) (kf:K->V->W) cf.
        ring_homomorphism(r,w) u /\ field w /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g)) /\
        group_homomorphism (M,Q) be /\ FINITE(group_carrier Q) /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\
               x IN group_carrier M
               ==> be(m g x) = be x) /\
        FINITE J /\
        (!j x. j IN J /\ x IN group_carrier M
               ==> integral_element (r,w) u (kf j x)) /\
        (!j g x. j IN J /\ g IN group_carrier(galois_group(r,w) u) /\
                 x IN group_carrier M
                 ==> kf j (m g x) = g(kf j x)) /\
        (!j y z. j IN J /\ y IN group_carrier Q /\ z IN group_carrier Q
                 ==> cf j y z IN ring_carrier r) /\
        (!j x y. j IN J /\ x IN group_carrier M /\ y IN group_carrier M
                 ==> kf j (group_mul M x y) =
                     ring_mul w (u(cf j (be x) (be y)))
                                (ring_mul w (kf j x) (kf j y))) /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M /\
               be x = be y /\ (!j. j IN J ==> kf j x = kf j y)
               ==> x = y)
        ==> ?B. hopf_order (r,w) u M m B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "beinv")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "int")
   (CONJUNCTS_THEN2 (LABEL_TAC "Feq") (CONJUNCTS_THEN2 (LABEL_TAC "cfr")
   (CONJUNCTS_THEN2 (LABEL_TAC "Fmul") (LABEL_TAC "sep")))))))))))))) THEN
  REMOVE_THEN "sep" (fun sep ->
  ABBREV_TAC `P = product_ring (group_carrier(M:V group)) (\x. (w:W ring))` THEN
  ABBREV_TAC
   `cst = \a:A. RESTRICTION (group_carrier(M:V group)) (\x. (u:A->W) a)` THEN
  SUBGOAL_THEN
   `(!h x. h IN ring_carrier(P:(V->W) ring) /\ x IN group_carrier M
           ==> h x IN ring_carrier w) /\
    (!(h:V->W) h' x. x IN group_carrier M
                     ==> ring_mul P h h' x = ring_mul w (h x) (h' x))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[PRODUCT_RING; RESTRICTION; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x. x IN group_carrier M ==> (cst:A->V->W) a x = u a) /\
    (!b. b IN ring_carrier r ==> (u:A->W) b IN ring_carrier w) /\
    (!j x. j IN J /\ x IN group_carrier M
           ==> (kf:K->V->W) j x IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "cst" THEN SIMP_TAC[RESTRICTION];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> concl th =
                         `ring_homomorphism(r:A ring,w:W ring) u`)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      USE_THEN "int" (fun th -> MESON_TAC[th; integral_element])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier M
         ==> group_inv M x IN group_carrier M /\
             group_inv M (group_inv M x) = x) /\
    (!x y. x IN group_carrier M /\ y IN group_carrier M
           ==> group_mul M x y IN group_carrier M /\
               group_inv M (group_mul M x y) =
               group_mul M (group_inv M x) (group_inv M (y:V))) /\
    (!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
           x IN group_carrier M
           ==> (m:(W->W)->V->V) g x IN group_carrier M /\
               m g (group_inv M x) = group_inv M (m g x))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SIMP_TAC[GROUP_INV; GROUP_INV_INV];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL] THEN
      UNDISCH_TAC `abelian_group(M:V group)` THEN
      REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th) &&
        can (find_term ((=) `m:(W->W)->V->V`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [GROUP_HOMOMORPHISM]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th])]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier M ==> (be:V->Y) x IN group_carrier Q) /\
    (!x y. x IN group_carrier M /\ y IN group_carrier M
           ==> be(group_mul M x y) = group_mul Q (be x) (be y)) /\
    (!x. x IN group_carrier M ==> be(group_inv M x) = group_inv Q (be x))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th ->
      REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                  MATCH_MP GROUP_HOMOMORPHISM_INV th] THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] th))) o
      check (fun th -> concl th =
                       `group_homomorphism(M:V group,Q:Y group) be`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> g(ring_1 w) = ring_1 w /\ g(ring_0 w) = ring_0 w`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      let hom = MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM th in
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 hom;
                  MATCH_MP RING_HOMOMORPHISM_0 hom]);
    ALL_TAC] THEN
  UNDISCH_THEN
   `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> g(ring_1 w) = ring_1 w /\ g(ring_0 w) = ring_0 w`
   (fun g01 ->
  SUBGOAL_THEN
   `(!b. (if b then ring_1 r else ring_0 r) IN ring_carrier(r:A ring)) /\
    (u:A->W)(ring_1 r) = ring_1 w /\ u(ring_0 r) = ring_0 w`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(GEN_TAC THEN COND_CASES_TAC) THEN
    ASM_SIMP_TAC[RING_0; RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                                      MATCH_MP RING_HOMOMORPHISM_0 th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `Sg = {RESTRICTION (group_carrier M) ((kf:K->V->W) j) | j IN J} UNION
         {RESTRICTION (group_carrier M) (\x. kf j (group_inv M x)) |
          j IN J} UNION
         {RESTRICTION (group_carrier M)
           (\x. if (be:V->Y) x = q then ring_1 w else ring_0 (w:W ring)) |
          q IN group_carrier Q} UNION
         {RESTRICTION (group_carrier M)
           (\x. if be(group_inv M x) = q then ring_1 w else ring_0 w) |
          q IN group_carrier Q}` THEN
  ABBREV_TAC
   `B = ring_carrier(subring_generated (P:(V->W) ring)
          (Sg UNION IMAGE (cst:A->V->W) (ring_carrier r)))` THEN
  SUBGOAL_THEN
   `(!j. j IN J ==> RESTRICTION (group_carrier M) ((kf:K->V->W) j) IN Sg) /\
    (!j. j IN J
         ==> RESTRICTION (group_carrier M) (\x. kf j (group_inv M x)) IN Sg) /\
    (!q. q IN group_carrier Q
         ==> RESTRICTION (group_carrier M)
              (\x. if (be:V->Y) x = q then ring_1 w else ring_0 (w:W ring))
             IN Sg) /\
    (!q. q IN group_carrier Q
         ==> RESTRICTION (group_carrier M)
              (\x. if be(group_inv M x) = q then ring_1 w else ring_0 w)
             IN Sg)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Sg SUBSET ring_carrier(P:(V->W) ring) /\
    IMAGE (cst:A->V->W) (ring_carrier r) SUBSET ring_carrier P`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "Sg" THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_GSPEC] THEN
      EXPAND_TAC "P" THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
      TRY COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0; RING_1; GROUP_INV];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
      DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["P"; "cst"] THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN Sg ==> h IN B) /\
    (!a. a IN ring_carrier r ==> (cst:A->V->W) a IN B) /\
    (!h h'. h IN B /\ h' IN B ==> ring_mul (P:(V->W) ring) h h' IN B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[UNION_SUBSET; IN_UNION];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[UNION_SUBSET; IN_UNION] THEN DISJ2_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPEC `subring_generated (P:(V->W) ring)
                     (Sg UNION IMAGE (cst:A->V->W) (ring_carrier r))`
                   RING_MUL) THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the comultiplications, for any pair (kp,bp) of Kummer type *)
  SUBGOAL_THEN
   `!(kp:V->W) (bp:V->Y) (c:Y->Y->A).
      (!x. x IN group_carrier M
           ==> kp x IN ring_carrier w /\ bp x IN group_carrier Q) /\
      (!y z. y IN group_carrier Q /\ z IN group_carrier Q
             ==> c y z IN ring_carrier r) /\
      (!x y. x IN group_carrier M /\ y IN group_carrier M
             ==> bp(group_mul M x y) = group_mul Q (bp x) (bp y) /\
                 kp(group_mul M x y) =
                 ring_mul w ((u:A->W)(c (bp x) (bp y)))
                            (ring_mul w (kp x) (kp y))) /\
      RESTRICTION (group_carrier M) kp IN B /\
      (!q. q IN group_carrier Q
           ==> RESTRICTION (group_carrier M)
                 (\x. if bp x = q then ring_1 w else ring_0 w) IN B)
      ==> (?(ix:Y#Y->bool) g1 g2.
             FINITE ix /\
             (!t. t IN ix ==> g1 t IN B /\ g2 t IN B) /\
             !x y. x IN group_carrier M /\ y IN group_carrier M
                   ==> RESTRICTION (group_carrier M) kp (group_mul M x y) =
                       ring_sum w ix (\t. ring_mul w (g1 t x) (g2 t y))) /\
          (!q. q IN group_carrier Q
               ==> ?(ix:Y#Y->bool) g1 g2.
                     FINITE ix /\
                     (!t. t IN ix ==> g1 t IN B /\ g2 t IN B) /\
                     !x y. x IN group_carrier M /\ y IN group_carrier M
                           ==> RESTRICTION (group_carrier M)
                                 (\x. if bp x = q then ring_1 w else ring_0 w)
                                 (group_mul M x y) =
                               ring_sum w ix
                                 (\t. ring_mul w (g1 t x) (g2 t y)))`
  (LABEL_TAC "comult") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!y z. y IN group_carrier Q /\ z IN group_carrier Q
            ==> (u:A->W)((c:Y->Y->A) y z) IN ring_carrier w`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN group_carrier M ==> (bp:V->Y) z IN group_carrier Q /\
                                    (kp:V->W) z IN ring_carrier w`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`group_carrier Q CROSS group_carrier (Q:Y group)`;
        `\t:Y#Y. ring_mul (P:(V->W) ring)
            ((cst:A->V->W)((c:Y->Y->A) (FST t) (SND t)))
            (ring_mul P (RESTRICTION (group_carrier M)
                           (\x. if (bp:V->Y) x = FST t then ring_1 w
                                else ring_0 w))
                        (RESTRICTION (group_carrier M) (kp:V->W)))`;
        `\t:Y#Y. ring_mul (P:(V->W) ring)
            (RESTRICTION (group_carrier M)
               (\x. if (bp:V->Y) x = SND t then ring_1 w else ring_0 w))
            (RESTRICTION (group_carrier M) (kp:V->W))`] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`q1:Y`; `q2:Y`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w (group_carrier Q CROSS group_carrier (Q:Y group))
          (\t. if t = ((bp:V->Y) x,bp y)
               then ring_mul w ((u:A->W)((c:Y->Y->A) (bp x) (bp y)))
                      (ring_mul w ((kp:V->W) x) (kp y))
               else ring_0 w)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RING_SUM_DELTA; IN_CROSS] THEN ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC RING_SUM_EQ THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`q1:Y`; `q2:Y`] THEN STRIP_TAC THEN
        ASM_CASES_TAC `(bp:V->Y) x = q1` THEN
        ASM_CASES_TAC `(bp:V->Y) y = q2` THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                     RING_MUL_ASSOC; RING_MUL; RING_0; RING_1]];
      X_GEN_TAC `q:Y` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`group_carrier Q CROSS group_carrier (Q:Y group)`;
        `\t:Y#Y. ring_mul (P:(V->W) ring)
            ((cst:A->V->W)(if group_mul Q (FST t) (SND t) = q then ring_1 r
                           else ring_0 r))
            (RESTRICTION (group_carrier M)
               (\x. if (bp:V->Y) x = FST t then ring_1 w else ring_0 w))`;
        `\t:Y#Y. RESTRICTION (group_carrier M)
            (\x. if (bp:V->Y) x = SND t then ring_1 w
                 else ring_0 (w:W ring))`] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`q1:Y`; `q2:Y`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w (group_carrier Q CROSS group_carrier (Q:Y group))
          (\t. if t = ((bp:V->Y) x,bp y)
               then (u:A->W)(if group_mul Q (bp x) (bp y) = q then ring_1 r
                             else ring_0 r)
               else ring_0 w)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RING_SUM_DELTA; IN_CROSS] THEN
        ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_SUM_EQ THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`q1:Y`; `q2:Y`] THEN STRIP_TAC THEN
        ASM_CASES_TAC `(bp:V->Y) x = q1` THEN
        ASM_CASES_TAC `(bp:V->Y) y = q2` THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                     RING_MUL_ASSOC; RING_MUL; RING_0; RING_1]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> group_inv Q (group_mul Q ((be:V->Y) x) (be y)) =
              group_mul Q (group_inv Q (be x)) (group_inv Q (be y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM((fun th -> MP_TAC(MATCH_MP th (CONJ
        (ASSUME `(x:V) IN group_carrier M`)
        (ASSUME `(y:V) IN group_carrier M`)))) o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_inv")) (concl th) &&
      not(can (find_term ((=) `be:V->Y`)) (concl th)))) THEN
    DISCH_THEN(MP_TAC o AP_TERM `be:V->Y` o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) IN B`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) =
      (cst:A->V->W)(ring_1 r)`
    SUBST1_TAC THENL
     [EXPAND_TAC "cst" THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  (* HOPF_ORDER_GENERATORS *)
  EXISTS_TAC `B:(V->W)->bool` THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `M:V group`;
                 `m:(W->W)->V->V`; `Sg:(V->W)->bool`]
    (INST_TYPE [`:Y#Y`,`:J`] HOPF_ORDER_GENERATORS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [(* finite *)
    EXPAND_TAC "Sg" THEN REWRITE_TAC[FINITE_UNION; SIMPLE_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    (* integral *)
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:V->W`; `x:V`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION] THEN TRY COND_CASES_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_0; INTEGRAL_ELEMENT_1];
    (* equivariant *)
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:V->W`; `g:W->W`; `x:V`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    (SUBGOAL_THEN
      `group_inv M ((m:(W->W)->V->V) g x) = m g (group_inv M x)`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN TRY COND_CASES_TAC THEN ASM_SIMP_TAC[g01];
    (* separating *)
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt"))) THEN
    MATCH_MP_TAC sep THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "pt" (MP_TAC o SPEC
       `RESTRICTION (group_carrier M)
          (\z. if (be:V->Y) z = be x then ring_1 w else ring_0 (w:W ring))`)
      THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REMOVE_THEN "pt" (MP_TAC o SPEC
       `RESTRICTION (group_carrier M) ((kf:K->V->W) j)`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RESTRICTION]]];
    (* inverses *)
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `h:V->W` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `!a b s. b IN s /\ a = b ==> (a:V->W) IN s`) THENL
     [EXISTS_TAC
       `RESTRICTION (group_carrier M) (\x. (kf:K->V->W) j (group_inv M x))`;
      EXISTS_TAC `RESTRICTION (group_carrier M) ((kf:K->V->W) j)`;
      EXISTS_TAC
       `RESTRICTION (group_carrier M)
          (\x. if (be:V->Y)(group_inv M x) = q then ring_1 w
               else ring_0 (w:W ring))`;
      EXISTS_TAC
       `RESTRICTION (group_carrier M)
          (\x. if (be:V->Y) x = q then ring_1 w else ring_0 (w:W ring))`]
    THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_INV; GROUP_INV_INV];
    (* comultiplication *)
    EXPAND_TAC "Sg" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `h:V->W` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "comult" (MP_TAC o SPECL
       [`(kf:K->V->W) j`; `be:V->Y`; `(cf:K->Y->Y->A) j`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      USE_THEN "comult" (MP_TAC o SPECL
       [`\x. (kf:K->V->W) j (group_inv M x)`; `\x. (be:V->Y)(group_inv M x)`;
        `(cf:K->Y->Y->A) j`]) THEN
      BETA_TAC THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      USE_THEN "comult" (MP_TAC o SPECL
       [`\x:V. ring_1(w:W ring)`; `be:V->Y`; `\y:Y z:Y. ring_1(r:A ring)`]) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_1; RING_MUL_LID; GROUP_INV];
        DISCH_THEN(MP_TAC o SPEC `q:Y` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
      USE_THEN "comult" (MP_TAC o SPECL
       [`\x:V. ring_1(w:W ring)`; `\x. (be:V->Y)(group_inv M x)`;
        `\y:Y z:Y. ring_1(r:A ring)`]) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_1; RING_MUL_LID; GROUP_INV];
        DISCH_THEN(MP_TAC o SPEC `q:Y` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]])));;

(* A finite abelian group of exponent dividing p^N has finitely many         *)
(* Z/p^N-valued characters psi_l (values < p^N, psi_l(xy) = (psi_l x + psi_l *)
(* y) MOD p^N) that separate points, from inertiakummer.ml's cyclic          *)
(* coordinates (FINITE_ABELIAN_GROUP_PRIME_POWER_COORDINATES).               *)

let FINITE_ABELIAN_GROUP_PRIME_POWER_CHARACTERS = prove
 (`!(M:X group) p N.
        prime p /\ abelian_group M /\ FINITE(group_carrier M) /\
        (!x. x IN group_carrier M ==> group_pow M x (p EXP N) = group_id M)
        ==> ?m (psi:num->X->num).
              (!l x. 1 <= l /\ l <= m /\ x IN group_carrier M
                     ==> psi l x < p EXP N) /\
              (!l x y. 1 <= l /\ l <= m /\
                       x IN group_carrier M /\ y IN group_carrier M
                       ==> psi l (group_mul M x y) =
                           (psi l x + psi l y) MOD (p EXP N)) /\
              (!x y. x IN group_carrier M /\ y IN group_carrier M /\
                     (!l. 1 <= l /\ l <= m ==> psi l x = psi l y)
                     ==> x = y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:X group`; `p:num`; `N:num`]
    FINITE_ABELIAN_GROUP_PRIME_POWER_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->X`
    (X_CHOOSE_THEN `f:num->num` (CONJUNCTS_THEN2 (LABEL_TAC "xl")
      (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `rc:X->num->num` (LABEL_TAC "rc") o
         REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
        (LABEL_TAC "uniq")))))) THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP N = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. 1 <= l /\ l <= m
        ==> (x:num->X) l IN group_carrier M /\ f l <= N /\
            group_element_order M (x l) = p EXP (f l)`
  (LABEL_TAC "xl'") THENL
   [USE_THEN "xl" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. 1 <= l /\ l <= m ==> p EXP N = p EXP (N - f l) * p EXP (f l)`
  (LABEL_TAC "split") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM EXP_ADD] THEN
    AP_TERM_TAC THEN
    USE_THEN "xl" (fun th ->
      MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP th
        (ASSUME `1 <= l /\ l <= (m:num)`))))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l a b. 1 <= l /\ l <= m
            ==> ((p EXP (N - f l) * a) MOD (p EXP N) =
                 (p EXP (N - f l) * b) MOD (p EXP N) <=>
                 (a == b) (mod (p EXP (f l))))`
  (LABEL_TAC "lift") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `a:num`; `b:num`] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CONG] THEN
    USE_THEN "split" (fun th ->
      SUBST1_TAC(MATCH_MP th (ASSUME `1 <= l /\ l <= (m:num)`))) THEN
    ASM_REWRITE_TAC[CONG_MULT_LCANCEL_ALL; EXP_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z l. y IN group_carrier M /\ z IN group_carrier M /\
            1 <= l /\ l <= m
            ==> ((rc:X->num->num) (group_mul M y z) l == rc y l + rc z l)
                (mod (p EXP (f l)))`
  (LABEL_TAC "addc") THENL
   [MAP_EVERY X_GEN_TAC [`y:X`; `z:X`; `l:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul M (y:X) z IN group_carrier M` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:X group`; `p:num`; `m:num`; `x:num->X`; `f:num->num`;
                   `(rc:X->num->num) (group_mul M y z)`;
                   `\l. (rc:X->num->num) y l + rc z l`]
      COORDINATES_POW_SUM_EQ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        USE_THEN "xl" (fun th -> MESON_TAC[th]);
        USE_THEN "uniq" ACCEPT_TAC;
        REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`M:X group`; `m:num`; `x:num->X`;
                       `(rc:X->num->num) y`; `(rc:X->num->num) z`; `1`]
          COORDINATES_SUM_MUL_POW) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "xl" (fun th -> MESON_TAC[th]);
          REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
        USE_THEN "rc" (fun th ->
          REWRITE_TAC[GSYM(MATCH_MP th
                        (ASSUME `group_mul M (y:X) z IN group_carrier M`));
                      GSYM(MATCH_MP th (ASSUME `(y:X) IN group_carrier M`));
                      GSYM(MATCH_MP th (ASSUME `(z:X) IN group_carrier M`))])
        THEN ASM_SIMP_TAC[GROUP_POW_1]];
      DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `m:num` THEN
  EXISTS_TAC
   `\l (y:X). (p EXP (N - (f:num->num) l) * (rc:X->num->num) y l) MOD
             (p EXP N)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ];
    MAP_EVERY X_GEN_TAC [`l:num`; `y:X`; `z:X`] THEN STRIP_TAC THEN
    REWRITE_TAC[MOD_ADD_MOD; GSYM LEFT_ADD_DISTRIB] THEN
    USE_THEN "lift" (fun th ->
      REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `1 <= l`) (ASSUME `l <= (m:num)`))]) THEN
    USE_THEN "addc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`y:X`; `z:X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqpsi"))) THEN
    USE_THEN "rc" (fun th ->
      ONCE_REWRITE_TAC[MATCH_MP th (ASSUME `(y:X) IN group_carrier M`)] THEN
      GEN_REWRITE_TAC RAND_CONV
        [MATCH_MP th (ASSUME `(z:X) IN group_carrier M`)]) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    USE_THEN "xl" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `1 <= l /\ l <= (m:num)`))) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    USE_THEN "lift" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `1 <= l /\ l <= (m:num)`))]) THEN
    USE_THEN "eqpsi" (fun th ->
      ACCEPT_TAC(MATCH_MP th (ASSUME `1 <= l /\ l <= (m:num)`)))]);;

(* Over any r in a field w, the module A^2 with rh(g) e1 = chi1(g) e1, rh(g) *)
(* e2 = cc(g) e1 + e2 in a unimodular basis, chi1 cyclotomic and cc the      *)
(* Kummer cocycle of x_i with x_i^(p^N) = u(v_i), v_i units of r, has a Hopf *)
(* order: Kummer coordinates F_l(P) = zeta^psi_l(al P) * prod_i              *)
(* x_i^psi_l(a_i be P) (al, be the coordinates in (e1,e2), local lemma Q1;   *)
(* psi_l the characters of the previous theorem, Q2), whose comultiplication *)
(* carries the units u(v_i)^-1 (Q3, Q4), in HOPF_ORDER_KUMMER_COORDINATES.   *)

let HOPF_ORDER_UNIT_KUMMER_EXTENSION = prove
 (`!r w (u:A->W) (R0:R ring) p N zeta (rh:(W->W)->R^2^2) e1 e2 chi1 cc n
   (x:num->W) (v:num->A) (a:num->R).
        ring_homomorphism(r,w) u /\ field w /\ prime p /\
        FINITE(ring_carrier R0) /\ ring_of_num R0 (p EXP N) = ring_0 R0 /\
        zeta IN ring_carrier w /\ ring_order w zeta = p EXP N /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> ring_matrix R0 (rh g)) /\
        e1 IN group_carrier(FST(free_module R0 {j:num | j < dimindex(:2)})) /\
        e2 IN group_carrier(FST(free_module R0 {j:num | j < dimindex(:2)})) /\
        ring_unit R0 (ring_sub R0 (ring_mul R0 (e1 0) (e2 1))
                                  (ring_mul R0 (e1 1) (e2 0))) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> chi1 g IN ring_carrier R0 /\ cc g IN ring_carrier R0 /\
                 matrix_action R0 rh g e1 =
                 SND(free_module R0 {j:num | j < dimindex(:2)}) (chi1 g) e1 /\
                 matrix_action R0 rh g e2 =
                 group_mul (FST(free_module R0 {j:num | j < dimindex(:2)}))
                   (SND(free_module R0 {j:num | j < dimindex(:2)}) (cc g) e1)
                   e2) /\
        (!g e. g IN group_carrier(galois_group(r,w) u) /\
               (!z. z IN ring_carrier w /\ ring_pow w z (p EXP N) = ring_1 w
                    ==> g z = ring_pow w z e)
               ==> chi1 g = ring_of_num R0 e) /\
        (!i. 1 <= i /\ i <= n
             ==> ring_unit r (v i) /\ x i IN ring_carrier w /\
                 ring_pow w (x i) (p EXP N) = u(v i) /\
                 a i IN ring_carrier R0) /\
        (!g k. g IN group_carrier(galois_group(r,w) u) /\
               (!i. 1 <= i /\ i <= n
                    ==> g(x i) = ring_mul w (ring_pow w zeta (k i)) (x i))
               ==> cc g = ring_sum R0 (1..n)
                            (\i. ring_mul R0 (ring_of_num R0 (k i)) (a i)))
        ==> ?B. hopf_order (r,w) u
                  (FST(free_module R0 {j:num | j < dimindex(:2)}))
                  (matrix_action R0 rh) B`,
  let K2_RING_HYP_TAC thl =
    W(fun (asl,w) ->
          let th = RING_RULE w in
          MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC thl)) in
  let K2_LOCAL_Q1 = prove
   (`!(R0:R ring) (e1:num->R) e2 dd (al:(num->R)->R) (be:(num->R)->R).
          e1 IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
          e2 IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
          dd IN ring_carrier R0 /\
          ring_mul R0 dd (ring_sub R0 (ring_mul R0 (e1 0) (e2 1))
                                      (ring_mul R0 (e1 1) (e2 0))) =
          ring_1 R0 /\
          (!P. al P = ring_mul R0 dd
                        (ring_sub R0 (ring_mul R0 (P 0) (e2 1))
                                     (ring_mul R0 (P 1) (e2 0)))) /\
          (!P. be P = ring_mul R0 dd
                        (ring_sub R0 (ring_mul R0 (e1 0) (P 1))
                                     (ring_mul R0 (e1 1) (P 0))))
          ==> (!P. P IN group_carrier(FST(free_module R0 {j:num | j < 2}))
                   ==> al P IN ring_carrier R0 /\ be P IN ring_carrier R0) /\
              (!P Q. P IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
                     Q IN group_carrier(FST(free_module R0 {j:num | j < 2}))
                     ==> al(group_mul (FST(free_module R0 {j:num | j < 2}))
                              P Q) =
                         ring_add R0 (al P) (al Q) /\
                         be(group_mul (FST(free_module R0 {j:num | j < 2}))
                              P Q) =
                         ring_add R0 (be P) (be Q)) /\
              (!P Q. P IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
                     Q IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
                     al P = al Q /\ be P = be Q
                     ==> P = Q) /\
              (!f c1 c2.
                  module_homomorphism R0
                    (free_module R0 {j:num | j < 2},
                     free_module R0 {j:num | j < 2}) f /\
                  c1 IN ring_carrier R0 /\ c2 IN ring_carrier R0 /\
                  f e1 = SND(free_module R0 {j:num | j < 2}) c1 e1 /\
                  f e2 = group_mul (FST(free_module R0 {j:num | j < 2}))
                           (SND(free_module R0 {j:num | j < 2}) c2 e1) e2
                  ==> !P. P IN
                          group_carrier(FST(free_module R0 {j:num | j < 2}))
                          ==> f P IN
                              group_carrier
                                (FST(free_module R0 {j:num | j < 2})) /\
                              al(f P) = ring_add R0 (ring_mul R0 (al P) c1)
                                                    (ring_mul R0 (be P) c2) /\
                              be(f P) = be P)`,
    REPEAT GEN_TAC THEN INTRO_TAC "he1 he2 hdd hdet hal hbe" THEN
    REMOVE_THEN "hal" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "hbe" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `!P:num->R. P IN group_carrier(FST(free_module R0 {j:num | j < 2})) <=>
                 P IN EXTENSIONAL {j:num | j < 2} /\
                 P 0 IN ring_carrier R0 /\ P 1 IN ring_carrier R0`
    (LABEL_TAC "inM") THENL
     [GEN_TAC THEN REWRITE_TAC[CARRIER_FREE_MODULE] THEN
      REWRITE_TAC[MATCH_MP FINITE_RESTRICT (SPEC `2:num` FINITE_NUMSEG_LT)] THEN
      REWRITE_TAC[IN_ELIM_THM; MESON[IN]
       `!s (f:num->R). EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
      SMT_TAC[ARITH_RULE `!i:num. i < 2 <=> i = 0 \/ i = 1`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P Q:num->R.
        P IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
        Q IN group_carrier(FST(free_module R0 {j:num | j < 2}))
        ==> (P = Q <=> P 0 = Q 0 /\ P 1 = Q 1)`
    (LABEL_TAC "eqM") THENL
     [REPEAT GEN_TAC THEN USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_EXTENSIONAL; IN_ELIM_THM] THEN STRIP_TAC THEN
      EQ_TAC THENL [SIMP_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `(i:num) = 0` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(i:num) = 1` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[ARITH_RULE `~((i:num) = 0) /\ ~(i = 1) ==> ~(i < 2)`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!P Q:num->R i. i < 2
            ==> group_mul (FST(free_module R0 {j:num | j < 2})) P Q i =
                ring_add R0 (P i) (Q i)) /\
      (!c (P:num->R) i. i < 2
            ==> SND(free_module R0 {j:num | j < 2}) c P i =
                ring_mul R0 c (P i))`
    (CONJUNCTS_THEN2 (LABEL_TAC "cadd") (LABEL_TAC "csmul")) THENL
     [REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e1:num->R) 0 IN ring_carrier R0 /\ e1 1 IN ring_carrier R0 /\
      (e2:num->R) 0 IN ring_carrier R0 /\ e2 1 IN ring_carrier R0`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "inM" (fun th ->
        MP_TAC(SPEC `e1:num->R` th) THEN MP_TAC(SPEC `e2:num->R` th)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!c (P:num->R). c IN ring_carrier R0 /\
          P IN group_carrier(FST(free_module R0 {j:num | j < 2}))
          ==> SND(free_module R0 {j:num | j < 2}) c P IN
              group_carrier(FST(free_module R0 {j:num | j < 2}))) /\
      (!P Q:num->R.
          P IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
          Q IN group_carrier(FST(free_module R0 {j:num | j < 2}))
          ==> group_mul (FST(free_module R0 {j:num | j < 2})) P Q IN
              group_carrier(FST(free_module R0 {j:num | j < 2})))`
    (CONJUNCTS_THEN2 (LABEL_TAC "smulM") (LABEL_TAC "addM")) THENL
     [CONJ_TAC THENL
       [MATCH_ACCEPT_TAC(MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
         [`R0:R ring`; `FST(free_module (R0:R ring) {j:num | j < 2})`;
          `SND(free_module (R0:R ring) {j:num | j < 2})`] MODULE_SMUL))
         (ISPECL [`R0:R ring`; `{j:num | j < 2}`] MODULE_FREE_MODULE));
        REWRITE_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [(* in the carrier *)
      GEN_TAC THEN USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_SUB];
      (* additive *)
      REPEAT GEN_TAC THEN USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN
      USE_THEN "cadd" (fun th ->
        SIMP_TAC[th; ARITH_RULE `(0:num) < 2 /\ (1:num) < 2`]) THEN
      CONJ_TAC THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
      (* separating *)
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "q1") (LABEL_TAC "q2")))) THEN
      USE_THEN "eqM" (fun th -> W(fun (asl,w) ->
        MP_TAC(SPECL [lhs w; rhs w] th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ASSUME `(P:num->R) IN
                     group_carrier(FST(free_module R0 {j:num | j < 2}))`) THEN
      MP_TAC(ASSUME `(Q:num->R) IN
                     group_carrier(FST(free_module R0 {j:num | j < 2}))`) THEN
      USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT STRIP_TAC THEN
      REMOVE_THEN "q2" MP_TAC THEN REMOVE_THEN "q1" MP_TAC THEN
      MP_TAC(ASSUME
       `ring_mul R0 dd (ring_sub R0 (ring_mul R0 ((e1:num->R) 0) (e2 1))
                                    (ring_mul R0 (e1 1) ((e2:num->R) 0))) =
        ring_1 R0`) THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
      (* the module homomorphism *)
      MAP_EVERY X_GEN_TAC [`f:(num->R)->(num->R)`; `c1:R`; `c2:R`] THEN
      INTRO_TAC "hf hc1 hc2 hfe1 hfe2" THEN
      SUBGOAL_THEN
       `(!a x. a IN ring_carrier R0 /\
               x IN group_carrier(FST(free_module R0 {j:num | j < 2}))
               ==> (f:(num->R)->(num->R))
                     (SND(free_module R0 {j:num | j < 2}) a x) =
                   SND(free_module R0 {j:num | j < 2}) a (f x)) /\
        (!x y. x IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
               y IN group_carrier(FST(free_module R0 {j:num | j < 2}))
               ==> f(group_mul (FST(free_module R0 {j:num | j < 2})) x y) =
                   group_mul (FST(free_module R0 {j:num | j < 2}))
                     (f x) (f y)) /\
        (!x. x IN group_carrier(FST(free_module R0 {j:num | j < 2}))
             ==> f x IN group_carrier(FST(free_module R0 {j:num | j < 2})))`
      (CONJUNCTS_THEN2 (LABEL_TAC "fsm") (CONJUNCTS_THEN2 (LABEL_TAC "fadd")
        (LABEL_TAC "fin"))) THENL
       [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`R0:R ring`; `FST(free_module (R0:R ring) {j:num | j < 2})`;
          `SND(free_module (R0:R ring) {j:num | j < 2})`;
          `FST(free_module (R0:R ring) {j:num | j < 2})`;
          `SND(free_module (R0:R ring) {j:num | j < 2})`;
          `f:(num->R)->(num->R)`] MODULE_HOMOMORPHISM_SMUL)) THEN
        MP_TAC(REWRITE_RULE[PAIR] (ISPECL
         [`R0:R ring`; `FST(free_module (R0:R ring) {j:num | j < 2})`;
          `SND(free_module (R0:R ring) {j:num | j < 2})`;
          `FST(free_module (R0:R ring) {j:num | j < 2})`;
          `SND(free_module (R0:R ring) {j:num | j < 2})`;
          `f:(num->R)->(num->R)`] MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM))
        THEN REWRITE_TAC[ASSUME
         `module_homomorphism R0
            (free_module R0 {j:num | j < 2},free_module R0 {j:num | j < 2})
            (f:(num->R)->(num->R))`] THEN
        REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `P:num->R` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(P:num->R) 0 IN ring_carrier R0 /\ P 1 IN ring_carrier R0`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "inM" (fun th -> MP_TAC(SPEC `P:num->R` th)) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC
       `aP = ring_mul R0 dd (ring_sub R0 (ring_mul R0 ((P:num->R) 0) (e2 1))
                                         (ring_mul R0 (P 1) ((e2:num->R) 0)))`
      THEN
      ABBREV_TAC
       `bP = ring_mul R0 dd (ring_sub R0 (ring_mul R0 ((e1:num->R) 0) (P 1))
                                         (ring_mul R0 (e1 1) ((P:num->R) 0)))`
      THEN
      SUBGOAL_THEN `(aP:R) IN ring_carrier R0 /\ (bP:R) IN ring_carrier R0`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY EXPAND_TAC ["aP"; "bP"] THEN ASM_SIMP_TAC[RING_MUL; RING_SUB];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `SND(free_module R0 {j:num | j < 2}) aP (e1:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2})) /\
        SND(free_module R0 {j:num | j < 2}) bP (e2:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2})) /\
        SND(free_module R0 {j:num | j < 2}) c1 (e1:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2})) /\
        SND(free_module R0 {j:num | j < 2}) c2 (e1:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN USE_THEN "smulM" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `P = group_mul (FST(free_module R0 {j:num | j < 2}))
              (SND(free_module R0 {j:num | j < 2}) aP (e1:num->R))
              (SND(free_module R0 {j:num | j < 2}) bP (e2:num->R))`
      (LABEL_TAC "dec") THENL
       [USE_THEN "eqM" (fun th -> W(fun (asl,w) ->
          MP_TAC(SPECL [lhs w; rhs w] th))) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "addM" MATCH_MP_TAC THEN CONJ_TAC THEN
            FIRST_ASSUM ACCEPT_TAC];
          DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "cadd" (fun th1 -> USE_THEN "csmul" (fun th2 ->
          SIMP_TAC[th1; th2; ARITH_RULE `(0:num) < 2 /\ (1:num) < 2`])) THEN
        MAP_EVERY EXPAND_TAC ["aP"; "bP"] THEN
        MP_TAC(ASSUME
         `ring_mul R0 dd (ring_sub R0 (ring_mul R0 ((e1:num->R) 0) (e2 1))
                                      (ring_mul R0 (e1 1) ((e2:num->R) 0))) =
          ring_1 R0`) THEN
        W(fun (asl,w) -> let th = RING_RULE w in
          MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:(num->R)->(num->R)) P =
        group_mul (FST(free_module R0 {j:num | j < 2}))
          (SND(free_module R0 {j:num | j < 2}) aP
             (SND(free_module R0 {j:num | j < 2}) c1 e1))
          (SND(free_module R0 {j:num | j < 2}) bP
             (group_mul (FST(free_module R0 {j:num | j < 2}))
                (SND(free_module R0 {j:num | j < 2}) c2 e1) e2))`
      SUBST1_TAC THENL
       [USE_THEN "dec" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
        THEN USE_THEN "fadd" (fun th -> SIMP_TAC[th; ASSUME
         `SND(free_module R0 {j:num | j < 2}) aP (e1:num->R) IN
          group_carrier(FST(free_module R0 {j:num | j < 2}))`; ASSUME
         `SND(free_module R0 {j:num | j < 2}) bP (e2:num->R) IN
          group_carrier(FST(free_module R0 {j:num | j < 2}))`]) THEN
        USE_THEN "fsm" (fun th -> SIMP_TAC[th;
          ASSUME `(aP:R) IN ring_carrier R0`;
          ASSUME `(bP:R) IN ring_carrier R0`;
          ASSUME `(e1:num->R) IN
                  group_carrier(FST(free_module R0 {j:num | j < 2}))`;
          ASSUME `(e2:num->R) IN
                  group_carrier(FST(free_module R0 {j:num | j < 2}))`]) THEN
        REWRITE_TAC[ASSUME `(f:(num->R)->(num->R)) e1 =
                            SND(free_module R0 {j:num | j < 2}) c1 e1`;
                    ASSUME `(f:(num->R)->(num->R)) e2 =
                            group_mul (FST(free_module R0 {j:num | j < 2}))
                              (SND(free_module R0 {j:num | j < 2}) c2 e1) e2`];
        ALL_TAC] THEN
      REMOVE_THEN "hfe1" (K ALL_TAC) THEN REMOVE_THEN "hfe2" (K ALL_TAC) THEN
      CONJ_TAC THENL
       [REPEAT(FIRST [USE_THEN "addM" MATCH_MP_TAC THEN CONJ_TAC;
                      USE_THEN "smulM" MATCH_MP_TAC THEN CONJ_TAC;
                      FIRST_ASSUM ACCEPT_TAC]);
        ALL_TAC] THEN
      USE_THEN "cadd" (fun th1 -> USE_THEN "csmul" (fun th2 ->
        SIMP_TAC[th1; th2; ARITH_RULE `(0:num) < 2 /\ (1:num) < 2`])) THEN
      MAP_EVERY EXPAND_TAC ["aP"; "bP"] THEN
      MP_TAC(ASSUME
       `ring_mul R0 dd (ring_sub R0 (ring_mul R0 ((e1:num->R) 0) (e2 1))
                                    (ring_mul R0 (e1 1) ((e2:num->R) 0))) =
        ring_1 R0`) THEN
      W(fun (asl,w) -> let th = RING_RULE w in
        MATCH_ACCEPT_TAC th ORELSE
          (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]))]) in
  let K2_LOCAL_Q2 = prove
   (`!(R0:R ring) p N.
          prime p /\ FINITE(ring_carrier R0) /\
          ring_of_num R0 (p EXP N) = ring_0 R0
          ==> ?mm (psi:num->R->num).
                (!l y. 1 <= l /\ l <= mm /\ y IN ring_carrier R0
                       ==> psi l y < p EXP N) /\
                (!l y z. 1 <= l /\ l <= mm /\
                         y IN ring_carrier R0 /\ z IN ring_carrier R0
                         ==> psi l (ring_add R0 y z) =
                             (psi l y + psi l z) MOD (p EXP N)) /\
                (!y z. y IN ring_carrier R0 /\ z IN ring_carrier R0 /\
                       (!l. 1 <= l /\ l <= mm ==> psi l y = psi l z)
                       ==> y = z) /\
                (!l k y. 1 <= l /\ l <= mm /\ y IN ring_carrier R0
                         ==> psi l (ring_mul R0 (ring_of_num R0 k) y) =
                             (k * psi l y) MOD (p EXP N)) /\
                (!l (s:num->bool) f.
                     1 <= l /\ l <= mm /\ FINITE s /\
                     (!i. i IN s ==> f i IN ring_carrier R0)
                     ==> psi l (ring_sum R0 s f) =
                         (nsum s (\i. psi l (f i))) MOD (p EXP N))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group(R0:R ring)`; `p:num`; `N:num`]
      FINITE_ABELIAN_GROUP_PRIME_POWER_CHARACTERS) THEN
    ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `y:R` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_POW_RING_ADDITIVE_GROUP; RING_MUL_LZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `mm:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `psi:num->R->num` THEN
    INTRO_TAC "psilt psiadd psisep" THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "psisep" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!l. 1 <= l /\ l <= mm ==> (psi:num->R->num) l (ring_0 R0) = 0`
    (LABEL_TAC "psi0") THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      USE_THEN "psiadd" (MP_TAC o SPECL
        [`l:num`; `ring_0(R0:R ring)`; `ring_0(R0:R ring)`]) THEN
      USE_THEN "psilt" (MP_TAC o SPECL [`l:num`; `ring_0(R0:R ring)`]) THEN
      REWRITE_TAC[RING_0; ASSUME `1 <= (l:num) /\ l <= mm`;
                  MATCH_MP RING_ADD_LZERO (ISPEC `R0:R ring` RING_0)] THEN
      SPEC_TAC(`(psi:num->R->num) l (ring_0 R0)`,`t:num`) THEN
      X_GEN_TAC `t:num` THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(p EXP N) divides t` MP_TAC THENL
       [MATCH_MP_TAC(NUMBER_RULE
         `!t q:num. (t + t == t) (mod q) ==> q divides t`) THEN
        REWRITE_TAC[CONG; MATCH_MP MOD_LT (ASSUME `t < p EXP N`)] THEN
        FIRST_ASSUM(ACCEPT_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `t:num`));
        DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
        UNDISCH_TAC `t < p EXP N` THEN ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN X_GEN_TAC `y:R` THEN STRIP_TAC THENL
       [REWRITE_TAC[ring_of_num; MULT_CLAUSES; MOD_0] THEN
        ASM_SIMP_TAC[RING_MUL_LZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul R0 (ring_of_num R0 (SUC k)) y =
        ring_add R0 (ring_mul R0 (ring_of_num R0 k) y) (y:R)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_of_num] THEN
        MATCH_MP_TAC(RING_RULE
         `!r a x:A. a IN ring_carrier r /\ x IN ring_carrier r
                    ==> ring_mul r (ring_add r a (ring_1 r)) x =
                        ring_add r (ring_mul r a x) x`) THEN
        ASM_REWRITE_TAC[RING_OF_NUM];
        ALL_TAC] THEN
      USE_THEN "psiadd" (fun th -> ASM_SIMP_TAC[th; RING_MUL; RING_OF_NUM]) THEN
      MP_TAC(SPECL [`k * (psi:num->R->num) l y`; `(psi:num->R->num) l (y:R)`;
                    `p EXP N`] MOD_ADD_MOD) THEN
      SUBGOAL_THEN `((psi:num->R->num) l y) MOD (p EXP N) = psi l y`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN USE_THEN "psilt" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES];
      GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      DISCH_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [REWRITE_TAC[RING_SUM_CLAUSES; NSUM_CLAUSES; MOD_0] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
      X_GEN_TAC `f:num->R` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_CLAUSES; NSUM_CLAUSES] THEN
      USE_THEN "psiadd" (fun th -> ASM_SIMP_TAC[th; RING_SUM]) THEN
      MP_TAC(SPECL [`(psi:num->R->num) l ((f:num->R) x)`;
                    `nsum s (\i. (psi:num->R->num) l ((f:num->R) i))`;
                    `p EXP N`] MOD_ADD_MOD) THEN
      SUBGOAL_THEN
       `((psi:num->R->num) l ((f:num->R) x)) MOD (p EXP N) = psi l (f x)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN USE_THEN "psilt" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]]) in
  let K2_LOCAL_Q3 = prove
   (`!(w:W ring) (R0:R ring) zeta q mm (psi:num->R->num).
          zeta IN ring_carrier w /\ ring_pow w zeta q = ring_1 w /\
          (!l y z. 1 <= l /\ l <= mm /\
                   y IN ring_carrier R0 /\ z IN ring_carrier R0
                   ==> psi l (ring_add R0 y z) = (psi l y + psi l z) MOD q) /\
          (!l k y. 1 <= l /\ l <= mm /\ y IN ring_carrier R0
                   ==> psi l (ring_mul R0 (ring_of_num R0 k) y) =
                       (k * psi l y) MOD q) /\
          (!l (s:num->bool) f.
               1 <= l /\ l <= mm /\ FINITE s /\
               (!i. i IN s ==> f i IN ring_carrier R0)
               ==> psi l (ring_sum R0 s f) = (nsum s (\i. psi l (f i))) MOD q)
          ==> (!l y z. 1 <= l /\ l <= mm /\
                       y IN ring_carrier R0 /\ z IN ring_carrier R0
                       ==> ring_pow w zeta (psi l (ring_add R0 y z)) =
                           ring_mul w (ring_pow w zeta (psi l y))
                                      (ring_pow w zeta (psi l z))) /\
              (!l k y. 1 <= l /\ l <= mm /\ y IN ring_carrier R0
                       ==> ring_pow w zeta
                             (psi l (ring_mul R0 (ring_of_num R0 k) y)) =
                           ring_pow w zeta (k * psi l y)) /\
              (!l (s:num->bool) f.
                   1 <= l /\ l <= mm /\ FINITE s /\
                   (!i. i IN s ==> f i IN ring_carrier R0)
                   ==> ring_pow w zeta (psi l (ring_sum R0 s f)) =
                       ring_product w s (\i. ring_pow w zeta (psi l (f i))))`,
    REPEAT GEN_TAC THEN INTRO_TAC "hz hq hadd hmul hsum" THEN
    SUBGOAL_THEN `!k. ring_pow w (zeta:W) (k MOD q) = ring_pow w zeta k`
    (LABEL_TAC "zm") THENL
     [GEN_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_PRODUCT_NSUM]]) in
  let K2_LOCAL_Q4 = prove
   (`!(r:A ring) (w:W ring) u x v q s t.
          ring_homomorphism(r,w) u /\ x IN ring_carrier w /\ ring_unit r v /\
          ring_pow w x q = u v /\ s < q /\ t < q
          ==> ring_pow w x ((s + t) MOD q) =
              ring_mul w (if s + t < q then ring_1 w else u(ring_inv r v))
                         (ring_mul w (ring_pow w x s) (ring_pow w x t))`,
    REPEAT GEN_TAC THEN INTRO_TAC "hu hx hv hxq hs ht" THEN
    SUBGOAL_THEN
     `(!b. b IN ring_carrier r ==> (u:A->W) b IN ring_carrier w) /\
      v IN ring_carrier r /\ ring_inv r v IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "hu" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism])
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_ADD_CASES] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL; RING_POW; RING_POW_ADD] THEN
    SUBGOAL_THEN
     `ring_mul w (ring_pow w (x:W) s) (ring_pow w x t) =
      ring_mul w (ring_pow w x ((s + t) - q)) ((u:A->W) v)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
      SUBGOAL_THEN `(s:num) + t = ((s + t) - q) + q`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUB_ADD THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul w ((u:A->W)(ring_inv r v)) (u v) = ring_1 w`
    MP_TAC THENL
     [MP_TAC(ISPECL [`ring_inv r (v:A)`; `v:A`] (MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`))) THEN
      ASM_SIMP_TAC[RING_MUL_LINV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)];
      ALL_TAC] THEN
    K2_RING_HYP_TAC[RING_POW]) in
  REWRITE_TAC[DIMINDEX_2] THEN REPEAT GEN_TAC THEN
  INTRO_TAC "hu hw hp hfin hq hz hord mat he1 he2 hdet act cyc fam kum" THEN
  (* ---------- basic facts ---------- *)
  SUBGOAL_THEN
   `integral_domain(w:W ring) /\ ~(ring_1 w = ring_0 w) /\
    ~(p = 0) /\ ~(p EXP N = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_NONTRIVIAL; EXP_EQ_0;
                 PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!b. b IN ring_carrier r ==> (u:A->W) b IN ring_carrier w) /\
    (u:A->W)(ring_1 r) = ring_1 w`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hu" (fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    USE_THEN "hu" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow w (zeta:W) (p EXP N) = ring_1 w` ASSUME_TAC THENL
   [USE_THEN "hord" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[RING_POW_RING_ORDER; ASSUME `(zeta:W) IN ring_carrier w`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(zeta = ring_0 (w:W ring)) /\
    (!k. ring_pow w (zeta:W) (k MOD (p EXP N)) = ring_pow w zeta k) /\
    integral_element (r,w) (u:A->W) zeta`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zm")
    ASSUME_TAC)) THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_THEN(fun th ->
        UNDISCH_TAC `ring_pow w (zeta:W) (p EXP N) = ring_1 w` THEN
        REWRITE_TAC[th; RING_POW_ZERO]) THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_POW_MOD_ORDER_GEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`p EXP N`; `ring_1(r:A ring)`] THEN
      ASM_REWRITE_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n
        ==> (v:num->A) i IN ring_carrier r /\
            ring_inv r (v i) IN ring_carrier r /\
            ring_unit r (v i) /\
            ring_mul w ((u:A->W)(ring_inv r (v i))) (u(v i)) = ring_1 w /\
            (x:num->W) i IN ring_carrier w /\ ~(x i = ring_0 w) /\
            ring_pow w (x i) (p EXP N) = u(v i) /\
            integral_element (r,w) u (x i) /\
            (a:num->R) i IN ring_carrier R0`
  (LABEL_TAC "fam'") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
    SUBGOAL_THEN
     `(v:num->A) i IN ring_carrier r /\ ring_inv r (v i) IN ring_carrier r /\
      ring_mul r (ring_inv r (v i)) (v i) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_LINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul w ((u:A->W)(ring_inv r (v i))) (u((v:num->A) i)) = ring_1 w`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_inv r ((v:num->A) i)`; `(v:num->A) i`]
       (MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul w ((u:A->W)(ring_inv r (v i))) (u((v:num->A) i)) =
        ring_1 w` THEN
      UNDISCH_TAC
       `ring_pow w ((x:num->W) i) (p EXP N) = (u:A->W)((v:num->A) i)` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`p EXP N`; `(v:num->A) i`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* ---------- the characters psi (via Q2) and zeta^psi (Q3) ---------- *)
  MP_TAC(ISPECL [`R0:R ring`; `p:num`; `N:num`] K2_LOCAL_Q2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:num` (X_CHOOSE_THEN `psi:num->R->num`
    (CONJUNCTS_THEN2 (LABEL_TAC "psilt") (CONJUNCTS_THEN2
     (LABEL_TAC "psiadd") (CONJUNCTS_THEN2
     (LABEL_TAC "psisep" o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP] o
      ONCE_REWRITE_RULE[TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`])
     (CONJUNCTS_THEN2 (LABEL_TAC "psimul") (LABEL_TAC "psisum"))))))) THEN
  MP_TAC(ISPECL [`w:W ring`; `R0:R ring`; `zeta:W`; `p EXP N`; `mm:num`;
                 `psi:num->R->num`] K2_LOCAL_Q3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zadd") (CONJUNCTS_THEN2
      (LABEL_TAC "znum") (LABEL_TAC "zsum")))] THEN
  (* ---------- coordinates on M (Q1) ---------- *)
  ABBREV_TAC
   `dd = ring_inv R0 (ring_sub R0 (ring_mul R0 ((e1:num->R) 0) (e2 1))
                                  (ring_mul R0 (e1 1) ((e2:num->R) 0)))` THEN
  ABBREV_TAC
   `al = \P:num->R. ring_mul R0 dd
           (ring_sub R0 (ring_mul R0 (P 0) ((e2:num->R) 1))
                        (ring_mul R0 (P 1) (e2 0)))` THEN
  ABBREV_TAC
   `be = \P:num->R. ring_mul R0 dd
           (ring_sub R0 (ring_mul R0 ((e1:num->R) 0) (P 1))
                        (ring_mul R0 (e1 1) (P 0)))` THEN
  MP_TAC(ISPECL [`R0:R ring`; `e1:num->R`; `e2:num->R`; `dd:R`;
                 `al:(num->R)->R`; `be:(num->R)->R`] K2_LOCAL_Q1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["al"; "be"; "dd"] THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "albe") (CONJUNCTS_THEN2
    (LABEL_TAC "addalbe") (CONJUNCTS_THEN2
    (LABEL_TAC "sepalbe" o ONCE_REWRITE_RULE
      [TAUT `p /\ q /\ r /\ s ==> t <=> p /\ q /\ ~t ==> ~(r /\ s)`])
    (LABEL_TAC "linM")))) THEN
  (* ---------- the action ---------- *)
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
        ==> module_homomorphism R0
              (free_module R0 {j:num | j < 2},free_module R0 {j:num | j < 2})
              (matrix_action R0 (rh:(W->W)->R^2^2) g)`
  (LABEL_TAC "mhom") THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`R0:R ring`; `rh:(W->W)->R^2^2`; `g:W->W`]
     MODULE_HOMOMORPHISM_MATRIX_ACTION)) THEN
    USE_THEN "mat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g P. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          P IN group_carrier(FST(free_module R0 {j:num | j < 2}))
          ==> matrix_action R0 (rh:(W->W)->R^2^2) g P IN
              group_carrier(FST(free_module R0 {j:num | j < 2})) /\
              (al:(num->R)->R)(matrix_action R0 rh g P) =
              ring_add R0 (ring_mul R0 (al P) ((chi1:(W->W)->R) g))
                          (ring_mul R0 ((be:(num->R)->R) P)
                                       ((cc:(W->W)->R) g)) /\
              be(matrix_action R0 rh g P) = be P`
  (LABEL_TAC "mgP") THENL
   [MAP_EVERY X_GEN_TAC [`g:W->W`; `P:num->R`] THEN STRIP_TAC THEN
    USE_THEN "linM" (MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM;
      IMP_IMP] o SPECL [`matrix_action R0 (rh:(W->W)->R^2^2) g`;
                        `(chi1:(W->W)->R) g`; `(cc:(W->W)->R) g`]) THEN
    USE_THEN "act" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`)]) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "mhom" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ---------- Galois data of one g ---------- *)
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
        ==> ?e. g zeta = ring_pow w (zeta:W) e /\
                (chi1:(W->W)->R) g = ring_of_num R0 e`
  (LABEL_TAC "gz") THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `g:W->W`; `zeta:W`;
                   `p EXP N`] GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (LABEL_TAC "ge")) THEN
    EXISTS_TAC `e:num` THEN CONJ_TAC THENL
     [USE_THEN "ge" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cyc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,w) (u:A->W))
        ==> ?k. (!i. 1 <= i /\ i <= n
                     ==> g((x:num->W) i) =
                         ring_mul w (ring_pow w (zeta:W) (k i)) (x i)) /\
                (cc:(W->W)->R) g =
                ring_sum R0 (1..n)
                  (\i. ring_mul R0 (ring_of_num R0 (k i)) ((a:num->R) i))`
  (LABEL_TAC "gx") THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= n
          ==> ?k. (g:W->W)((x:num->W) i) =
                  ring_mul w (ring_pow w (zeta:W) k) (x i)`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_KUMMER_EXPONENT_EXISTS THEN
      EXISTS_TAC `p EXP N` THEN
      USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
        MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `w:W ring`] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_TAC `k:num->num` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      EXISTS_TAC `k:num->num` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "kum" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* ---------- the Kummer coordinates kf and the carries cf ---------- *)
  ABBREV_TAC
   `kf = \l (P:num->R).
      ring_mul w (ring_pow w (zeta:W) ((psi:num->R->num) l
                                         ((al:(num->R)->R) P)))
        (ring_product w (1..n)
          (\i. ring_pow w ((x:num->W) i)
                 (psi l (ring_mul R0 ((a:num->R) i)
                                     ((be:(num->R)->R) P)))))` THEN
  ABBREV_TAC
   `cf = \l (y:R) (z:R).
      ring_product r (1..n)
        (\i. if (psi:num->R->num) l (ring_mul R0 ((a:num->R) i) y) +
                psi l (ring_mul R0 (a i) z) < p EXP N
             then ring_1 r else ring_inv r ((v:num->A) i))` THEN
  SUBGOAL_THEN
   `!l (P:num->R).
        1 <= l /\ l <= mm /\
        P IN group_carrier(FST(free_module R0 {j:num | j < 2}))
        ==> integral_element (r,w) (u:A->W) ((kf:num->(num->R)->W) l P)`
  (LABEL_TAC "kfint") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `P:num->R`] THEN STRIP_TAC THEN
    EXPAND_TAC "kf" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_ELEMENT_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGRAL_ELEMENT_PRODUCT THEN
      ASM_REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_POW THEN
      USE_THEN "fam'" (fun th -> ASM_SIMP_TAC[th])];
    ALL_TAC] THEN
  (* multiplicativity *)
  SUBGOAL_THEN
   `!l (P:num->R) Q.
        l IN 1..mm /\
        P IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
        Q IN group_carrier(FST(free_module R0 {j:num | j < 2}))
        ==> (kf:num->(num->R)->W) l
              (group_mul (FST(free_module R0 {j:num | j < 2})) P Q) =
            ring_mul w ((u:A->W)((cf:num->R->R->A) l
                           ((be:(num->R)->R) P) (be Q)))
              (ring_mul w (kf l P) (kf l Q))`
  (LABEL_TAC "kfmul") THENL
   [REWRITE_TAC[IN_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `P:num->R`; `Q:num->R`] THEN STRIP_TAC THEN
    USE_THEN "albe" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(P:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(Q:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`))) THEN
    USE_THEN "addalbe" (fun th -> MP_TAC(MATCH_MP th (CONJ
      (ASSUME `(P:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`)
      (ASSUME `(Q:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`)))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["kf"; "cf"] THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "zadd" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN
     `ring_product w (1..n)
        (\i. ring_pow w ((x:num->W) i) ((psi:num->R->num) l
               (ring_mul R0 ((a:num->R) i)
                  (ring_add R0 ((be:(num->R)->R) P) (be Q))))) =
      ring_mul w
        (ring_product w (1..n)
          (\i. if psi l (ring_mul R0 (a i) (be P)) +
                  psi l (ring_mul R0 (a i) (be Q)) < p EXP N
               then ring_1 w else (u:A->W)(ring_inv r ((v:num->A) i))))
        (ring_mul w
          (ring_product w (1..n)
            (\i. ring_pow w (x i) (psi l (ring_mul R0 (a i) (be P)))))
          (ring_product w (1..n)
            (\i. ring_pow w (x i) (psi l (ring_mul R0 (a i) (be Q))))))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_product w (1..n)
          (\i. ring_mul w
                 (if (psi:num->R->num) l
                       (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P)) +
                     psi l (ring_mul R0 (a i) (be Q)) < p EXP N
                  then ring_1 w else (u:A->W)(ring_inv r ((v:num->A) i)))
                 (ring_mul w
                   (ring_pow w ((x:num->W) i)
                      (psi l (ring_mul R0 (a i) (be P))))
                   (ring_pow w (x i) (psi l (ring_mul R0 (a i) (be Q))))))`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        ASM_SIMP_TAC[RING_ADD_LDISTRIB] THEN
        USE_THEN "psiadd" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
        MATCH_MP_TAC K2_LOCAL_Q4 THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN USE_THEN "psilt" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`w:W ring`;
          `\i. if (psi:num->R->num) l
                    (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P)) +
                  psi l (ring_mul R0 (a i) (be Q)) < p EXP N
               then ring_1 w else (u:A->W)(ring_inv r ((v:num->A) i))`;
          `\i. ring_mul w
                 (ring_pow w ((x:num->W) i)
                    ((psi:num->R->num) l (ring_mul R0 ((a:num->R) i)
                                            ((be:(num->R)->R) P))))
                 (ring_pow w (x i) (psi l (ring_mul R0 (a i) (be Q))))`;
          `1..n`] RING_PRODUCT_MUL) THEN
      MP_TAC(ISPECL [`w:W ring`;
          `\i. ring_pow w ((x:num->W) i)
                 ((psi:num->R->num) l (ring_mul R0 ((a:num->R) i)
                                         ((be:(num->R)->R) P)))`;
          `\i. ring_pow w ((x:num->W) i)
                 ((psi:num->R->num) l (ring_mul R0 ((a:num->R) i)
                                         ((be:(num->R)->R) Q)))`;
          `1..n`] RING_PRODUCT_MUL) THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r ==> s) ==> (p ==> q) ==> r ==> s`)
      THEN CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        ASM_SIMP_TAC[RING_POW];
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
      ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        ASM_SIMP_TAC[RING_POW; RING_MUL] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_1];
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:A->W)(ring_product r (1..n)
        (\i. if (psi:num->R->num) l
                  (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P)) +
                psi l (ring_mul R0 (a i) (be Q)) < p EXP N
             then ring_1 r else ring_inv r ((v:num->A) i))) =
      ring_product w (1..n)
        (\i. if psi l (ring_mul R0 (a i) (be P)) +
                psi l (ring_mul R0 (a i) (be Q)) < p EXP N
             then ring_1 w else u(ring_inv r (v i)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`\i. if (psi:num->R->num) l
                  (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P)) +
                psi l (ring_mul R0 (a i) (be Q)) < p EXP N
             then ring_1 r else ring_inv r ((v:num->A) i)`; `1..n`]
       (MATCH_MP RING_HOMOMORPHISM_PRODUCT
         (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`))) THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_1];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[o_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c d e:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c (ring_mul r d e)) =
            ring_mul r c (ring_mul r (ring_mul r a d) (ring_mul r b e))`) THEN
    ASM_SIMP_TAC[RING_POW; RING_PRODUCT];
    ALL_TAC] THEN
  (* equivariance *)
  SUBGOAL_THEN
   `!l g (P:num->R).
        l IN 1..mm /\ g IN group_carrier(galois_group(r,w) (u:A->W)) /\
        P IN group_carrier(FST(free_module R0 {j:num | j < 2}))
        ==> (kf:num->(num->R)->W) l
              (matrix_action R0 (rh:(W->W)->R^2^2) g P) =
            g(kf l P)`
  (LABEL_TAC "kfeq") THENL
   [REWRITE_TAC[IN_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `g:W->W`; `P:num->R`] THEN STRIP_TAC THEN
    USE_THEN "mgP" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
      (ASSUME `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`)
      (ASSUME `(P:num->R) IN
                group_carrier(FST(free_module R0 {j:num | j < 2}))`)))) THEN
    USE_THEN "albe" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(P:num->R) IN
                group_carrier(FST(free_module R0 {j:num | j < 2}))`))) THEN
    USE_THEN "gz" (fun th -> X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME
        `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`))) THEN
    USE_THEN "gx" (fun th -> X_CHOOSE_THEN `k:num->num`
      (CONJUNCTS_THEN2 (LABEL_TAC "gxk") ASSUME_TAC)
      (MATCH_MP th (ASSUME
        `(g:W->W) IN group_carrier(galois_group(r,w) (u:A->W))`))) THEN
    SUBGOAL_THEN `ring_homomorphism(w,w) (g:W->W)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      ALL_TAC] THEN
    EXPAND_TAC "kf" THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[] THEN
    (* the right-hand side *)
    SUBGOAL_THEN
     `(g:W->W)(ring_mul w
        (ring_pow w (zeta:W) ((psi:num->R->num) l ((al:(num->R)->R) P)))
        (ring_product w (1..n)
          (\i. ring_pow w ((x:num->W) i)
                 (psi l (ring_mul R0 ((a:num->R) i)
                                     ((be:(num->R)->R) P)))))) =
      ring_mul w (ring_pow w zeta (e * psi l (al P)))
        (ring_mul w
          (ring_product w (1..n)
            (\i. ring_pow w zeta
                   ((k:num->num) i * psi l (ring_mul R0 (a i) (be P)))))
          (ring_product w (1..n)
            (\i. ring_pow w (x i) (psi l (ring_mul R0 (a i) (be P))))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                     (ASSUME `ring_homomorphism(w:W ring,w) (g:W->W)`);
                    MATCH_MP RING_HOMOMORPHISM_POW
                     (ASSUME `ring_homomorphism(w:W ring,w) (g:W->W)`);
                    RING_POW; RING_PRODUCT; RING_POW_POW] THEN
      AP_TERM_TAC THEN
      MP_TAC(BETA_RULE(ISPECL [`w:W ring`; `w:W ring`; `g:W->W`; `1..n`;
          `x:num->W`;
          `\i. (psi:num->R->num) l (ring_mul R0 ((a:num->R) i)
                                      ((be:(num->R)->R) P))`]
        RING_HOMOMORPHISM_PRODUCT_POW)) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
       [USE_THEN "fam'" (fun th -> SIMP_TAC[th]); DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_product w (1..n)
          (\i. ring_mul w
                 (ring_pow w (zeta:W)
                   ((k:num->num) i * (psi:num->R->num) l
                      (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P))))
                 (ring_pow w ((x:num->W) i)
                   (psi l (ring_mul R0 (a i) (be P)))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        USE_THEN "gxk" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`)]) THEN
        ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW];
        MATCH_MP_TAC RING_PRODUCT_MUL THEN REWRITE_TAC[FINITE_NUMSEG] THEN
        REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        ASM_SIMP_TAC[RING_POW]];
      ALL_TAC] THEN
    (* the left-hand side *)
    SUBGOAL_THEN
     `ring_add R0 (ring_mul R0 ((al:(num->R)->R) P) (ring_of_num R0 e))
        (ring_mul R0 ((be:(num->R)->R) P)
          (ring_sum R0 (1..n)
            (\i. ring_mul R0 (ring_of_num R0 ((k:num->num) i))
                             ((a:num->R) i)))) =
      ring_add R0 (ring_mul R0 (ring_of_num R0 e) (al P))
        (ring_sum R0 (1..n)
          (\i. ring_mul R0 (ring_of_num R0 (k i))
                           (ring_mul R0 (a i) (be P))))`
    SUBST1_TAC THENL
     [BINOP_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_OF_NUM];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL [`R0:R ring`;
        `\i. ring_mul R0 (ring_of_num R0 ((k:num->num) i)) ((a:num->R) i)`;
        `(be:(num->R)->R) P`; `1..n`] RING_SUM_LMUL)) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
      K2_RING_HYP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_SUM] THEN
    SUBGOAL_THEN
     `ring_pow w (zeta:W) ((psi:num->R->num) l
        (ring_sum R0 (1..n)
          (\i. ring_mul R0 (ring_of_num R0 ((k:num->num) i))
                  (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P))))) =
      ring_product w (1..n)
        (\i. ring_pow w zeta (k i * psi l (ring_mul R0 (a i) (be P))))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_product w (1..n)
          (\i. ring_pow w (zeta:W) ((psi:num->R->num) l
                 (ring_mul R0 (ring_of_num R0 ((k:num->num) i))
                    (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P)))))` THEN
      CONJ_TAC THENL
       [USE_THEN "zsum" (MATCH_MP_TAC o BETA_RULE o ISPECL
         [`l:num`; `1..n`;
          `\i. ring_mul R0 (ring_of_num R0 ((k:num->num) i))
                  (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) P))`]) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
        MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
        USE_THEN "znum" (fun th -> ASM_SIMP_TAC[th; RING_MUL])];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_PRODUCT];
    ALL_TAC] THEN
  (* separation *)
  SUBGOAL_THEN
   `!(P:num->R) Q.
        P IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
        Q IN group_carrier(FST(free_module R0 {j:num | j < 2})) /\
        (be:(num->R)->R) P = be Q /\
        (!l. l IN 1..mm ==> (kf:num->(num->R)->W) l P = kf l Q)
        ==> P = Q`
  (LABEL_TAC "kfsep") THENL
   [REWRITE_TAC[IN_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`P:num->R`; `Q:num->R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kfe")))) THEN
    USE_THEN "albe" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(P:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(Q:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`))) THEN
    SUBGOAL_THEN `(al:(num->R)->R) P = al Q` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "psisep" (fun th -> MP_TAC(MATCH_MP th (CONJ
        (ASSUME `(al:(num->R)->R) P IN ring_carrier R0`) (CONJ
        (ASSUME `(al:(num->R)->R) Q IN ring_carrier R0`)
        (ASSUME `~((al:(num->R)->R) P = al Q)`))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      USE_THEN "kfe" (fun th -> MP_TAC(MATCH_MP th (CONJ
        (ASSUME `1 <= (l:num)`) (ASSUME `(l:num) <= mm`)))) THEN
      EXPAND_TAC "kf" THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `~(ring_product w (1..n)
           (\i. ring_pow w ((x:num->W) i) ((psi:num->R->num) l
                  (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) Q)))) =
          ring_0 w)`
      ASSUME_TAC THENL
       [REWRITE_TAC[MATCH_MP INTEGRAL_DOMAIN_PRODUCT_EQ_0 (CONJ
          (ASSUME `integral_domain(w:W ring)`)
          (SPECL [`1:num`; `n:num`] FINITE_NUMSEG))] THEN
        REWRITE_TAC[NOT_EXISTS_THM; IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN
        STRIP_TAC THEN
        USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
          (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
        UNDISCH_TAC
         `ring_pow w ((x:num->W) i) ((psi:num->R->num) l
            (ring_mul R0 ((a:num->R) i) ((be:(num->R)->R) Q))) =
          ring_0 w` THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_RCANCEL_EQ; RING_POW; RING_PRODUCT] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((psi:num->R->num) l ((al:(num->R)->R) P) = psi l (al Q))`
      THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`w:W ring`; `zeta:W`] RING_POW_EQ_LT) THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN USE_THEN "psilt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "sepalbe" (fun th -> MP_TAC(MATCH_MP th (CONJ
      (ASSUME `(P:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`) (CONJ
      (ASSUME `(Q:num->R) IN
        group_carrier(FST(free_module R0 {j:num | j < 2}))`)
      (ASSUME `~((P:num->R) = Q)`))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* ---------- HOPF_ORDER_KUMMER_COORDINATES ---------- *)
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`;
                 `FST(free_module (R0:R ring) {j:num | j < 2})`;
                 `matrix_action (R0:R ring) (rh:(W->W)->R^2^2)`;
                 `ring_additive_group(R0:R ring)`; `be:(num->R)->R`;
                 `1..mm`; `kf:num->(num->R)->W`; `cf:num->R->R->A`]
    HOPF_ORDER_KUMMER_COORDINATES) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`R0:R ring`; `FST(free_module (R0:R ring) {j:num | j < 2})`;
      `SND(free_module (R0:R ring) {j:num | j < 2})`]
     MODULE_IMP_ABELIAN_GROUP)) THEN
    REWRITE_TAC[MODULE_FREE_MODULE];
    MATCH_MP_TAC FINITE_FREE_MODULE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`R0:R ring`; `FST(free_module (R0:R ring) {j:num | j < 2})`;
      `SND(free_module (R0:R ring) {j:num | j < 2})`;
      `FST(free_module (R0:R ring) {j:num | j < 2})`;
      `SND(free_module (R0:R ring) {j:num | j < 2})`;
      `matrix_action (R0:R ring) (rh:(W->W)->R^2^2) g`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
    USE_THEN "mhom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FINITE_NUMSEG];
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "kfint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN EXPAND_TAC "cf" THEN REWRITE_TAC[RING_PRODUCT];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The trace-dual transpose (Dedekind).                                      *)
(* ------------------------------------------------------------------------- *)

(* If Tr_R(b_i d_j) = delta_ij for a basis b of O over u(r), with R a finite *)
(* set of ring homomorphisms pairwise distinct on O, one of them fixing O,   *)
(* then sum_j b_j s(d_j) is 1 or 0 as s IN R fixes O or not: sum_{s IN R}    *)
(* s(y) e_s = y on O for e_s = sum_j b_j s(d_j), and Dedekind's independence *)
(* (RING_HOMOMORPHISMS_INDEPENDENT_SET).                                     *)

let RING_HOMOMORPHISMS_TRACE_DUAL_TRANSPOSE = prove
 (`!(r:A ring) (w:W ring) u O R n (b:num->W) d.
        integral_domain w /\ O subring_of w /\
        IMAGE u (ring_carrier r) SUBSET O /\ FINITE R /\
        (!s. s IN R
             ==> ring_homomorphism(w,w) s /\
                 !a. a IN ring_carrier r ==> s(u a) = u a) /\
        (!s s'. s IN R /\ s' IN R /\ (!y. y IN O ==> s y = s' y)
                ==> s = s') /\
        (?s. s IN R /\ !y. y IN O ==> s y = y) /\
        (!i. i < n ==> b i IN O /\ d i IN O) /\
        (!y. y IN O
             ==> ?z. (!i. i < n ==> z i IN ring_carrier r) /\
                     y = ring_sum w {i | i < n}
                           (\i. ring_mul w (u(z i)) (b i))) /\
        (!i j. i < n /\ j < n
               ==> ring_sum w R (\s. s(ring_mul w (b i) (d j))) =
                   if i = j then ring_1 w else ring_0 w)
        ==> !s. s IN R
                ==> ring_sum w {j | j < n} (\j. ring_mul w (b j) (s(d j))) =
                    if !y. y IN O ==> s y = y then ring_1 w else ring_0 w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "dist")
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s1:W->W` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "bd") (CONJUNCTS_THEN2 (LABEL_TAC "span")
    (LABEL_TAC "dual")))))))))) THEN
  SUBGOAL_THEN `O SUBSET ring_carrier(w:W ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated w O) = (O:W->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. s IN R ==> ring_homomorphism(w,w) (s:W->W)) /\
    (!s a. s IN R /\ a IN ring_carrier r ==> (s:W->W)((u:A->W) a) = u a) /\
    (!a. a IN ring_carrier r ==> (u:A->W) a IN ring_carrier w) /\
    (!i. i < n ==> (b:num->W) i IN ring_carrier w /\
                   (d:num->W) i IN ring_carrier w) /\
    (!s y. s IN R /\ y IN ring_carrier w ==> (s:W->W) y IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hom" (fun th -> MESON_TAC[th]);
      USE_THEN "hom" (fun th -> MESON_TAC[th]);
      ASM_SMT_TAC[SUBSET; IN_IMAGE];
      USE_THEN "bd" (fun th -> ASM_SMT_TAC[th; SUBSET]);
      USE_THEN "hom" (fun th -> SMT_TAC[th; RING_HOMOMORPHISM_IN_CARRIER])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s i. s IN R /\ i < n
           ==> (s:W->W)((b:num->W) i) IN ring_carrier w /\
               s((d:num->W) i) IN ring_carrier w) /\
    (!s i j. s IN R /\ i < n /\ j < n
             ==> (s:W->W)(ring_mul w ((b:num->W) i) ((d:num->W) j)) IN
                 ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = \s:W->W. ring_sum w {j | j < n}
                   (\j. ring_mul w ((b:num->W) j) (s((d:num->W) j)))` THEN
  SUBGOAL_THEN `!s. (e:(W->W)->W) s IN ring_carrier w` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  (* the key identity on the basis *)
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_sum w R
              (\s. ring_mul w ((e:(W->W)->W) s) (s((b:num->W) i))) =
            b i`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w R
        (\s:W->W. ring_sum w {j | j < n}
           (\j. ring_mul w ((b:num->W) j)
                  (s(ring_mul w (b i) ((d:num->W) j)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      EXPAND_TAC "e" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_homomorphism(w,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(w,w) (s:W->W)`)] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a x y:A. ring_mul r (ring_mul r a y) x =
                    ring_mul r a (ring_mul r x y)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {j | j < n}
        (\j. if j = i then (b:num->W) i else ring_0 w)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "dual" (fun th ->
        REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `i < (n:num)`) (ASSUME `j < (n:num)`))]) THEN
      ASM_CASES_TAC `j:num = i` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  (* the identity on O *)
  SUBGOAL_THEN
   `!y. y IN O
        ==> ring_sum w R (\s. ring_mul w ((e:(W->W)->W) s) (s y)) = y`
  (LABEL_TAC "exp") THENL
   [X_GEN_TAC `y:W` THEN DISCH_TAC THEN
    USE_THEN "span" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:W) IN O`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN `!i. i < n ==> (u:A->W)((z:num->A) i) IN ring_carrier w`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w R
        (\s:W->W. ring_sum w {i | i < n}
           (\i. ring_mul w ((u:A->W)(z i))
                  (ring_mul w ((e:(W->W)->W) s) (s((b:num->W) i)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_homomorphism(w,w) (s:W->W)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`w:W ring`; `w:W ring`; `s:W->W`; `{i:num | i < n}`;
                     `\i. (u:A->W)((z:num->A) i)`; `b:num->W`]
        RING_HOMOMORPHISM_SUM_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r e a x:A. ring_mul r e (ring_mul r a x) =
                    ring_mul r a (ring_mul r e x)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "key" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  (* Dedekind *)
  X_GEN_TAC `t:W->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN R ==> ((!y. y IN O ==> (s:W->W) y = y) <=> s = s1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "dist" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated w O:W ring`; `w:W ring`;
                 `R:(W->W)->bool`;
                 `\s:W->W. ring_sub w ((e:(W->W)->W) s)
                             (if s = s1 then ring_1 w else ring_0 w)`]
    RING_HOMOMORPHISMS_INDEPENDENT_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s:W->W`; `s':W->W`] THEN STRIP_TAC THEN
      USE_THEN "dist" (fun th -> ASM_SMT_TAC[th]);
      X_GEN_TAC `s:W->W` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_0; RING_1];
      X_GEN_TAC `y:W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:W) IN ring_carrier w` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sub w
          (ring_sum w R (\s. ring_mul w ((e:(W->W)->W) s) (s y)))
          (ring_sum w R (\s. if s = s1 then (s:W->W) y else ring_0 w))` THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
          COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_MUL_LID; RING_MUL_LZERO;
                     RING_SUB_RZERO; RING_MUL; RING_1; RING_0];
        SUBGOAL_THEN
         `ring_sum w R (\s. if s = s1 then (s:W->W) y else ring_0 w) = y`
        SUBST1_TAC THENL
         [TRANS_TAC EQ_TRANS
           `ring_sum w R (\s:W->W. if s = s1 then (y:W) else ring_0 w)` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:W->W` THEN
            DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
            ASM_SIMP_TAC[];
            ASM_SIMP_TAC[RING_SUM_DELTA]];
          USE_THEN "exp" (fun th -> ASM_SIMP_TAC[th; RING_SUB_REFL])]]];
    DISCH_THEN(MP_TAC o SPEC `t:W->W`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `t:W->W = s1` THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_0; RING_1] THEN
    EXPAND_TAC "e" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* p-adic lemmas: the unramified level, the cocycle comparison and the trace *)
(* data of O_L.                                                              *)
(* ------------------------------------------------------------------------- *)

(* For an open normal subgroup U of Gc containing the inertia elements and   *)
(* inertia-fixed u_1..u_n, there is a finite Galois subfield L of c over     *)
(* Q_p, fixed by inertia, containing the u_i, with every t fixing L in U: L  *)
(* is the fixed field of U INTER St, St the pointwise stabilizer of the      *)
(* finite set of conjugates s(u_i) (GALOIS_GROUP_ORBIT_FINITE; conjugates of *)
(* inertia elements are inertia elements by                                  *)
(* PADIC_GALOIS_UNIT_BALL_INVARIANT), by GALOIS_GROUP_OPEN_NORMAL_LEVEL.     *)

let PADIC_UNRAMIFIED_LEVEL_EXISTS = prove
 (`!p (c:C ring) h g U n (u:num->C).
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        U normal_subgroup_of galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p) /\
        open_in (krull_topology(padic_integer_ring p,c)
                   (h o padic_integer_inclusion p)) U /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t IN U) /\
        (!i. 1 <= i /\ i <= n
             ==> u i IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i))
        ==> ?L. L IN finite_galois_subfields(padic_number_field p,c) h /\
                (!t. t IN group_carrier
                           (galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1)
                     ==> !x. x IN L ==> t x = x) /\
                (!i. 1 <= i /\ i <= n ==> u i IN L) /\
                (!t. t IN group_carrier
                           (galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
                     (!x. x IN L ==> t x = x)
                     ==> t IN U)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hp hc hh hg hint hUn hUo hIU hu" THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) =
    galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p)`
  (LABEL_TAC "gq") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `krull_topology(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) =
    krull_topology(padic_integer_ring p,c) (h o padic_integer_inclusion p)`
  (LABEL_TAC "kq") THENL
   [REWRITE_TAC[krull_topology] THEN USE_THEN "gq" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  (* Galois elements *)
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p))
        ==> ring_homomorphism(c,c) (s:C->C) /\ s permutes ring_carrier c /\
            inverse s IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
            (!y. y IN ring_carrier c ==> s y IN ring_carrier c) /\
            (!y. s(inverse s y) = y) /\ (!y. inverse s (s y) = y)`
  (LABEL_TAC "gal") THENL
   [X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (s:C->C) /\ s permutes ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
        FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_PERMUTES)];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> concl th = `ring_homomorphism(c:C ring,c) (s:C->C)`))
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP PERMUTES_INVERSES);
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o MATCH_MP PERMUTES_INVERSES)];
    ALL_TAC] THEN
  (* conjugates of inertia elements are inertia elements *)
  SUBGOAL_THEN
   `!s t. s IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
          t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c ((t:C->C) y) y) < &1)
          ==> inverse s o t o s IN
              group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
              (!y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c ((inverse s o t o s) y) y) < &1)`
  (LABEL_TAC "conj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "gal" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p))`)))
    THEN
    USE_THEN "gal" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p))`)))
    THEN
    USE_THEN "gal" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `inverse(s:C->C) IN
               group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p))`))) THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `ring_sub c (inverse (s:C->C) (t(s y))) y =
      inverse s (ring_sub c ((t:C->C)(s y)) (s y))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
        `ring_homomorphism(c:C ring,c) (inverse(s:C->C))`)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `inverse(s:C->C)`;
                   `ring_sub c ((t:C->C)((s:C->C) y)) (s y)`]
      PADIC_GALOIS_UNIT_BALL_INVARIANT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `t:C->C`)) (concl th) && is_forall(concl th))) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:C->C`; `y:C`]
      PADIC_GALOIS_UNIT_BALL_INVARIANT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the conjugates Y of the u_i and their stabilizer St *)
  ABBREV_TAC
   `Y = {y:C | ?s i. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     1 <= i /\ i <= n /\ y = s((u:num->C) i)}` THEN
  ABBREV_TAC
   `St = {t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
              !y. y IN Y ==> (t:C->C) y = y}` THEN
  SUBGOAL_THEN
   `FINITE (Y:C->bool) /\ Y SUBSET ring_carrier c /\
    (!s y. s IN group_carrier(galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p)) /\
           y IN Y
           ==> (s:C->C) y IN Y) /\
    (!i. 1 <= i /\ i <= n ==> (u:num->C) i IN Y)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "Ystab") (LABEL_TAC "uY")))) THENL
   [EXPAND_TAC "Y" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `UNIONS (IMAGE (\i. {(f:C->C) ((u:num->C) i) |
                            f IN group_carrier
                                  (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p))})
                      (1..n))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; IN_NUMSEG] THEN
        SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "gq" (fun th -> REWRITE_TAC[SYM th]) THEN
        MATCH_MP_TAC GALOIS_GROUP_ORBIT_FINITE THEN ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
        MESON_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "gal" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                            (h o padic_integer_inclusion p))`)))
      THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2
        (CONJUNCT2 th))))) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`(s:C->C) o (s':C->C)`; `i:num`] THEN
      ASM_REWRITE_TAC[o_THM] THEN MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`I:C->C`; `i:num`] THEN
      ASM_REWRITE_TAC[I_THM] THEN
      SUBGOAL_THEN
       `I:C->C = group_id(galois_group(padic_integer_ring p,c)
                           (h o padic_integer_inclusion p))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GALOIS_GROUP]; REWRITE_TAC[GROUP_ID]]];
    ALL_TAC] THEN
  (* St is a normal subgroup; so is U INTER St, which is open *)
  SUBGOAL_THEN
   `(St:(C->C)->bool) normal_subgroup_of
    galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; subgroup_of; SUBSET;
                FORALL_IN_IMAGE] THEN
    REWRITE_TAC[group_conjugation; CONJUNCT2 GALOIS_GROUP] THEN
    EXPAND_TAC "St" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      MP_TAC(ISPEC
       `galois_group(padic_integer_ring p,c)
         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p)` GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      REWRITE_TAC[I_THM];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "gal" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                            (h o padic_integer_inclusion p))`)))
      THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:C->C) y = y`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THENL
       [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `t':C->C`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; o_THM];
      X_GEN_TAC `a:C->C` THEN DISCH_TAC THEN X_GEN_TAC `t:C->C` THEN
      STRIP_TAC THEN
      USE_THEN "gal" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(a:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                            (h o padic_integer_inclusion p))`)))
      THEN
      ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; o_THM] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `inverse (a:C->C) y IN Y` ASSUME_TAC THENL
       [USE_THEN "Ystab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(U INTER (St:(C->C)->bool)) normal_subgroup_of
    galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p) /\
    open_in (krull_topology(padic_integer_ring p,c)
              (h o padic_integer_inclusion p)) (U INTER St)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `padic_integer_ring p`; `c:C ring`; `U INTER (St:(C->C)->bool)`]
      OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN
      MATCH_MP_TAC NORMAL_SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`;
      `padic_integer_ring p`; `c:C ring`; `U:(C->C)->bool`]
      OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0U")))) THEN
    EXISTS_TAC `s0 UNION (Y:C->bool)` THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "s0U" (MATCH_MP_TAC o REWRITE_RULE[SUBSET; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "St" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the level L = fixed_field c (U INTER St) *)
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`;
                 `U INTER (St:(C->C)->bool)`]
    GALOIS_GROUP_OPEN_NORMAL_LEVEL) THEN
  USE_THEN "gq" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "kq" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "galL")) THEN
  EXISTS_TAC `fixed_field c (U INTER (St:(C->C)->bool))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    X_GEN_TAC `x:C` THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [USE_THEN "hIU" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "St" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Y" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:C` THEN
    DISCH_THEN(X_CHOOSE_THEN `s:C->C` (X_CHOOSE_THEN `i:num`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "conj" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (CONJ
      (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p))`)
      (CONJ
        (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                            (h o padic_integer_inclusion p))`)
        (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                     ==> g(ring_sub c ((t:C->C) y) y) < &1`))))) THEN
    USE_THEN "hu" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th (CONJ
      (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`))))) THEN
    DISCH_THEN(MP_TAC o SPEC `inverse (s:C->C) o (t:C->C) o (s:C->C)`) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `s:C->C`) THEN
    USE_THEN "gal" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p))`)))
    THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    CONJ_TAC THENL
     [USE_THEN "hu" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`))) THEN SIMP_TAC[];
      X_GEN_TAC `f:C->C` THEN REWRITE_TAC[IN_INTER] THEN
      EXPAND_TAC "St" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "uY" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) IN U INTER St` (fun th ->
      MP_TAC th THEN SIMP_TAC[IN_INTER]) THEN
    USE_THEN "galL" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    UNDISCH_TAC
     `fixed_field c (U INTER (St:(C->C)->bool)) IN
      finite_galois_subfields(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
    REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated c
        (fixed_field c (U INTER (St:(C->C)->bool)))) =
      fixed_field c (U INTER St)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC
     `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* For p odd, some inertia element moves a primitive p-th root of unity z:   *)
(* else 1 - z would be inertia-fixed with (1 - z)^(p-1) = p u, g u = 1       *)
(* (NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1), and inertiakummer.ml's        *)
(* PADIC_INERTIA_FIXED_POWER_VALUATION_DIVIDES would give (p - 1) | 1.       *)

let PADIC_INERTIA_MOVES_PRIME_ROOT_OF_UNITY = prove
 (`!p (c:C ring) h g z.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        z IN ring_carrier c /\ ring_pow c z p = ring_1 c /\ ~(z = ring_1 c)
        ==> ?t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                ~(t z = z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring) /\ ~(ring_1 c = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num c p = ring_0 (c:C ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(p /\ q /\ ~r) <=> p /\ q ==> r`]) THEN
  ABBREV_TAC `yy = ring_sub c (ring_1 c) (z:C)` THEN
  SUBGOAL_THEN `(yy:C) IN ring_carrier c /\ ~(yy = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "yy" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> t(yy:C) = yy`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN EXPAND_TAC "yy" THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(c:C ring,c) (t:C->C)`);
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(c:C ring,c) (t:C->C)`);
                 RING_1] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `p:num`; `z:C`]
    NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `u = ring_mul c (ring_pow c (yy:C) (p - 1))
                   (ring_inv c (ring_of_num c p))` THEN
  SUBGOAL_THEN
   `ring_mul c (ring_of_num c p) (ring_inv c (ring_of_num c p)) =
    ring_1 (c:C ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_MUL; RING_POW; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (yy:C) (p - 1) =
    ring_mul c (ring_pow c (ring_of_num c p) 1) u`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_POW_1; RING_OF_NUM] THEN EXPAND_TAC "u" THEN
    MATCH_MP_TAC(RING_RULE
     `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                  z IN ring_carrier r /\ ring_mul r x y = ring_1 r
                  ==> z = ring_mul r x (ring_mul r z y)`) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_POW; RING_INV; RING_OF_NUM;
             ASSUME `(yy:C) IN ring_carrier c`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) u = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `absolute_value c (g:C->real)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num c p IN ring_carrier (c:C ring) /\
      ring_inv c (ring_of_num c p) IN ring_carrier c /\
      ring_pow c (yy:C) (p - 1) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_INV THEN REWRITE_TAC[RING_OF_NUM];
        MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:C->real)(ring_of_num c p) * g(ring_inv c (ring_of_num c p)) = &1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_of_num c p:C`;
                     `ring_inv c (ring_of_num c p):C`] ABSOLUTE_VALUE_MUL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        concl th =
        `ring_mul c (ring_of_num c p) (ring_inv c (ring_of_num c p)) =
         ring_1 (c:C ring)`)) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c (yy:C) (p - 1)`;
                   `ring_inv c (ring_of_num c p):C`] ABSOLUTE_VALUE_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `yy:C`; `p - 1`]
      ABSOLUTE_VALUE_POW) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `(g:C->real) yy pow (p - 1) = g(ring_of_num c p)` THEN
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `yy:C`; `(p:num) - 1`; `1:num`; `u:C`]
    PADIC_INERTIA_FIXED_POWER_VALUATION_DIVIDES) THEN
  ASM_REWRITE_TAC[DIVIDES_ONE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC);;

(* In inertiakummer.ml's corner setting (p odd, chi2 = 1 on inertia, chi1    *)
(* chi2 cyclotomic, cc of unit Kummer form on inertia), cc s is the Kummer   *)
(* sum sum_i k_i a_i for every s with chi2 s = 1 and s(x_i) = zeta^k_i x_i:  *)
(* with an inertia t0 moving a p-th root of unity (the previous theorem), t0 *)
(* acts on the p^N-th roots of unity by some ea with ea - 1 a unit of A      *)
(* (local lemma C1), and comparing cc and the Kummer sums on t0 s = s (s^-1  *)
(* t0 s) gives (ea - 1)(cc s - sum) = 0 (C2, C3).                            *)

let PADIC_UNRAMIFIED_KUMMER_COCYCLE = prove
 (`!p (c:C ring) h g (A:R ring) N zeta chi1 chi2 cc n (x:num->C) (u:num->C)
   (a:num->R).
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!y. y IN ring_carrier c
             ==> (g y <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) y)) /\
        FINITE(ring_carrier A) /\ ring_of_num A (p EXP N) = ring_0 A /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p))
             ==> chi1 s IN ring_carrier A /\ chi2 s IN ring_carrier A /\
                 cc s IN ring_carrier A /\
                 ring_unit A (chi1 s) /\ ring_unit A (chi2 s)) /\
        (!s t. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
               t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p))
               ==> chi1(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) =
                   ring_mul A (chi1 s) (chi1 t) /\
                   chi2(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) =
                   ring_mul A (chi2 s) (chi2 t) /\
                   cc(group_mul (galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) s t) =
                   ring_add A (ring_mul A (chi1 s) (cc t))
                              (ring_mul A (cc s) (chi2 t))) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> chi2 t = ring_1 A) /\
        (!s e. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
               (!z. z IN ring_carrier c /\
                    ring_pow c z (p EXP N) = ring_1 c
                    ==> s z = ring_pow c z e)
               ==> ring_mul A (chi1 s) (chi2 s) = ring_of_num A e) /\
        (!i. 1 <= i /\ i <= n
             ==> x i IN ring_carrier c /\ u i IN ring_carrier c /\
                 g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i) /\
                 ring_pow c (x i) (p EXP N) = u i /\
                 a i IN ring_carrier A) /\
        (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!i. 1 <= i /\ i <= n
                    ==> t(x i) = ring_mul c (ring_pow c zeta (k i)) (x i))
               ==> cc t = ring_sum A (1..n)
                            (\i. ring_mul A (ring_of_num A (k i)) (a i)))
        ==> !s k. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) /\
                  chi2 s = ring_1 A /\
                  (!i. 1 <= i /\ i <= n
                       ==> s(x i) = ring_mul c (ring_pow c zeta (k i)) (x i))
                  ==> cc s = ring_sum A (1..n)
                               (\i. ring_mul A (ring_of_num A (k i)) (a i))`,
  let K2_LOCAL_C1 = prove
   (`!(A:R ring) p N e.
          prime p /\ ring_of_num A (p EXP N) = ring_0 A /\ ~((e == 1) (mod p))
          ==> ?v. v IN ring_carrier A /\
                  ring_mul A (ring_sub A (ring_of_num A e) (ring_1 A)) v =
                  ring_1 A`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `e = 0` THENL
     [EXISTS_TAC `ring_neg A (ring_1 A):R` THEN
      ASM_REWRITE_TAC[RING_OF_NUM_0] THEN
      CONJ_TAC THENL [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
      MATCH_ACCEPT_TAC(RING_RULE
       `!r:A ring. ring_mul r (ring_sub r (ring_0 r) (ring_1 r))
                              (ring_neg r (ring_1 r)) = ring_1 r`);
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(e - 1,p EXP N)` MP_TAC THENL
     [REWRITE_TAC[COPRIME_REXP] THEN DISJ1_TAC THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
      REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN
      UNDISCH_TAC `~((e == 1) (mod p))` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `e = 1 + p * q` SUBST1_TAC THENL
       [ASM_ARITH_TAC;
        REWRITE_TAC[NUMBER_RULE `!p q:num. (1 + p * q == 1) (mod p)`]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP CONG_SOLVE) THEN
    DISCH_THEN(X_CHOOSE_TAC `y:num`) THEN
    EXISTS_TAC `ring_of_num A y:R` THEN REWRITE_TAC[RING_OF_NUM] THEN
    SUBGOAL_THEN
     `ring_sub A (ring_of_num A e) (ring_1 A) = ring_of_num (A:R ring) (e - 1)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `e = (e - 1) + 1` (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
      MATCH_MP_TAC(RING_RULE
       `!r x:A. x IN ring_carrier r
                ==> ring_sub r (ring_add r x (ring_1 r)) (ring_1 r) = x`) THEN
      REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_MUL; GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `p EXP N` THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]) in
  let K2_LOCAL_C2 = prove
   (`!(A:R ring) q m n.
          ring_of_num A q = ring_0 A /\ (m == n) (mod q)
          ==> ring_of_num A m = ring_of_num A n`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]) in
  let K2_LOCAL_C3 = prove
   (`!(A:R ring) n (a:num->R) e f g.
          (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier A)
          ==> ring_sum A (1..n)
                (\i. ring_mul A (ring_of_num A (e * f i + g i)) (a i)) =
              ring_add A
                (ring_mul A (ring_of_num A e)
                   (ring_sum A (1..n)
                      (\i. ring_mul A (ring_of_num A (f i)) (a i))))
                (ring_sum A (1..n)
                   (\i. ring_mul A (ring_of_num A (g i)) (a i)))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`A:R ring`;
      `\i. ring_mul A (ring_of_num A ((f:num->num) i)) ((a:num->R) i)`;
      `ring_of_num A e:R`; `1..n`] RING_SUM_LMUL)) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_MUL; FINITE_NUMSEG; IN_NUMSEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(BETA_RULE(ISPECL [`A:R ring`;
      `\i. ring_mul A (ring_of_num A e)
             (ring_mul A (ring_of_num A ((f:num->num) i)) ((a:num->R) i))`;
      `\i. ring_mul A (ring_of_num A ((g:num->num) i)) ((a:num->R) i)`;
      `1..n`] RING_SUM_ADD)) THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_MUL; FINITE_NUMSEG; IN_NUMSEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!r x y z w:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                    z IN ring_carrier r /\ w IN ring_carrier r
                    ==> ring_mul r (ring_add r (ring_mul r x y) z) w =
                        ring_add r (ring_mul r x (ring_mul r y w))
                                   (ring_mul r z w)`) THEN
    ASM_SIMP_TAC[RING_OF_NUM]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC ("hp hp2 hc hh hg hint hfin hq hz hord vals rule chi2I cyc " ^
             "fam kum") THEN
  MAP_EVERY X_GEN_TAC [`s:C->C`; `k:num->num`] THEN
  INTRO_TAC "hs hchi2s sk" THEN
  SUBGOAL_THEN `field(c:C ring) /\ integral_domain c /\
                ~(ring_1 c = ring_0 c) /\ absolute_value c (g:C->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 FIELD_IMP_INTEGRAL_DOMAIN; FIELD_NONTRIVIAL;
                 NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p EXP N = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))
        ==> (chi1:(C->C)->R) t IN ring_carrier A /\
            (chi2:(C->C)->R) t IN ring_carrier A /\
            (cc:(C->C)->R) t IN ring_carrier A /\
            ring_homomorphism(c,c) (t:C->C) /\ ring_automorphism c t`
  (LABEL_TAC "tfacts") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "vals" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM)];
    ALL_TAC] THEN
  USE_THEN "tfacts" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`))) THEN
  (* N = 0: the trivial ring *)
  ASM_CASES_TAC `N = 0` THENL
   [UNDISCH_TAC `ring_of_num A (p EXP N) = ring_0 (A:R ring)` THEN
    ASM_REWRITE_TAC[EXP; RING_OF_NUM_1] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `A:R ring` (RING_RULE
     `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                ring_1 r = ring_0 r ==> x = y`)) THEN
    ASM_REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  (* the family *)
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n
        ==> (x:num->C) i IN ring_carrier c /\ ~(x i = ring_0 c) /\
            (u:num->C) i IN ring_carrier c /\
            ring_pow c (x i) (p EXP N) = u i /\
            (a:num->R) i IN ring_carrier A /\
            (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                      ==> g(ring_sub c ((t:C->C) y) y) < &1)
                 ==> t(u i) = u i)`
  (LABEL_TAC "fam'") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(g:C->real)((u:num->C) i) = &1` THEN
    UNDISCH_TAC `ring_pow c ((x:num->C) i) (p EXP N) = (u:num->C) i` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* Kummer exponents of the elements fixing every u_i *)
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p)) /\
        (!i. 1 <= i /\ i <= n ==> t((u:num->C) i) = u i)
        ==> ?j. !i. 1 <= i /\ i <= n
                    ==> t((x:num->C) i) =
                        ring_mul c (ring_pow c (zeta:C) (j i)) (x i)`
  (LABEL_TAC "kexp") THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= n
          ==> ?ji. (t:C->C)((x:num->C) i) =
                   ring_mul c (ring_pow c (zeta:C) ji) (x i)`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_KUMMER_EXPONENT_EXISTS THEN
      EXISTS_TAC `p EXP N` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
        ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  (* zp = zeta^(p^(N-1)) and the inertia element t0 moving it *)
  ABBREV_TAC `zp = ring_pow c (zeta:C) (p EXP (N - 1))` THEN
  SUBGOAL_THEN `p EXP (N - 1) * p = p EXP N` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zp:C) IN ring_carrier c /\ ring_pow c zp p = ring_1 c /\
    ~(zp = ring_1 c) /\ ring_pow c zp (p EXP N) = ring_1 c /\
    ring_pow c (zeta:C) (p EXP N) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zp" THEN
    SIMP_TAC[RING_POW; RING_POW_POW; ASSUME `(zeta:C) IN ring_carrier c`;
             ASSUME `p EXP (N - 1) * p = p EXP N`] THEN
    SIMP_TAC[RING_POW_EQ_1; ASSUME `(zeta:C) IN ring_carrier c`;
             ASSUME `ring_order c (zeta:C) = p EXP N`] THEN
    SIMP_TAC[DIVIDES_REFL; DIVIDES_LMUL; DIVIDES_EXP_LE; LE_REFL;
             ASSUME `2 <= p`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `zp:C`]
    PADIC_INERTIA_MOVES_PRIME_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:C->C` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "t0I") ASSUME_TAC))) THEN
  USE_THEN "tfacts" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `(t0:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`))) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `t0:C->C`; `zeta:C`; `p EXP N`]
    GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ea:num` (LABEL_TAC "ea")) THEN
  SUBGOAL_THEN `~((ea == 1) (mod p))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((t0:C->C) zp = zp)` THEN REWRITE_TAC[] THEN
    USE_THEN "ea" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(zp:C) IN ring_carrier c`)
      (ASSUME `ring_pow c (zp:C) (p EXP N) = ring_1 c`))]) THEN
    MP_TAC(ISPECL [`c:C ring`; `zp:C`; `p:num`; `ea:num`]
      RING_POW_MOD_ORDER_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(ea == 1) (mod p)` THEN
    REWRITE_TAC[CONG; MATCH_MP MOD_LT (MATCH_MP
      (ARITH_RULE `2 <= p ==> 1 < p`) (ASSUME `2 <= p`))] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t0:C->C) zeta = ring_pow c zeta ea` ASSUME_TAC THENL
   [USE_THEN "ea" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(chi1:(C->C)->R) t0 = ring_of_num A ea` ASSUME_TAC THENL
   [USE_THEN "cyc" (fun th -> USE_THEN "ea" (fun ea ->
      MP_TAC(MATCH_MP th (CONJ
        (ASSUME `(t0:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`) ea)))) THEN
    USE_THEN "chi2I" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(t0:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`)
      (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
           ==> g(ring_sub c ((t0:C->C) y) y) < &1`))]) THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  (* s on mu_(p^N) *)
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `s:C->C`; `zeta:C`; `p EXP N`]
    GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `es:num` (LABEL_TAC "es")) THEN
  SUBGOAL_THEN `(s:C->C) zeta = ring_pow c zeta es` ASSUME_TAC THENL
   [USE_THEN "es" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(chi1:(C->C)->R) s = ring_of_num A es` ASSUME_TAC THENL
   [USE_THEN "cyc" (fun th -> USE_THEN "es" (fun es ->
      MP_TAC(MATCH_MP th (CONJ
        (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`) es)))) THEN
    REWRITE_TAC[ASSUME `(chi2:(C->C)->R) s = ring_1 A`] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  (* the conjugate i' = s^-1 t0 s: inertia, and t0 s = s i' *)
  ABBREV_TAC
   `i' = group_mul (galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))
          (group_inv (galois_group(padic_integer_ring p,c)
                       (h o padic_integer_inclusion p)) s)
          (group_mul (galois_group(padic_integer_ring p,c)
                       (h o padic_integer_inclusion p)) (t0:C->C) s)` THEN
  SUBGOAL_THEN
   `(i':C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p)) /\
    (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
         ==> g(ring_sub c (i' y) y) < &1) /\
    group_mul (galois_group(padic_integer_ring p,c)
                (h o padic_integer_inclusion p)) t0 s =
    group_mul (galois_group(padic_integer_ring p,c)
                (h o padic_integer_inclusion p)) s i'`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "i'I")
    ASSUME_TAC)) THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "i'" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `g:C->real`; `s:C->C`;
                     `t0:C->C`; `ea:num`] PADIC_INERTIA_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `z:C` THEN STRIP_TAC THEN USE_THEN "ea" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [SYM(ASSUME `p EXP (N - 1) * p = p EXP N`)] THEN
        ONCE_REWRITE_TAC[MULT_SYM] THEN
        ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
        SIMP_TAC[]];
      EXPAND_TAC "i'" THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                   GROUP_MUL_LID]];
    ALL_TAC] THEN
  USE_THEN "tfacts" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `(i':C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`))) THEN
  (* Kummer exponents j of t0 and j' of i' *)
  USE_THEN "kexp" (MP_TAC o SPEC `t0:C->C`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam'" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num->num` (LABEL_TAC "j"))] THEN
  USE_THEN "kexp" (MP_TAC o SPEC `i':C->C`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam'" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j':num->num` (LABEL_TAC "j'"))] THEN
  (* the cocycle on t0, i' and chi2 i' *)
  ABBREV_TAC `SK = ring_sum A (1..n)
                    (\i. ring_mul A (ring_of_num A (k i)) ((a:num->R) i))` THEN
  ABBREV_TAC `SJ = ring_sum A (1..n)
                    (\i. ring_mul A (ring_of_num A ((j:num->num) i))
                                    ((a:num->R) i))` THEN
  ABBREV_TAC
   `SJ' = ring_sum A (1..n)
            (\i. ring_mul A (ring_of_num A ((j':num->num) i)) ((a:num->R) i))`
  THEN
  SUBGOAL_THEN
   `(SK:R) IN ring_carrier A /\ (SJ:R) IN ring_carrier A /\
    (SJ':R) IN ring_carrier A`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SK"; "SJ"; "SJ'"] THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(cc:(C->C)->R) t0 = SJ /\ cc i' = SJ' /\
                (chi2:(C->C)->R) i' = ring_1 A`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["SJ"] THEN USE_THEN "kum" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXPAND_TAC ["SJ'"] THEN USE_THEN "kum" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "chi2I" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the cocycle rule on t0 s = s i' *)
  SUBGOAL_THEN
   `ring_add A (ring_mul A (ring_of_num A ea) ((cc:(C->C)->R) s))
               (ring_mul A SJ (ring_1 A)) =
    ring_add A (ring_mul A (ring_of_num A es) SJ')
               (ring_mul A (cc s) (ring_1 A))`
  ASSUME_TAC THENL
   [USE_THEN "rule" (fun th -> MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP th (CONJ
      (ASSUME `(t0:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`)
      (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`)))))) THEN
    USE_THEN "rule" (fun th -> MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP th (CONJ
      (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`)
      (ASSUME `(i':C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     (h o padic_integer_inclusion p))`)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* the exponent relation ea k_i + j_i == es j'_i + k_i (mod p^N) *)
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n
        ==> ring_of_num A (ea * k i + (j:num->num) i) =
            ring_of_num (A:R ring) (es * (j':num->num) i + k i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "fam'" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `1 <= (i:num) /\ i <= n`))) THEN
    MATCH_MP_TAC K2_LOCAL_C2 THEN EXISTS_TAC `p EXP N` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `ea * k i + (j:num->num) i`;
                   `es * (j':num->num) i + k i`] RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL [`c:C ring`; `(x:num->C) i`]
      INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
    REPEAT(CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC ORELSE
      (MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC);
      ALL_TAC]) THEN
    TRANS_TAC EQ_TRANS `(t0:C->C)((s:C->C)((x:num->C) i))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      USE_THEN "sk" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`)]) THEN
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(c:C ring,c) (t0:C->C)`);
               MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(c:C ring,c) (t0:C->C)`);
               RING_POW; ASSUME `(zeta:C) IN ring_carrier c`;
               ASSUME `(x:num->C) i IN ring_carrier c`;
               ASSUME `(t0:C->C) zeta = ring_pow c zeta ea`] THEN
      USE_THEN "j" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`)]) THEN
      SIMP_TAC[RING_POW_POW; RING_POW_ADD;
               ASSUME `(zeta:C) IN ring_carrier c`] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b x:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN ring_carrier r
                    ==> ring_mul r a (ring_mul r b x) =
                        ring_mul r (ring_mul r a b) x`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(s:C->C)((i':C->C)((x:num->C) i))` THEN
    CONJ_TAC THENL
     [MP_TAC(ASSUME
       `group_mul (galois_group(padic_integer_ring p,c)
                   (h o padic_integer_inclusion p)) (t0:C->C) s =
        group_mul (galois_group(padic_integer_ring p,c)
                   (h o padic_integer_inclusion p)) s i'`) THEN
      REWRITE_TAC[GALOIS_GROUP] THEN
      DISCH_THEN(MP_TAC o C AP_THM `(x:num->C) i`) THEN REWRITE_TAC[o_THM];
      USE_THEN "j'" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`)]) THEN
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(c:C ring,c) (s:C->C)`);
               MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(c:C ring,c) (s:C->C)`);
               RING_POW; ASSUME `(zeta:C) IN ring_carrier c`;
               ASSUME `(x:num->C) i IN ring_carrier c`;
               ASSUME `(s:C->C) zeta = ring_pow c zeta es`] THEN
      USE_THEN "sk" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`)]) THEN
      SIMP_TAC[RING_POW_POW; RING_POW_ADD;
               ASSUME `(zeta:C) IN ring_carrier c`] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b x:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN ring_carrier r
                    ==> ring_mul r a (ring_mul r b x) =
                        ring_mul r (ring_mul r a b) x`) THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  (* the same relation for the Kummer sums *)
  SUBGOAL_THEN
   `ring_add A (ring_mul A (ring_of_num A ea) SK) SJ =
    ring_add (A:R ring) (ring_mul A (ring_of_num A es) SJ') SK`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SK"; "SJ"; "SJ'"] THEN
    SUBGOAL_THEN `!i. 1 <= i /\ i <= n ==> (a:num->R) i IN ring_carrier A`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "fam'" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `1 <= (i:num) /\ i <= n`))) THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`A:R ring`; `n:num`; `a:num->R`; `ea:num`; `k:num->num`;
                   `j:num->num`] K2_LOCAL_C3) THEN
    MP_TAC(ISPECL [`A:R ring`; `n:num`; `a:num->R`; `es:num`; `j':num->num`;
                   `k:num->num`] K2_LOCAL_C3) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* ea - 1 is a unit of A, and the conclusion *)
  MP_TAC(ISPECL [`A:R ring`; `p:num`; `N:num`; `ea:num`] K2_LOCAL_C1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:R` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (ISPECL
   [`A:R ring`; `ring_of_num A ea:R`; `(cc:(C->C)->R) s`;
    `SK:R`; `SJ:R`; `ring_mul A (ring_of_num A es) SJ':R`; `v:R`]
    (RING_RULE
      `!r e cs sk sj q v:A.
         ring_add r (ring_mul r e cs) (ring_mul r sj (ring_1 r)) =
         ring_add r q (ring_mul r cs (ring_1 r)) /\
         ring_add r (ring_mul r e sk) sj = ring_add r q sk /\
         ring_mul r (ring_sub r e (ring_1 r)) v = ring_1 r
         ==> cs = sk`))) THEN
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   SIMP_TAC[RING_OF_NUM; RING_MUL; ASSUME `(SJ':R) IN ring_carrier A`]));;

(* For K a finite Galois subfield of c over Q_p fixed by inertia and O = {x  *)
(* IN K | g x <= 1}: every hypothesis of HOPF_ORDER_TRACE_DESCENT at (Z_p,c) *)
(* h o padic_integer_inclusion p, from                                       *)
(* PADIC_ALGEBRAIC_CLOSURE_SUBFIELD_INTEGERS and _UNRAMIFIED_TRACE_DUAL.     *)
(* Endomorphisms agreeing on O agree on K (x or x^-1 lies in O), so the      *)
(* representatives modulo K serve modulo O and Gal(c/O) fixes K;             *)
(* RING_HOMOMORPHISMS_TRACE_DUAL_TRANSPOSE gives the transpose and           *)
(* flatrep.ml's RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE the traces in Z_p; th *)
(* = b_0 d_0.                                                                *)

let PADIC_UNRAMIFIED_TRACE_DESCENT_DATA = prove
 (`!p (c:C ring) h g K O.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        K IN finite_galois_subfields(padic_number_field p,c) h /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> !x. x IN K ==> t x = x) /\
        O = {x | x IN K /\ g x <= &1}
        ==> O subring_of c /\
            IMAGE (h o padic_integer_inclusion p)
                  (ring_carrier(padic_integer_ring p)) SUBSET O /\
            PID(subring_generated c O) /\
            ring_monomorphism(subring_generated c O,c) I /\
            (!y. y IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(subring_generated c O,c) I)
                      ==> t y = y)
                 ==> ?a b. a IN ring_carrier(subring_generated c O) /\
                           b IN ring_carrier(subring_generated c O) /\
                           ~(b = ring_0(subring_generated c O)) /\
                           ring_mul c (I b) y = I a) /\
            (!y. y IN O
                 ==> integral_element (padic_integer_ring p,c)
                      (h o padic_integer_inclusion p) y) /\
            (!s y. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) /\
                   y IN O
                   ==> s y IN O) /\
            (!t. t IN group_carrier(galois_group(subring_generated c O,c) I)
                 ==> t IN group_carrier
                          (galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
                     !x. x IN K ==> t x = x) /\
            ?R n (b:num->C) d th.
              FINITE R /\
              R SUBSET group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
              (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p))
                   ==> ?!s. s IN R /\ !y. y IN O ==> t y = s y) /\
              (!i. i < n ==> b i IN O /\ d i IN O) /\
              (!y. y IN O
                   ==> ?z. (!i. i < n
                                ==> z i IN
                                    ring_carrier(padic_integer_ring p)) /\
                           y = ring_sum c {i | i < n}
                                 (\i. ring_mul c
                                       ((h o padic_integer_inclusion p) (z i))
                                       (b i))) /\
              (!s. s IN R
                   ==> ring_sum c {j | j < n}
                         (\j. ring_mul c (b j) (s(d j))) =
                       if !y. y IN O ==> s y = y then ring_1 c
                       else ring_0 c) /\
              th IN O /\ ring_sum c R (\s. s th) = ring_1 c /\
              (!y. y IN O
                   ==> ring_sum c R (\s. s y) IN
                       IMAGE (h o padic_integer_inclusion p)
                             (ring_carrier(padic_integer_ring p)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "hp hc hh hg hint hK hKin hO" THEN
  USE_THEN "hK" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 c = ring_0(c:C ring)) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) =
    galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p)`
  (LABEL_TAC "gq") THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,padic_number_field p)
      (padic_integer_inclusion p) /\
    ring_monomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,c)
      (h o padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN
      ASM_SMT_TAC[field_extension];
      SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  (* The two theorems of FLT/localfield_unrint.ml *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `K:C->bool`; `O:C->bool`]
    PADIC_ALGEBRAIC_CLOSURE_SUBFIELD_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "desc")))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `K:C->bool`; `O:C->bool`]
    PADIC_ALGEBRAIC_CLOSURE_UNRAMIFIED_TRACE_DUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->C`
   (X_CHOOSE_THEN `d:num->C` (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "fb") (CONJUNCTS_THEN2 (LABEL_TAC "dO")
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `R:(C->C)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "uniqK"))))
      (LABEL_TAC "dual0")))))))) THEN
  (* O as a set *)
  SUBGOAL_THEN `ring_carrier(subring_generated c O) = (O:C->bool)`
  (LABEL_TAC "Ocar") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `(K:C->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[subfield_of; subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN O ==> y IN K /\ y IN ring_carrier c /\ (g:C->real) y <= &1) /\
    (!y. y IN K /\ g y <= &1 ==> y IN O)`
  (CONJUNCTS_THEN2 (LABEL_TAC "Oel") (LABEL_TAC "elO")) THENL
   [USE_THEN "hO" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `(K:C->bool) SUBSET ring_carrier c` THEN SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "hO" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!s. s IN R
        ==> (s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p))`
  (LABEL_TAC "RG") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  (* Z_p inside O *)
  SUBGOAL_THEN
   `!z. z IN ring_carrier(padic_integer_ring p)
        ==> ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) z IN O`
  (LABEL_TAC "uO") THENL
   [X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) z IN ring_carrier c /\
      padic_integer_inclusion p z IN ring_carrier(padic_number_field p)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "elO" MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC(SET_RULE
       `!s. IMAGE (f:A->B) s SUBSET t /\ x IN s ==> f x IN t`) THEN
      EXISTS_TAC `ring_carrier(padic_number_field p)` THEN ASM_REWRITE_TAC[];
      USE_THEN "hint" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
        `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p) z IN ring_carrier c`)]) THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET O`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "uO" ACCEPT_TAC;
    ALL_TAC] THEN
  (* Galois stability of K and O, integrality of O *)
  SUBGOAL_THEN
   `!s y. s IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\ y IN K
          ==> (s:C->C) y IN K`
  (LABEL_TAC "Kst") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `s:C->C`; `padic_number_field p`; `c:C ring`;
                   `K:C->bool`] GALOIS_GROUP_IMAGE_NORMAL_INTERMEDIATE) THEN
    USE_THEN "gq" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
    UNDISCH_TAC `(y:C) IN K` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y. s IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\ y IN O
          ==> (s:C->C) y IN O`
  (LABEL_TAC "Ost") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "Oel" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(y:C) IN O`))) THEN
    USE_THEN "elO" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "Kst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:C->C`; `y:C`]
      PADIC_GALOIS_UNIT_BALL_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> integral_element (padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) y`
  (LABEL_TAC "Oint") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "Oel" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(y:C) IN O`))) THEN
    USE_THEN "hint" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(y:C) IN ring_carrier c`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* two endomorphisms agreeing on O agree on K: x or x^-1 lies in O *)
  SUBGOAL_THEN
   `!s t. ring_homomorphism(c,c) (s:C->C) /\ ring_homomorphism(c,c) t /\
          (!y. y IN O ==> s y = t y)
          ==> !x. x IN K ==> s x = t x`
  (LABEL_TAC "agree") THENL
   [REPEAT GEN_TAC THEN INTRO_TAC "hs ht hst" THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
     [MP_TAC(ASSUME `(K:C->bool) SUBSET ring_carrier c`) THEN
      MP_TAC(ASSUME `(x:C) IN K`) THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(g:C->real) x <= &1` THENL
     [USE_THEN "hst" MATCH_MP_TAC THEN USE_THEN "elO" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x = ring_0(c:C ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((g:C->real)(ring_0 c) <= &1)` THEN
      USE_THEN "hg" (fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0
        (MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE th)]) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real)(ring_inv c x) <= &1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`]
        NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
      ASM_REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `x:C` o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv c (x:C) IN O` ASSUME_TAC THENL
     [USE_THEN "elO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:C->C)(ring_inv c x) = t(ring_inv c x)`
    (LABEL_TAC "sinv") THENL
     [USE_THEN "hst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul c (x:C) (ring_inv c x) = ring_1 c` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:C->C) x IN ring_carrier c /\ (t:C->C) x IN ring_carrier c /\
      t(ring_inv c x) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:C->C. ring_homomorphism(c,c) f
               ==> ring_mul c (f x) (f(ring_inv c x)) = ring_1 c`
    (LABEL_TAC "fx") THENL
     [X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `(f:C->C)(ring_mul c x (ring_inv c x))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(c,c) (f:C->C)`)) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b v:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                  v IN ring_carrier r /\
                  ring_mul r a v = ring_1 r /\ ring_mul r b v = ring_1 r
                  ==> a = b`) THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `(t:C->C)(ring_inv c x)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "sinv" (SUBST1_TAC o SYM) THEN USE_THEN "fx" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "fx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Gal(c/O) fixes K and lies in Gc *)
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subring_generated c O,c) I)
        ==> t IN group_carrier(galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
            !x. x IN K ==> (t:C->C) x = x`
  (LABEL_TAC "GO") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(c,c) (t:C->C) /\ (!y. y IN O ==> t y = y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
        X_GEN_TAC `y:C` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`I:C->C`; `t:C->C`; `subring_generated c (O:C->bool)`;
                       `c:C ring`; `y:C`] GALOIS_GROUP_FIXES) THEN
        ASM_REWRITE_TAC[I_THM]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_GALOIS_GROUP] THEN
      UNDISCH_TAC
       `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) I)` THEN
      REWRITE_TAC[IN_GALOIS_GROUP] THEN SIMP_TAC[] THEN
      DISCH_THEN(K ALL_TAC) THEN
      X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "uO" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "agree" (MP_TAC o SPECL [`t:C->C`; `I:C->C`]) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* representatives: agreeing on K is agreeing on O *)
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p))
        ==> ?!s. s IN R /\ !y. y IN O ==> (t:C->C) y = s y`
  (LABEL_TAC "uniqO") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "uniqK" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))) THEN
    MATCH_MP_TAC(prove
     (`!P Q Q'. (!s:A. P s ==> (Q s <=> Q' s))
                ==> (?!s. P s /\ Q' s) ==> (?!s. P s /\ Q s)`,
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[])) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(c,c) (s:C->C) /\ ring_homomorphism(c,c) (t:C->C)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ISPEC
       `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      EXISTS_TAC `padic_integer_ring p` THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN USE_THEN "RG" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "agree" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "Oel" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:C) IN O`))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  (* the basis b, its span, the trace duality *)
  SUBGOAL_THEN `!i. i < n ==> (b:num->C) i IN O` (LABEL_TAC "bO") THENL
   [USE_THEN "fb" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis]) THEN
    USE_THEN "Ocar" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> ?z. (!i. i < n ==> z i IN ring_carrier(padic_integer_ring p)) /\
                y = ring_sum c {i | i < n}
                      (\i. ring_mul c
                            (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                              padic_integer_inclusion p) (z i))
                            ((b:num->C) i))`
  (LABEL_TAC "span") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    USE_THEN "fb" (MP_TAC o SPEC `y:C` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis]) THEN
    USE_THEN "Ocar" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:num->num->int->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zZ") SUBST1_TAC) THEN
    USE_THEN "zZ" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> ring_mul c (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                           padic_integer_inclusion p) (z i))
                         ((b:num->C) i) IN O`
    (LABEL_TAC "mO") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "uO" MATCH_MP_TAC THEN USE_THEN "zZ" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "bO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_SUM_SUBRING_GENERATED
      (ASSUME `(O:C->bool) subring_of c`);
                last(CONJUNCTS SUBRING_GENERATED)] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i < (n:num)` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dual0" (MP_TAC o SPEC `R:(C->C)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dual")] THEN
  SUBGOAL_THEN `0 < (n:num)` ASSUME_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "span" (MP_TAC o SPEC `ring_1 c:C`) THEN
    REWRITE_TAC[MATCH_MP IN_SUBRING_1 (ASSUME `(O:C->bool) subring_of c`);
                LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the transpose (RING_HOMOMORPHISMS_TRACE_DUAL_TRANSPOSE) *)
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `O:C->bool`; `R:(C->C)->bool`; `n:num`; `b:num->C`;
                 `d:num->C`] RING_HOMOMORPHISMS_TRACE_DUAL_TRANSPOSE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
      USE_THEN "RG" (fun th -> ASSUME_TAC(MATCH_MP th
        (ASSUME `(s:C->C) IN R`))) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
        X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
        MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
        MAP_EVERY EXISTS_TAC [`padic_integer_ring p`; `c:C ring`] THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`s:C->C`; `s':C->C`] THEN STRIP_TAC THEN
      USE_THEN "uniqO" (MP_TAC o SPEC `s:C->C`) THEN
      USE_THEN "RG" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(s:C->C) IN R`)]) THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      USE_THEN "uniqO" (MP_TAC o SPEC `I:C->C`) THEN
      SUBGOAL_THEN
       `(I:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`
      (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(ISPEC
         `galois_group(padic_integer_ring p,c)
           ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
            padic_integer_inclusion p)` GROUP_ID) THEN
        REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
        ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM; I_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC o CONJUNCT1) THEN
      EXISTS_TAC `s:C->C` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "bO" MATCH_MP_TAC; USE_THEN "dO" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "span" ACCEPT_TAC;
      USE_THEN "dual" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "transp")] THEN
  (* traces of O lie in Z_p *)
  SUBGOAL_THEN
   `!y. y IN O
        ==> ring_sum c R (\s. (s:C->C) y) IN
            IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p)
                  (ring_carrier(padic_integer_ring p))`
  (LABEL_TAC "trZ") THENL
   [USE_THEN "uniqO" (MP_TAC o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN
    REWRITE_TAC[FORALL_AND_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `rep:(C->C)->C->C` (LABEL_TAC "rep"))
      (LABEL_TAC "uni")) THEN
    SUBGOAL_THEN
     `!t s. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
            s IN R /\ (!y. y IN O ==> (t:C->C) y = s y)
            ==> (rep:(C->C)->C->C) t = s`
    (LABEL_TAC "uni'") THENL
     [REPEAT STRIP_TAC THEN
      REMOVE_THEN "uni" (MP_TAC o SPEC `t:C->C`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "rep" (fun th -> ASM_SMT_TAC[th]);
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE THEN
    EXISTS_TAC `\(t:C->C) (s:C->C). (rep:(C->C)->C->C)(t o s)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_SIMP_TAC[DVR];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:C` THEN STRIP_TAC THEN
      MATCH_MP_TAC FIELD_OF_FRACTIONS_GALOIS_DESCENT THEN
      EXISTS_TAC `padic_number_field p` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC PADIC_NUMBER_FIELD THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `s':C->C` THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "rep" (MP_TAC o SPEC `(t:C->C) o (s:C->C)`) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "RG" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          SIMP_TAC[]];
        DISCH_TAC THEN
        SUBGOAL_THEN
         `inverse (t:C->C) o (s':C->C) IN
          group_carrier(galois_group(padic_integer_ring p,c)
                         (h o padic_integer_inclusion p))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN CONJ_TAC THENL
           [MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "RG" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        USE_THEN "rep" (fun th -> MP_TAC(MATCH_MP th (ASSUME
         `inverse (t:C->C) o (s':C->C) IN
          group_carrier(galois_group(padic_integer_ring p,c)
                         (h o padic_integer_inclusion p))`))) THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x0")) THEN
        EXISTS_TAC `(rep:(C->C)->C->C)(inverse (t:C->C) o (s':C->C))` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        USE_THEN "uni'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "RG" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        X_GEN_TAC `z:C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        USE_THEN "x0" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(z:C) IN O`))) THEN
        REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(MATCH_MP PERMUTES_INVERSES (MATCH_MP GALOIS_GROUP_PERMUTES
         (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))) THEN
        SIMP_TAC[]];
      X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN USE_THEN "Oint" MATCH_MP_TAC THEN
      USE_THEN "Ost" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "RG" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`t:C->C`; `s:C->C`] THEN STRIP_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `(t:C->C) o (s:C->C)`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "RG" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:C` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  (* assembly *)
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "desc" ACCEPT_TAC;
    USE_THEN "Oint" ACCEPT_TAC;
    USE_THEN "Ost" ACCEPT_TAC;
    USE_THEN "GO" ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`R:(C->C)->bool`; `n:num`; `b:num->C`; `d:num->C`;
    `ring_mul c ((b:num->C) 0) ((d:num->C) 0)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "uniqO" ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "bO" MATCH_MP_TAC; USE_THEN "dO" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "span" ACCEPT_TAC;
    USE_THEN "transp" ACCEPT_TAC;
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "bO" MATCH_MP_TAC; USE_THEN "dO" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "dual" (fun th -> MP_TAC(MATCH_MP th
      (CONJ (ASSUME `0 < (n:num)`) (ASSUME `0 < (n:num)`)))) THEN
    REWRITE_TAC[];
    USE_THEN "trZ" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Unit Kummer => flat.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The main theorem: rh into GL_2(A), A finite with p^N = 0, open kernel,    *)
(* upper triangular [chi1, cc; 0, chi2] in a unimodular basis (e1,e2), with  *)
(* the corner hypotheses of FLT/inertiakummer.ml and unit Kummer data,       *)
(* is a flat_galois_module over Z_p. U = {chi2 = 1} is open (it contains     *)
(* the open lift_kernel, local lemma M1) and normal; its level L             *)
(* (PADIC_UNRAMIFIED_LEVEL_EXISTS) and the trace data of O_L                 *)
(* (PADIC_UNRAMIFIED_TRACE_DESCENT_DATA); on Gal(c/O_L) cc is the Kummer     *)
(* cocycle (PADIC_UNRAMIFIED_KUMMER_COCYCLE) and the u_i are units of O_L,   *)
(* so HOPF_ORDER_UNIT_KUMMER_EXTENSION gives a Hopf order over O_L; the      *)
(* greatest one (HOPF_ORDER_GREATEST), twist-stable                          *)
(* (HOPF_ORDER_GREATEST_TWIST), descends to Z_p (HOPF_ORDER_TRACE_DESCENT),  *)
(* and HOPF_ORDER_FLAT_GALOIS_MODULE concludes.                              *)

let FLAT_GALOIS_MODULE_PADIC_UNIT_KUMMER = prove
 (`!p (c:C ring) h g (A:R ring) N zeta (rh:(C->C)->R^2^2) e1 e2
   chi1 chi2 cc n (x:num->C) (u:num->C) (a:num->R).
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!y. y IN ring_carrier c
             ==> (g y <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) y)) /\
        FINITE(ring_carrier A) /\ ring_of_num A (p EXP N) = ring_0 A /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        group_homomorphism
         (galois_group(padic_integer_ring p,c) (h o padic_integer_inclusion p),
          general_linear_group A) rh /\
        open_in (krull_topology(padic_integer_ring p,c)
                   (h o padic_integer_inclusion p))
          (lift_kernel (galois_group(padic_integer_ring p,c)
                          (h o padic_integer_inclusion p))
             (dimindex(:2)) A (matrix_action A rh)) /\
        e1 IN group_carrier(FST(free_module A {j:num | j < dimindex(:2)})) /\
        e2 IN group_carrier(FST(free_module A {j:num | j < dimindex(:2)})) /\
        ring_unit A (ring_sub A (ring_mul A (e1 0) (e2 1))
                                (ring_mul A (e1 1) (e2 0))) /\
        (!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p))
             ==> chi1 s IN ring_carrier A /\ chi2 s IN ring_carrier A /\
                 cc s IN ring_carrier A /\
                 ring_unit A (chi1 s) /\ ring_unit A (chi2 s)) /\
        (!s t. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
               t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p))
               ==> chi1(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) =
                   ring_mul A (chi1 s) (chi1 t) /\
                   chi2(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) =
                   ring_mul A (chi2 s) (chi2 t) /\
                   cc(group_mul (galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) s t) =
                   ring_add A (ring_mul A (chi1 s) (cc t))
                              (ring_mul A (cc s) (chi2 t))) /\
        (!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p))
             ==> matrix_action A rh s e1 =
                 SND(free_module A {j:num | j < dimindex(:2)}) (chi1 s) e1 /\
                 matrix_action A rh s e2 =
                 group_mul (FST(free_module A {j:num | j < dimindex(:2)}))
                   (SND(free_module A {j:num | j < dimindex(:2)}) (cc s) e1)
                   (SND(free_module A {j:num | j < dimindex(:2)}) (chi2 s)
                      e2)) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> chi2 t = ring_1 A) /\
        (!s e. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
               (!z. z IN ring_carrier c /\
                    ring_pow c z (p EXP N) = ring_1 c
                    ==> s z = ring_pow c z e)
               ==> ring_mul A (chi1 s) (chi2 s) = ring_of_num A e) /\
        (!i. 1 <= i /\ i <= n
             ==> x i IN ring_carrier c /\ u i IN ring_carrier c /\
                 g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i) /\
                 ring_pow c (x i) (p EXP N) = u i /\
                 a i IN ring_carrier A) /\
        (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!i. 1 <= i /\ i <= n
                    ==> t(x i) = ring_mul c (ring_pow c zeta (k i)) (x i))
               ==> cc t = ring_sum A (1..n)
                            (\i. ring_mul A (ring_of_num A (k i)) (a i)))
        ==> flat_galois_module (padic_integer_ring p,c)
              (h o padic_integer_inclusion p)
              (FST(free_module A {j:num | j < dimindex(:2)}))
              (matrix_action A rh)`,
  let K2_LOCAL_M1 = prove
   (`!(A:R ring) (e1:num->R) e2 c1 c2.
          e1 IN group_carrier(FST(free_module A {j:num | j < dimindex(:2)})) /\
          e2 IN group_carrier(FST(free_module A {j:num | j < dimindex(:2)})) /\
          ring_unit A (ring_sub A (ring_mul A (e1 0) (e2 1))
                                  (ring_mul A (e1 1) (e2 0))) /\
          c1 IN ring_carrier A /\ c2 IN ring_carrier A /\
          group_mul (FST(free_module A {j:num | j < dimindex(:2)}))
            (SND(free_module A {j:num | j < dimindex(:2)}) c1 e1)
            (SND(free_module A {j:num | j < dimindex(:2)}) c2 e2) = e2
          ==> c2 = ring_1 A`,
    REWRITE_TAC[DIMINDEX_2] THEN REPEAT GEN_TAC THEN
    INTRO_TAC "he1 he2 hdet hc1 hc2 heq" THEN
    SUBGOAL_THEN
     `(e1:num->R) 0 IN ring_carrier A /\ e1 1 IN ring_carrier A /\
      (e2:num->R) 0 IN ring_carrier A /\ e2 1 IN ring_carrier A`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `(e1:num->R) IN group_carrier(FST(free_module A {j:num | j < 2}))`) THEN
      MP_TAC(ASSUME
       `(e2:num->R) IN group_carrier(FST(free_module A {j:num | j < 2}))`) THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add A (ring_mul A c1 ((e1:num->R) 0))
                 (ring_mul A c2 ((e2:num->R) 0)) =
      e2 0 /\
      ring_add A (ring_mul A c1 (e1 1)) (ring_mul A c2 (e2 1)) = e2 1`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "heq" (fun th -> MP_TAC(AP_THM th `0`) THEN
                                MP_TAC(AP_THM th `1`)) THEN
      REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM; ARITH];
      ALL_TAC] THEN
    USE_THEN "hdet" (MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
    DISCH_THEN(X_CHOOSE_THEN `dv:R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(RING_RULE
     `!r c1 c2 a0 a1 b0 b1 dv:A.
        c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
        a0 IN ring_carrier r /\ a1 IN ring_carrier r /\
        b0 IN ring_carrier r /\ b1 IN ring_carrier r /\
        dv IN ring_carrier r /\
        ring_add r (ring_mul r c1 a0) (ring_mul r c2 b0) = b0 /\
        ring_add r (ring_mul r c1 a1) (ring_mul r c2 b1) = b1 /\
        ring_mul r (ring_sub r (ring_mul r a0 b1) (ring_mul r a1 b0)) dv =
        ring_1 r
        ==> c2 = ring_1 r`) THEN
    MAP_EVERY EXISTS_TAC
     [`c1:R`; `(e1:num->R) 0`; `(e1:num->R) 1`; `(e2:num->R) 0`;
      `(e2:num->R) 1`; `dv:R`] THEN
    ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "hp hp2 hc hh hg hint hA hpN hz hzo hrh hker he1 he2 hdet hval
             hmul hact hin2 hcyc hx hkum" THEN
  (* fields, characteristic, Z_p *)
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1 c = ring_0(c:C ring)) /\
    galois_extension(padic_number_field p,c)
      h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,c)
      (h o padic_integer_inclusion p) /\
    PID(padic_integer_ring p)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
             ==> t y = y)
        ==> ?a b. a IN ring_carrier(padic_integer_ring p) /\
                  b IN ring_carrier(padic_integer_ring p) /\
                  ~(b = ring_0(padic_integer_ring p)) /\
                  ring_mul c ((h o padic_integer_inclusion p) b) y =
                  ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p) a`
  (LABEL_TAC "descZ") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                   `c:C ring`; `padic_integer_inclusion p`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`; `y:C`]
      FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  (* the module M = A^2 and the action *)
  MP_TAC(ISPECL [`A:R ring`;
                 `galois_group(padic_integer_ring p,c)
                   ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p)`;
                 `rh:(C->C)->R^2^2`] GROUP_MODULE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gmod") THEN
  USE_THEN "gmod" (MP_TAC o GEN_REWRITE_RULE I [group_module]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "gact") (LABEL_TAC "mhom"))) THEN
  SUBGOAL_THEN
   `abelian_group(FST(free_module (A:R ring) {j:num | j < dimindex(:2)})) /\
    FINITE(group_carrier
            (FST(free_module (A:R ring) {j:num | j < dimindex(:2)}))) /\
    (!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p))
         ==> group_homomorphism
               (FST(free_module A {j:num | j < dimindex(:2)}),
                FST(free_module A {j:num | j < dimindex(:2)}))
               (matrix_action A (rh:(C->C)->R^2^2) s) /\
             IMAGE (matrix_action A rh s)
               (group_carrier(FST(free_module A {j:num | j < dimindex(:2)}))) =
             group_carrier(FST(free_module A {j:num | j < dimindex(:2)})))`
  (CONJUNCTS_THEN2 (LABEL_TAC "Mab")
    (CONJUNCTS_THEN2 (LABEL_TAC "Mfin") (LABEL_TAC "Mhom"))) THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`A:R ring`; `FST(free_module (A:R ring) {j:num | j < dimindex(:2)})`;
        `SND(free_module (A:R ring) {j:num | j < dimindex(:2)})`]
       MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
      MATCH_MP_TAC FINITE_FREE_MODULE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPEC `A:R ring`
          MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
        USE_THEN "mhom" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:num->R` THEN
        EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `z:num->R` STRIP_ASSUME_TAC) THEN
          ASM_REWRITE_TAC[] THEN
          USE_THEN "gact" (MATCH_MP_TAC o CONJUNCT1 o
            GEN_REWRITE_RULE I [group_action]) THEN
          ASM_REWRITE_TAC[];
          DISCH_TAC THEN
          MP_TAC(ISPECL
           [`galois_group(padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p)`;
            `group_carrier
              (FST(free_module (A:R ring) {j:num | j < dimindex(:2)}))`;
            `matrix_action A (rh:(C->C)->R^2^2)`; `s:C->C`]
           GROUP_ACTION_BIJECTIVE) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:num->R`) THEN
          ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]]]];
    ALL_TAC] THEN
  (* chi2 on the Galois group *)
  SUBGOAL_THEN
   `!s t. s IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
          t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p))
          ==> (chi2:(C->C)->R) (s o t) = ring_mul A (chi2 s) (chi2 t)`
  (LABEL_TAC "c2mul") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hmul" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p)) /\
      (t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))) THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(I:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `galois_group(padic_integer_ring p,c)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p)` GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi2:(C->C)->R) I = ring_1 A` ASSUME_TAC THENL
   [USE_THEN "c2mul" (fun th -> MP_TAC(MATCH_MP th (CONJ
     (ASSUME `(I:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p))`)
     (ASSUME `(I:C->C) IN
              group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p))`)))) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    USE_THEN "hval" (fun th -> MP_TAC(last(CONJUNCTS(MATCH_MP th (ASSUME
     `(I:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))))) THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `v:R` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC(RING_RULE
     `!r x v:A. x IN ring_carrier r /\ v IN ring_carrier r /\
                ring_mul r x x = x /\ ring_mul r x v = ring_1 r
                ==> x = ring_1 r`) THEN
    EXISTS_TAC `v:R` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p))
        ==> inverse t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
            ring_mul A ((chi2:(C->C)->R) t) (chi2(inverse t)) = ring_1 A`
  (LABEL_TAC "c2inv") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `inverse (t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]] THEN
    USE_THEN "c2mul" (fun th -> MP_TAC(MATCH_MP th (CONJ
     (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p))`)
     (ASSUME `inverse (t:C->C) IN
              group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p))`)))) THEN
    SUBGOAL_THEN `(t:C->C) o inverse t = I` SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group(padic_integer_ring p,c)
          ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)`; `t:C->C`] GROUP_MUL_RINV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* U = {t | chi2 t = 1}: normal, open, containing inertia *)
  SUBGOAL_THEN
   `{t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
         (chi2:(C->C)->R) t = ring_1 A} normal_subgroup_of
    galois_group(padic_integer_ring p,c)
      (h o
       padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; subgroup_of; SUBSET;
                FORALL_IN_IMAGE] THEN
    REWRITE_TAC[group_conjugation; CONJUNCT2 GALOIS_GROUP; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "c2inv" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "hval" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `inverse (t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))) THEN
      UNDISCH_TAC
       `ring_mul A (ring_1 A) ((chi2:(C->C)->R) (inverse t)) = ring_1 A` THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "c2mul" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`)
       (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LID THEN
      REWRITE_TAC[RING_1];
      X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN X_GEN_TAC `t:C->C` THEN
      STRIP_TAC THEN
      USE_THEN "c2inv" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))) THEN
      SUBGOAL_THEN
       `(t:C->C) o inverse s IN
        group_carrier(galois_group(padic_integer_ring p,c)
                       (h o padic_integer_inclusion p))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "c2mul" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`)
       (ASSUME `(t:C->C) o inverse s IN
                group_carrier(galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p))`))]) THEN
      USE_THEN "c2mul" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`)
       (ASSUME `inverse (s:C->C) IN
                group_carrier(galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p))`))]) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "hval" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `inverse (s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))) THEN
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in (krull_topology(padic_integer_ring p,c)
              (h o
               padic_integer_inclusion p))
      {t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                               (h o padic_integer_inclusion p)) /\
           (chi2:(C->C)->R) t = ring_1 A}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`; `padic_integer_ring p`; `c:C ring`;
      `{t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                                (h o
                                 padic_integer_inclusion p)) /\
            (chi2:(C->C)->R) t = ring_1 A}`]
      OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_IMP_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p`; `padic_integer_ring p`; `c:C ring`;
      `lift_kernel (galois_group(padic_integer_ring p,c)
                     (h o
                      padic_integer_inclusion p))
         (dimindex(:2)) (A:R ring) (matrix_action A (rh:(C->C)->R^2^2))`]
      OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN USE_THEN "gmod" ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    USE_THEN "hker" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s0:C->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `lift_kernel (galois_group(padic_integer_ring p,c)
                    (h o
                     padic_integer_inclusion p))
        (dimindex(:2)) (A:R ring) (matrix_action A (rh:(C->C)->R^2^2))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; lift_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "tker")) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC K2_LOCAL_M1 THEN
    MAP_EVERY EXISTS_TAC [`e1:num->R`; `e2:num->R`; `(cc:(C->C)->R) t`] THEN
    USE_THEN "hval" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hact" (fun th -> REWRITE_TAC[GSYM(CONJUNCT2(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`)))]) THEN
    USE_THEN "tker" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the level L (PADIC_UNRAMIFIED_LEVEL_EXISTS) *)
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
    `{t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o
                               padic_integer_inclusion p)) /\
          (chi2:(C->C)->R) t = ring_1 A}`; `n:num`; `u:num->C`]
    PADIC_UNRAMIFIED_LEVEL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "hin2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "hx" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `1 <= i /\ i <= n`))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `L:C->bool` (CONJUNCTS_THEN2 (LABEL_TAC "Lgal")
      (CONJUNCTS_THEN2 (LABEL_TAC "Lin") (CONJUNCTS_THEN2 (LABEL_TAC "Lu")
        (LABEL_TAC "LU")))))] THEN
  (* O_L and its trace data (PADIC_UNRAMIFIED_TRACE_DESCENT_DATA) *)
  ABBREV_TAC `O = {x:C | x IN L /\ (g:C->real) x <= &1}` THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
    `L:C->bool`; `O:C->bool`] PADIC_UNRAMIFIED_TRACE_DESCENT_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Osub")
   (CONJUNCTS_THEN2 (LABEL_TAC "imO") (CONJUNCTS_THEN2 (LABEL_TAC "OPID")
    (CONJUNCTS_THEN2 (LABEL_TAC "Omono") (CONJUNCTS_THEN2 (LABEL_TAC "Odesc")
     (CONJUNCTS_THEN2 (LABEL_TAC "Oint") (CONJUNCTS_THEN2 (LABEL_TAC "Ost")
      (CONJUNCTS_THEN2 (LABEL_TAC "GO")
       (X_CHOOSE_THEN `R:(C->C)->bool` (X_CHOOSE_THEN `nb:num`
        (X_CHOOSE_THEN `b:num->C` (X_CHOOSE_THEN `d:num->C`
         (X_CHOOSE_THEN `th:C` (LABEL_TAC "tdata")))))))))))))) THEN
  (* Gal(c/O_L) lies in Gc, has chi2 = 1 and fixes the u_i *)
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subring_generated c O,c) I)
        ==> t IN group_carrier(galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
            (chi2:(C->C)->R) t = ring_1 A /\
            (!i. 1 <= i /\ i <= n ==> t((u:num->C) i) = u i)`
  (LABEL_TAC "GL") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "GO" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) I)`)))
    THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "LU" (fun th -> MP_TAC(MATCH_MP th (CONJ
       (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                           (h o padic_integer_inclusion p))`)
       (ASSUME `!x:C. x IN L ==> (t:C->C) x = x`)))) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "Lu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the unit radicands are units of O_L *)
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n ==> ring_unit (subring_generated c O) ((u:num->C) i)`
  (LABEL_TAC "uunit") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "hx" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `1 <= i /\ i <= n`))) THEN
    SUBGOAL_THEN `(L:C->bool) subfield_of c` ASSUME_TAC THENL
     [USE_THEN "Lgal" (MP_TAC o GEN_REWRITE_RULE I
        [IN_FINITE_GALOIS_SUBFIELDS]) THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:num->C) i IN L` ASSUME_TAC THENL
     [USE_THEN "Lu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `absolute_value c (g:C->real)` ASSUME_TAC THENL
     [USE_THEN "hg" (ACCEPT_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE);
      ALL_TAC] THEN
    SUBGOAL_THEN `~((u:num->C) i = ring_0 c)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(MATCH_MP ABSOLUTE_VALUE_0 (ASSUME `absolute_value c (g:C->real)`))
      THEN UNDISCH_TAC `(g:C->real)((u:num->C) i) = &1` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul c ((u:num->C) i) (ring_inv c (u i)) = ring_1 c`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real)(ring_inv c ((u:num->C) i)) = &1` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(u:num->C) i`;
                     `ring_inv c ((u:num->C) i)`] ABSOLUTE_VALUE_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`] ABSOLUTE_VALUE_1) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    USE_THEN "Osub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    SUBGOAL_THEN `!y:C. y IN L /\ (g:C->real) y = &1 ==> y IN O`
    ASSUME_TAC THENL
     [EXPAND_TAC "O" THEN SIMP_TAC[IN_ELIM_THM; REAL_LE_REFL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_inv c ((u:num->C) i)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBFIELD_INV];
    ALL_TAC] THEN
  (* the Kummer cocycle where chi2 = 1 (PADIC_UNRAMIFIED_KUMMER_COCYCLE) *)
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
    `A:R ring`; `N:num`; `zeta:C`; `chi1:(C->C)->R`; `chi2:(C->C)->R`;
    `cc:(C->C)->R`; `n:num`; `x:num->C`; `u:num->C`; `a:num->R`]
    PADIC_UNRAMIFIED_KUMMER_COCYCLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kc")] THEN
  (* a Hopf order over O_L (HOPF_ORDER_UNIT_KUMMER_EXTENSION) *)
  MP_TAC(ISPECL
   [`subring_generated c (O:C->bool)`; `c:C ring`; `I:C->C`; `A:R ring`;
    `p:num`; `N:num`; `zeta:C`; `rh:(C->C)->R^2^2`; `e1:num->R`;
    `e2:num->R`; `chi1:(C->C)->R`; `cc:(C->C)->R`; `n:num`; `x:num->C`;
    `u:num->C`; `a:num->R`] HOPF_ORDER_UNIT_KUMMER_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      USE_THEN "Omono" ACCEPT_TAC;
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC
       `galois_group(padic_integer_ring p,c)
         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
          padic_integer_inclusion p)` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "GL" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) I)`))));
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      USE_THEN "GL" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) I)`)))
      THEN
      USE_THEN "hval" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))) THEN
      USE_THEN "hact" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MATCH_MP (MATCH_MP MODULE_1_SMUL_GEN (ISPECL
        [`A:R ring`; `{j:num | j < dimindex(:2)}`] MODULE_FREE_MODULE))
        (ASSUME `(e2:num->R) IN
                 group_carrier
                  (FST(free_module A {j:num | j < dimindex(:2)}))`)];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `e:num`] THEN STRIP_TAC THEN
      USE_THEN "GL" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) I)`)))
      THEN
      USE_THEN "hval" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p))`))) THEN
      USE_THEN "hcyc" (fun th -> MP_TAC(MATCH_MP th (CONJ
       (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                           (h o padic_integer_inclusion p))`)
       (ASSUME `!z:C. z IN ring_carrier c /\
                      ring_pow c z (p EXP N) = ring_1 c
                      ==> (t:C->C) z = ring_pow c z e`)))) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[MATCH_MP RING_MUL_RID
        (ASSUME `(chi1:(C->C)->R) t IN ring_carrier A`)];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "hx" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `1 <= i /\ i <= n`))) THEN
      ASM_REWRITE_TAC[I_THM] THEN USE_THEN "uunit" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`] THEN STRIP_TAC THEN
      USE_THEN "GL" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) I)`)))
      THEN USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `B:((num->R)->C)->bool`)] THEN
  (* the greatest Hopf order over O_L *)
  MP_TAC(ISPECL
   [`subring_generated c (O:C->bool)`; `c:C ring`; `I:C->C`;
    `FST(free_module (A:R ring) {j:num | j < dimindex(:2)})`;
    `matrix_action A (rh:(C->C)->R^2^2)`; `B:((num->R)->C)->bool`]
    HOPF_ORDER_GREATEST) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN USE_THEN "Mhom" MATCH_MP_TAC THEN
    USE_THEN "GL" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(subring_generated c O,c) I)`))));
    DISCH_THEN(X_CHOOSE_THEN `D:((num->R)->C)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Dmax")))] THEN
  (* twist stability (HOPF_ORDER_GREATEST_TWIST) *)
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `FST(free_module (A:R ring) {j:num | j < dimindex(:2)})`;
    `matrix_action A (rh:(C->C)->R^2^2)`; `O:C->bool`;
    `D:((num->R)->C)->bool`] HOPF_ORDER_GREATEST_TWIST) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "Mhom" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))));
    DISCH_THEN(LABEL_TAC "Dtw")] THEN
  (* descent to Z_p (HOPF_ORDER_TRACE_DESCENT) *)
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `FST(free_module (A:R ring) {j:num | j < dimindex(:2)})`;
    `matrix_action A (rh:(C->C)->R^2^2)`; `O:C->bool`;
    `D:((num->R)->C)->bool`; `R:(C->C)->bool`; `nb:num`; `b:num->C`;
    `d:num->C`; `th:C`] HOPF_ORDER_TRACE_DESCENT) THEN
  ANTS_TAC THENL
   [USE_THEN "tdata" STRIP_ASSUME_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "Mhom" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))));
    DISCH_THEN(LABEL_TAC "D0")] THEN
  (* flatness over Z_p *)
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `FST(free_module (A:R ring) {j:num | j < dimindex(:2)})`;
    `matrix_action A (rh:(C->C)->R^2^2)`] HOPF_ORDER_FLAT_GALOIS_MODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "Mhom" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME
     `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))`))));
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "D0" (fun th -> EXISTS_TAC(rand(concl th)) THEN ACCEPT_TAC th));;
