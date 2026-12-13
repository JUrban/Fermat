(* ========================================================================= *)
(* Local fields: the first cohomology of a twisted cyclotomic line over Q_p. *)
(* Let c be an algebraically closed field, algebraic over Q_p along h, with  *)
(* a nonarchimedean absolute value g whose unit ball is the integral closure *)
(* of Z_p, and let M be a finite discrete module of dimension 1 over a       *)
(* finite field k of characteristic p <> 2 for G = Gal(c/Q_p), on which the  *)
(* g-inertia acts through the mod-p cyclotomic character chi but G does not. *)
(* Then H^1(G,M) is finite of dimension at most 1                            *)
(* (PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1). The route is direct twisted *)
(* Kummer theory.                                                            *)
(*                                                                           *)
(* Sections 1-6 reduce to the level of an unramified twist. G acts on M by a *)
(* character rho (PADIC_LINE_MODULE_CHARACTER), and eta = rho / chi is       *)
(* trivial on the g-inertia and continuous. Such an eta is trivial on H =    *)
(* Gal(c/L), L = Q_p(mu_(q-1)), q = p^N, N = |k| - 1                         *)
(* (PADIC_UNRAMIFIED_CHARACTER_LEVEL), and if eta is nontrivial, eta f <> 1  *)
(* for a Frobenius lift f (PADIC_UNRAMIFIED_CHARACTER_FROBENIUS). For p <>   *)
(* 2, H moves a primitive p-th root of unity, as g(1 - zeta)^(p-1) = g(p)    *)
(* and L has the value group of Q_p (PADIC_ROOTS_OF_UNITY_LEVEL_PRIME_ROOT). *)
(* So M has no nonzero H-invariants and a cocycle principal on H is          *)
(* principal on G (TWISTED_COCYCLE_RESTRICTION_PRINCIPAL).                   *)
(*                                                                           *)
(* Sections 7-11 give the count. A cocycle has coordinates r: G -> k with    *)
(* r(st) = r s + rho s r t (GROUP_MODULE_LINE_COCYCLE_COORDINATES). For an   *)
(* additive character psi: k -> mu_p and a in k, psi(a r) is a unit cocycle  *)
(* of H, so t alpha = psi(a r t) alpha on H for some alpha in c (Hilbert 90; *)
(* PADIC_TWISTED_KUMMER_ELEMENTS), and the valuation of alpha^p is 0 mod p,  *)
(* so alpha can be taken with g0(alpha^p) = 1                                *)
(* (PADIC_TWISTED_KUMMER_UNIT_ELEMENTS). The unit logarithm lam(w) = (w^Q -  *)
(* 1)/p mod m_L, Q = q - 1 (PADIC_GALOIS_SUBFIELD_UNIT_LOG), turns a |->     *)
(* alpha_a^p into an additive phi: k -> O_L/m_L with phi(xi a)^p = phi a, xi *)
(* = eta f, and phi determines the class of the cocycle                      *)
(* (PADIC_TWISTED_KUMMER_CLASS_MAP). Such phi number at most |k|             *)
(* (FROBENIUS_TWISTED_ADDITIVE_CARD_LE), so |H^1| <= |k|                     *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_CARD_LE).                                  *)
(* ========================================================================= *)

needs "FLT/localfield_brauerunr.ml";;
needs "FLT/localfield_kummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Lines and twisted cocycles. A finite module of dimension 1 over a field   *)
(* is k x0 for any x0 <> 0, with unique coordinates                          *)
(* (MODULE_DIMENSION_1_GENERATOR), so a group acts on it by a character rho  *)
(* into the units (GROUP_MODULE_DIMENSION_1_CHARACTER). In coordinates a     *)
(* cocycle y satisfies y(st) = y s + rho s y t. Then y(s t s^-1) = rho s y t *)
(* + (1 - rho t) y s (TWISTED_COCYCLE_CONJUGATE), and if y = (rho - 1) m on  *)
(* the conjugates of one t0 with rho t0 <> 1, then y = (rho - 1) m           *)
(* everywhere (TWISTED_COCYCLE_RESTRICTION_PRINCIPAL). The coordinates of a  *)
(* continuous cocycle of a discrete line form such a y, continuous into k,   *)
(* and y - y' = (rho - 1) b exactly when the two cocycles differ by a        *)
(* principal one (GROUP_MODULE_LINE_COCYCLE_COORDINATES).                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_DIMENSION_1_GENERATOR = prove
 (`!(k:K ring) (M:X group#(K->X->X)).
        field k /\ module k M /\ FINITE(group_carrier(FST M)) /\
        module_dimension k M = 1
        ==> ?x0. x0 IN group_carrier(FST M) /\ ~(x0 = group_id(FST M)) /\
                 !x. x IN group_carrier(FST M)
                     ==> ?!a. a IN ring_carrier k /\ x = SND M a x0`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`k:K ring`; `G:X group`; `e:K->X->X`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `G:X group`; `e:K->X->X`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  MP_TAC(ISPECL [`k:K ring`; `(G:X group,(e:K->X->X))`]
    FINITE_IMP_FINITELY_GENERATED_MODULE) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:X->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:X group`; `e:K->X->X`; `b:X->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(b:X->bool) HAS_SIZE 1` MP_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:X` SUBST_ALL_TAC) THEN
  EXISTS_TAC `x0:X` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  SUBGOAL_THEN `(x0:X) IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `(G:X group,(e:K->X->X))`; `{x0:X}`]
      MODULE_INDEPENDENT_NONZERO) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FST; IN_SING];
    ALL_TAC] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC `module_span (k:K ring) (G,(e:K->X->X)) {x0:X} =
                 group_carrier G` THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `a':K`] THEN STRIP_TAC THEN
  UNDISCH_TAC `module_independent (k:K ring) (G,(e:K->X->X)) {x0:X}` THEN
  REWRITE_TAC[module_independent] THEN
  DISCH_THEN(MP_TAC o SPECL [`{x0:X}`; `\z:X. ring_sub (k:K ring) a a'`] o
             CONJUNCT2) THEN
  REWRITE_TAC[FINITE_SING; SUBSET_REFL; IN_SING; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[RING_SUB; GROUP_SUM_SING] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `G:X group`; `e:K->X->X`] MODULE_SUB_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:X` &&
      can (find_term ((=) `a:K`)) (concl th))) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:X` &&
      can (find_term ((=) `a':K`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_DIV_REFL; COND_ID];
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let GROUP_MODULE_DIMENSION_1_CHARACTER = prove
 (`!(k:K ring) (G:E group) (M:X group#(K->X->X)) act.
        field k /\ group_module k G M act /\ FINITE(group_carrier(FST M)) /\
        module_dimension k M = 1
        ==> ?rho. group_homomorphism(G,unit_group k) rho /\
                  !t x. t IN group_carrier G /\ x IN group_carrier(FST M)
                        ==> act t x = SND M (rho t) x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:K ring`; `G:E group`; `A:X group`; `e:K->X->X`; `act:E->X->X`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "in")
   (CONJUNCTS_THEN2 (LABEL_TAC "one") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "lin")))))))) THEN
  MP_TAC(ISPECL [`k:K ring`; `(A:X group,(e:K->X->X))`]
    MODULE_DIMENSION_1_GENERATOR) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:X` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gen")))) THEN
  MP_TAC(ISPECL [`k:K ring`; `A:X group`; `e:K->X->X`] MODULE_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "smul") THEN
  MP_TAC(ISPECL [`k:K ring`; `A:X group`; `e:K->X->X`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "smulin") THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
          (e:K->X->X) a (x0:X) = e b x0
          ==> a = b`
  (LABEL_TAC "uniq") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "gen" (MP_TAC o SPEC `(e:K->X->X) a x0`) THEN
    ANTS_TAC THENL
     [USE_THEN "smulin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier (G:E group)
        ==> ?a. a IN ring_carrier k /\
                (act:E->X->X) t (x0:X) = (e:K->X->X) a x0`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "gen" (MP_TAC o SPEC `(act:E->X->X) t x0`) THEN
    ANTS_TAC THENL
     [USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]);
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:E->K` (LABEL_TAC "rho")) THEN
  EXISTS_TAC `rho:E->K` THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier G /\ x IN group_carrier A
          ==> (act:E->X->X) t x = (e:K->X->X) (rho t) x`
  (LABEL_TAC "act") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "gen" (MP_TAC o SPEC `x:X`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:K` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o
      CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    USE_THEN "rho" (STRIP_ASSUME_TAC o C MP
                    (ASSUME `(t:E) IN group_carrier G`) o
                    SPEC `t:E`) THEN
    USE_THEN "lin" (MP_TAC o SPECL [`t:E`; `b:K`; `x0:X`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(act:E->X->X) t x0`)) THEN
    USE_THEN "smul" (fun th ->
      let bk = ASSUME `(b:K) IN ring_carrier k`
      and rk = ASSUME `(rho:E->K) t IN ring_carrier k`
      and xa = ASSUME `(x0:X) IN group_carrier A` in
      SUBST1_TAC(SYM(MP (SPECL [`b:K`; `(rho:E->K) t`; `x0:X`] th)
                        (CONJ bk (CONJ rk xa)))) THEN
      SUBST1_TAC(SYM(MP (SPECL [`(rho:E->K) t`; `b:K`; `x0:X`] th)
                        (CONJ rk (CONJ bk xa))))) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!s t. s IN group_carrier G /\ t IN group_carrier G
          ==> (rho:E->K)(group_mul G s t) = ring_mul k (rho s) (rho t)`
  (LABEL_TAC "rmul") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rho" (fun th ->
      let sG = ASSUME `(s:E) IN group_carrier G`
      and tG = ASSUME `(t:E) IN group_carrier G` in
      let stG = MATCH_MP GROUP_MUL (CONJ sG tG) in
      MAP_EVERY (fun m -> STRIP_ASSUME_TAC(MP (SPEC (lhand(concl m)) th) m))
                [sG; tG; stG]) THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `(act:E->X->X) (group_mul G s t) x0`)) THEN
    USE_THEN "mul" (MP_TAC o SPECL [`s:E`; `t:E`; `x0:X`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(act:E->X->X) t x0`)) THEN
    USE_THEN "lin" (MP_TAC o SPECL [`s:E`; `(rho:E->K) t`; `x0:X`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(act:E->X->X) s x0`)) THEN
    USE_THEN "smul" (fun th ->
      let tk = ASSUME `(rho:E->K) t IN ring_carrier k`
      and sk = ASSUME `(rho:E->K) s IN ring_carrier k`
      and xa = ASSUME `(x0:X) IN group_carrier A` in
      SUBST1_TAC(SYM(MP (SPECL [`(rho:E->K) t`; `(rho:E->K) s`; `x0:X`] th)
                        (CONJ tk (CONJ sk xa)))) THEN
      SUBST1_TAC(SYM(MP (SPECL [`(rho:E->K) s`; `(rho:E->K) t`; `x0:X`] th)
                        (CONJ sk (CONJ tk xa))))) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho:E->K)(group_id G) = ring_1 k` ASSUME_TAC THENL
   [USE_THEN "rho" (STRIP_ASSUME_TAC o C MP (ISPEC `G:E group` GROUP_ID) o
                    SPEC `group_id G:E`) THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(act:E->X->X) (group_id G) x0`)) THEN
    MP_TAC(ISPECL [`k:K ring`; `A:X group`; `e:K->X->X`] MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(x0:X) IN group_carrier A`)]) THEN
    USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "rmul" ACCEPT_TAC] THEN
  X_GEN_TAC `t:E` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
  USE_THEN "rho" (fun th ->
    let tG = ASSUME `(t:E) IN group_carrier G` in
    let itG = MATCH_MP GROUP_INV tG in
    MAP_EVERY (fun m -> STRIP_ASSUME_TAC(MP (SPEC (lhand(concl m)) th) m))
              [tG; itG]) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `(rho:E->K)(group_inv G t)` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "rmul" (fun th ->
    let tG = ASSUME `(t:E) IN group_carrier G` in
    MP_TAC(MP (SPECL [`t:E`; `group_inv G t:E`] th)
              (CONJ tG (MATCH_MP GROUP_INV tG))) THEN
    REWRITE_TAC[MATCH_MP GROUP_MUL_RINV tG]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let TWISTED_COCYCLE_CONJUGATE = prove
 (`!(G:E group) (k:K ring) rho y s t.
        group_homomorphism(G,unit_group k) rho /\
        (!s. s IN group_carrier G ==> y s IN ring_carrier k) /\
        (!s t. s IN group_carrier G /\ t IN group_carrier G
               ==> y(group_mul G s t) =
                   ring_add k (y s) (ring_mul k (rho s) (y t))) /\
        s IN group_carrier G /\ t IN group_carrier G
        ==> y(group_mul G s (group_mul G t (group_inv G s))) =
            ring_add k (ring_mul k (rho s) (y t))
                       (ring_mul k (ring_sub k (ring_1 k) (rho t)) (y s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "coc") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier G ==> (rho:E->K) s IN ring_carrier k) /\
    rho(group_id G) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:E group,unit_group k) (rho:E->K)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y(s:E) IN ring_carrier k /\ y(t:E) IN ring_carrier k /\
    y(group_inv G s:E) IN ring_carrier k /\
    y(group_mul G t (group_inv G s):E) IN ring_carrier k /\
    y(group_id G:E) IN ring_carrier k /\
    y(group_mul G s (group_mul G t (group_inv G s)):E) IN ring_carrier k /\
    rho(s:E) IN ring_carrier k /\ rho(t:E) IN ring_carrier (k:K ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y(group_mul G s (group_mul G t (group_inv G s))) =
    ring_add k (y s)
     (ring_mul k (rho s) (y(group_mul G t (group_inv G s)))) /\
    y(group_mul G t (group_inv G s)) =
    ring_add k (y t) (ring_mul k (rho t) (y(group_inv G s))) /\
    y(group_mul G s (group_inv G s)) =
    ring_add k (y s) (ring_mul k (rho s) (y(group_inv G s))) /\
    y(group_mul G (group_id G) (group_id G)) =
    ring_add k (y(group_id G))
      (ring_mul k (rho(group_id G)) (y(group_id G:E))):K`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "coc" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G s (group_inv G s) = group_id G /\
    group_mul G (group_id G) (group_id G) = group_id (G:E group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in is_eq c && can (find_term ((=) `y:E->K`)) c))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(y:E->K) s IN ring_carrier k`; `(y:E->K) t IN ring_carrier k`;
    `(y:E->K) (group_inv G s) IN ring_carrier k`;
    `(y:E->K) (group_mul G t (group_inv G s)) IN ring_carrier k`;
    `(y:E->K) (group_id G) IN ring_carrier k`;
    `(y:E->K) (group_mul G s (group_mul G t (group_inv G s))) IN
     ring_carrier k`;
    `(rho:E->K) s IN ring_carrier k`; `(rho:E->K) t IN ring_carrier k`] THEN
  SPEC_TAC(`y(group_mul G s (group_mul G t (group_inv G s)):E):K`,`yc:K`) THEN
  SPEC_TAC(`y(group_mul G t (group_inv G s):E):K`,`ytu:K`) THEN
  SPEC_TAC(`y(group_inv G s:E):K`,`yi:K`) THEN
  SPEC_TAC(`y(group_id G:E):K`,`y1:K`) THEN
  SPEC_TAC(`y(s:E):K`,`ys:K`) THEN SPEC_TAC(`y(t:E):K`,`yt:K`) THEN
  SPEC_TAC(`rho(s:E):K`,`rs:K`) THEN SPEC_TAC(`rho(t:E):K`,`rt:K`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC);;

let TWISTED_COCYCLE_RESTRICTION_PRINCIPAL = prove
 (`!(G:E group) (k:K ring) rho y t0 m.
        integral_domain k /\ group_homomorphism(G,unit_group k) rho /\
        (!s. s IN group_carrier G ==> y s IN ring_carrier k) /\
        (!s t. s IN group_carrier G /\ t IN group_carrier G
               ==> y(group_mul G s t) =
                   ring_add k (y s) (ring_mul k (rho s) (y t))) /\
        t0 IN group_carrier G /\ ~(rho t0 = ring_1 k) /\ m IN ring_carrier k /\
        (!s. s IN group_carrier G
             ==> y(group_mul G (group_inv G s) (group_mul G t0 s)) =
                 ring_mul k (ring_sub k (rho t0) (ring_1 k)) m)
        ==> !s. s IN group_carrier G
                ==> y s = ring_mul k (ring_sub k (rho s) (ring_1 k)) m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "coc")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "conj")))))))) THEN
  SUBGOAL_THEN `!s. s IN group_carrier G ==> (rho:E->K) s IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G:E group,unit_group k) (rho:E->K)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y(t0:E) = ring_mul k (ring_sub k (rho t0) (ring_1 k)) (m:K)`
  ASSUME_TAC THENL
   [USE_THEN "conj" (MP_TAC o SPEC `group_id G:E`) THEN
    SIMP_TAC[GROUP_ID; GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID;
             ASSUME `(t0:E) IN group_carrier G`];
    ALL_TAC] THEN
  X_GEN_TAC `s:E` THEN DISCH_TAC THEN
  ABBREV_TAC `h' = group_mul G (group_inv G s) (group_mul G t0 (s:E))` THEN
  SUBGOAL_THEN `(h':E) IN group_carrier G /\ group_mul G s h' =
                group_mul G t0 s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h'" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y(h':E) = ring_mul k (ring_sub k (rho(t0:E)) (ring_1 k)) (m:K)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h'" THEN USE_THEN "conj" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (y(t0:E)) (ring_mul k (rho t0) (y s)) =
    ring_add k (y s) (ring_mul k (rho s) (y(h':E))):K`
  MP_TAC THENL
   [USE_THEN "coc" (MP_TAC o SPECL [`t0:E`; `s:E`]) THEN
    USE_THEN "coc" (MP_TAC o SPECL [`s:E`; `h':E`]) THEN
    REWRITE_TAC[ASSUME `(s:E) IN group_carrier G`;
                ASSUME `(h':E) IN group_carrier G`;
                ASSUME `(t0:E) IN group_carrier G`;
                ASSUME `group_mul G s h' = group_mul G t0 (s:E)`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME
              `y(t0:E) = ring_mul k (ring_sub k (rho t0) (ring_1 k)) (m:K)`;
              ASSUME `y(h':E) = ring_mul k (ring_sub k (rho(t0:E)) (ring_1 k))
                      (m:K)`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k (rho(t0:E)) (ring_1 k))
     (ring_sub k (y(s:E)) (ring_mul k (ring_sub k (rho s) (ring_1 k)) m)) =
    ring_0 (k:K ring)`
  MP_TAC THENL
   [MP_TAC(SPEC `t0:E` (ASSUME
      `!s. s IN group_carrier G ==> (rho:E->K) s IN ring_carrier k`)) THEN
    MP_TAC(SPEC `s:E` (ASSUME
      `!s. s IN group_carrier G ==> (rho:E->K) s IN ring_carrier k`)) THEN
    MP_TAC(SPEC `s:E` (ASSUME
      `!s. s IN group_carrier G ==> (y:E->K) s IN ring_carrier k`)) THEN
    REWRITE_TAC[ASSUME `(s:E) IN group_carrier G`;
                ASSUME `(t0:E) IN group_carrier G`] THEN
    UNDISCH_TAC
     `ring_add k (ring_mul k (ring_sub k (rho(t0:E)) (ring_1 k)) m)
                 (ring_mul k (rho t0) (y(s:E))) =
      ring_add k (y s)
       (ring_mul k (rho s)
        (ring_mul k (ring_sub k (rho t0) (ring_1 k)) m)):K` THEN
    MP_TAC(ASSUME `(m:K) IN ring_carrier k`) THEN
    SPEC_TAC(`y(s:E):K`,`ys:K`) THEN SPEC_TAC(`rho(s:E):K`,`rs:K`) THEN
    SPEC_TAC(`rho(t0:E):K`,`rt:K`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:E->K) t0 IN ring_carrier k /\ (rho:E->K) s IN ring_carrier k /\
    (y:E->K) s IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `ring_sub k (rho(t0:E)) (ring_1 k):K`;
   `ring_sub k (y(s:E)) (ring_mul k (ring_sub k (rho s) (ring_1 k)) m):K`]
   INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL; RING_SUB_EQ_0]);;

let GROUP_MODULE_LINE_COCYCLE_COORDINATES = prove
 (`!(k:K ring) G (top:E topology) (M:X group#(K->X->X)) act rho x0.
        field k /\ discrete_group_module k G top M act /\
        x0 IN group_carrier(FST M) /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
               SND M a x0 = SND M b x0 ==> a = b) /\
        (!x. x IN group_carrier(FST M)
             ==> ?a. a IN ring_carrier k /\ x = SND M a x0) /\
        group_homomorphism(G,unit_group k) rho /\
        (!t x. t IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act t x = SND M (rho t) x)
        ==> ?coord.
              (!f. f IN continuous_crossed_homomorphisms G top M act
                   ==> (!t. t IN group_carrier G
                            ==> coord f t IN ring_carrier k) /\
                       (!s t. s IN group_carrier G /\ t IN group_carrier G
                              ==> coord f (group_mul G s t) =
                                  ring_add k (coord f s)
                                   (ring_mul k (rho s) (coord f t))) /\
                       continuous_map (top,discrete_topology(ring_carrier k))
                                      (coord f)) /\
              (!f f'. f IN continuous_crossed_homomorphisms G top M act /\
                      f' IN continuous_crossed_homomorphisms G top M act
                      ==> (group_div (product_group (group_carrier G)
                                        (\g. FST M)) f f' IN
                           principal_crossed_homomorphisms G M act <=>
                           ?b. b IN ring_carrier k /\
                               !t. t IN group_carrier G
                                   ==> coord f t =
                                       ring_add k (coord f' t)
                                        (ring_mul k
                                          (ring_sub k (rho t) (ring_1 k)) b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module (k:K ring) (M:X group#(K->X->X))` ASSUME_TAC THENL
   [ASM_SMT_TAC[discrete_group_module; group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x. a IN ring_carrier k /\ x IN group_carrier(FST M)
           ==> SND M a x IN group_carrier(FST(M:X group#(K->X->X)))) /\
    (!a b x. a IN ring_carrier k /\ b IN ring_carrier k /\
             x IN group_carrier(FST M)
             ==> SND M (ring_add k a b) x =
                 group_mul (FST M) (SND M a x) (SND M b x)) /\
    (!a b x. a IN ring_carrier k /\ b IN ring_carrier k /\
             x IN group_carrier(FST M)
             ==> SND M (ring_mul k a b) x = SND M a (SND M b x)) /\
    (!a b x. a IN ring_carrier k /\ b IN ring_carrier k /\
             x IN group_carrier(FST M)
             ==> SND M (ring_sub k a b) x =
                 group_div (FST M) (SND M a x) (SND M b x))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun th -> MP_TAC(ISPECL [`k:K ring`; `FST(M:X group#(K->X->X))`;
                                        `SND(M:X group#(K->X->X))`] th))
     [MODULE_SUB_SMUL; MODULE_MUL_SMUL; MODULE_ADD_SMUL; MODULE_SMUL] THEN
    ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G ==> (rho:E->K) t IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_homomorphism(G,unit_group k) (rho:E->K)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `crd = \y:X. @b:K. b IN ring_carrier k /\ y =
              SND (M:X group#(K->X->X)) b x0` THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST M)
        ==> (crd:X->K) y IN ring_carrier k /\ SND M (crd y) (x0:X) = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(crd:X->K) y IN ring_carrier k /\ y =
                  SND (M:X group#(K->X->X)) (crd y) (x0:X)`
     (fun th -> MESON_TAC[th]) THEN
    EXPAND_TAC "crd" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k ==>
    (crd:X->K)(SND (M:X group#(K->X->X)) a (x0:X)) = a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      is_eq(rand(snd(strip_forall(concl th)))))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN continuous_crossed_homomorphisms G top M act
        ==> (!t. t IN group_carrier G
                 ==> (f:E->X) t IN group_carrier(FST(M:X group#(K->X->X)))) /\
            (!s t. s IN group_carrier G /\ t IN group_carrier G
                   ==> f(group_mul G s t) =
                       group_mul (FST M) (f s) ((act:E->X->X) s (f t))) /\
            continuous_map (top,discrete_topology(group_carrier(FST M))) f`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\f:E->X. \t:E. (crd:X->K)(f t)` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:E->X` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
      `(f:E->X) IN continuous_crossed_homomorphisms G top (M:X group#(K->X->X))
       (act:E->X->X)`) o
      SPEC `f:E->X` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "continuous_map"
                                 with Failure _ -> false)) (concl th))) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s:E`; `t:E`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:E->X) s IN group_carrier(FST(M:X group#(K->X->X))) /\
        (f:E->X) t IN group_carrier(FST(M:X group#(K->X->X))) /\
        (crd:X->K)((f:E->X) s) IN ring_carrier k /\
        (crd:X->K)((f:E->X) t) IN ring_carrier k /\
        (rho:E->K) s IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:E->X)(group_mul G s t) =
        SND (M:X group#(K->X->X)) (ring_add k ((crd:X->K)(f s))
                (ring_mul k ((rho:E->K) s) (crd(f t)))) (x0:X)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_ADD];
        ASM_SIMP_TAC[RING_MUL; RING_ADD]];
      SUBGOAL_THEN
       `(\t:E. (crd:X->K)((f:E->X) t)) = crd o f` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
        `discrete_topology(group_carrier(FST(M:X group#(K->X->X))))` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_DISCRETE_TOPOLOGY] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:E->X`; `f':E->X`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
    `(f:E->X) IN continuous_crossed_homomorphisms G top (M:X group#(K->X->X))
     (act:E->X->X)`) o
    SPEC `f:E->X` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "continuous_map"
                               with Failure _ -> false)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
    `(f':E->X) IN continuous_crossed_homomorphisms G top (M:X group#(K->X->X))
     (act:E->X->X)`) o
    SPEC `f':E->X` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "continuous_map"
                               with Failure _ -> false)) (concl th))) THEN
  SUBGOAL_THEN
   `!t b. t IN group_carrier G /\ b IN ring_carrier k
          ==> (group_mul (FST M) ((f:E->X) t) (group_inv (FST M) (f' t)) =
               group_mul (FST M) ((act:E->X->X) t (SND M b (x0:X)))
                 (group_inv (FST M) (SND M b x0)) <=>
               (crd:X->K)(f t) =
               ring_add k (crd(f' t))
                (ring_mul k (ring_sub k ((rho:E->K) t) (ring_1 k)) b))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:E`; `b:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (FST M) ((f:E->X) t) (group_inv (FST M) (f' t)) =
      SND M (ring_sub k ((crd:X->K)(f t)) (crd(f' t))) (x0:X) /\
      group_mul (FST M) ((act:E->X->X) t (SND M b (x0:X)))
        (group_inv (FST M) (SND M b x0)) =
      SND M (ring_sub k (ring_mul k ((rho:E->K) t) b) b) x0`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[RING_MUL; group_div];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sub k ((crd:X->K)((f:E->X) t)) (crd(f' t)) =
                ring_sub k (ring_mul k ((rho:E->K) t) b) b` THEN
    CONJ_TAC THENL
     [EQ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
          is_imp(snd(strip_forall(concl th))) &&
          is_eq(rand(snd(strip_forall(concl th)))) &&
          can (find_term ((=) `x0:X`)) (concl th))) THEN
        ASM_SIMP_TAC[RING_SUB; RING_MUL];
        SIMP_TAC[]];
      MP_TAC(ASSUME `(b:K) IN ring_carrier k`) THEN
      SUBGOAL_THEN
       `(crd:X->K)((f:E->X) t) IN ring_carrier k /\ crd(f' t) IN
        ring_carrier k /\
        (rho:E->K) t IN ring_carrier k`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`(crd:X->K)((f:E->X) t)`,`x:K`) THEN
      SPEC_TAC(`(crd:X->K)((f':E->X) t)`,`y:K`) THEN
      SPEC_TAC(`(rho:E->K) t`,`u:K`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
      EQ_TAC THEN RING_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; group_div;
              PRODUCT_GROUP; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(crd:X->K) y` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `t:E` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
      (ASSUME `(t:E) IN group_carrier G`)
      (CONJUNCT1(MATCH_MP (ASSUME `!y. y IN group_carrier(FST M)
        ==> (crd:X->K) y IN ring_carrier k /\ SND M (crd y) (x0:X) = y`)
        (ASSUME `(y:X) IN group_carrier(FST(M:X group#(K->X->X)))`)))))]) o
      check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `f':E->X`)) (concl th))) THEN
    REWRITE_TAC[CONJUNCT2(MATCH_MP (ASSUME `!y. y IN group_carrier(FST M)
        ==> (crd:X->K) y IN ring_carrier k /\ SND M (crd y) (x0:X) = y`)
        (ASSUME `(y:X) IN group_carrier(FST(M:X group#(K->X->X)))`))] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `y:X`)) (concl th) &&
      can (find_term ((=) `f':E->X`)) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SND (M:X group#(K->X->X)) (b:K) (x0:X)` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic quotients. In a finite cyclic group with |G| = N |H|, every        *)
(* element of H is an N-th power (CYCLIC_GROUP_SUBGROUP_INDEX_POW). So if V  *)
(* SUBSET U are normal with G/V finite cyclic and |G/U| = N, every t in U is *)
(* v s^N with v in V (CYCLIC_QUOTIENT_INDEX_POW). The order of p modulo p^N  *)
(* - 1 is N (ORDER_EXP_PRED).                                                *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_GROUP_SUBGROUP_INDEX_POW = prove
 (`!G (H:A->bool) N x.
        cyclic_group G /\ FINITE(group_carrier G) /\ H subgroup_of G /\
        CARD(group_carrier G) = N * CARD H /\ x IN H
        ==> ?y. y IN group_carrier G /\ group_pow G y N = x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cyclic_group]) THEN
  SUBGOAL_THEN `(H:A->bool) SUBSET group_carrier G /\ FINITE H`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[subgroup_of];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier(G:A group)` THEN
      ASM_MESON_TAC[subgroup_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?i. x = group_pow G (a:A) i`
  (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
   [MP_TAC(ISPECL [`G:A group`; `a:A`] FINITE_CYCLIC_GROUP_POWERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A` o MATCH_MP (SET_RULE
      `(s:A->bool) = IMAGE (f:num->A) t ==> !y. y IN s ==> ?i. i IN t /\ y = f
       i`) o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (group_pow G (a:A) i) (CARD(H:A->bool)) = group_id G`
  MP_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
                   `group_pow G (a:A) i`] GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] SUBGROUP_GENERATED_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(CARD(H:A->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id G:A` THEN ASM_MESON_TAC[subgroup_of];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIVIDES_RMUL2_EQ] THEN
  REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
  EXISTS_TAC `group_pow G (a:A) j` THEN
  ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM]);;

let CYCLIC_QUOTIENT_INDEX_POW = prove
 (`!G (U:A->bool) V N t.
        U normal_subgroup_of G /\ V normal_subgroup_of G /\ V SUBSET U /\
        FINITE(group_carrier(quotient_group G V)) /\
        cyclic_group(quotient_group G V) /\
        CARD(group_carrier(quotient_group G U)) = N /\ t IN U
        ==> ?s v. s IN group_carrier G /\ v IN V /\
                  t = group_mul G v (group_pow G s N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `U:A->bool`; `V:A->bool`]
    QUOTIENT_GROUP_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `tr = \X. right_coset G U (@g:A. g IN X)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(U:A->bool) subgroup_of G /\ (V:A->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image(quotient_group G V,quotient_group G U) tr =
    group_carrier(quotient_group G (U:A->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_image] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; group_cosets] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `right_coset G (V:A->bool) x` THEN
    EXPAND_TAC "tr" THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group G (U:A->bool))) /\
    FINITE(group_kernel(quotient_group G V,quotient_group G U)
             (tr:(A->bool)->(A->bool)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `group_image(quotient_group G V,quotient_group G U) tr =
        group_carrier(quotient_group G (U:A->bool))` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[group_image] THEN ASM_SIMP_TAC[FINITE_IMAGE];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(quotient_group G (V:A->bool))` THEN
      ASM_REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group G (V:A->bool))) =
    N * CARD(group_kernel(quotient_group G V,quotient_group G U)
               (tr:(A->bool)->(A->bool)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `CARD(group_carrier(quotient_group G (U:A->bool))) = N` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CARD_EQ_GROUP_IMAGE_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARD_EQ_CARD; CARD_MUL_FINITE; CARD_MUL_C] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G V (t:A) IN
    group_kernel(quotient_group G V,quotient_group G U) tr`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; QUOTIENT_GROUP_ID;
                 IN_GROUP_COSETS] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "tr" THEN ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_group G (V:A->bool)`;
    `group_kernel(quotient_group G V,quotient_group G U)
       (tr:(A->bool)->(A->bool))`;
    `N:num`; `right_coset G V (t:A)`]
    CYCLIC_GROUP_SUBGROUP_INDEX_POW) THEN
  ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_CARRIER; group_cosets; EXISTS_IN_GSPEC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `right_coset G V (t:A) = right_coset G V (group_pow G s N)`
  MP_TAC THENL [ASM_SMT_TAC[QUOTIENT_GROUP_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_POW] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`s:A`; `group_div G t (group_pow G s N):A`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV;
               GROUP_MUL_LINV; GROUP_MUL_RID]);;

let ORDER_EXP_PRED = prove
 (`!p N. 2 <= p /\ ~(N = 0) ==> order (p EXP N - 1) p = N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ORDER_UNIQUE THEN
  SUBGOAL_THEN `p EXP 1 <= p EXP N` ASSUME_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXP_1]) THEN
  REWRITE_TAC[CONG_TO_1] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    DISJ2_TAC THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `p EXP m < p EXP N /\ ~(p EXP m = 0) /\ ~(p EXP m = 1)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LT_EXP; EXP_EQ_0; EXP_EQ_1] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `q:num` THEN
    ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
    SUBGOAL_THEN `1 * (p EXP N - 1) <= q * (p EXP N - 1)` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius-twisted additive maps. Let w be a field of characteristic p and *)
(* ff_i functions with ff_i x = ff_i(sg x)^p. If they are independent over   *)
(* F_p (as values of ring_of_int), they are independent over w, by Artin's   *)
(* minimal-relation argument: a relation can be raised to the p-th power and *)
(* subtracted (FROBENIUS_TWISTED_RELATION_POW,                               *)
(* FROBENIUS_TWISTED_INDEPENDENT). The additive maps phi: k -> w with phi(xi *)
(* x)^p = phi x form an F_p-space of functions whose dimension is at most    *)
(* that of k over F_p, by FUNCTIONS_INDEPENDENT_CARD_LE applied to the       *)
(* coordinate functionals of an F_p-basis of k                               *)
(* (ADDITIVE_MAP_RING_OF_INT_MUL, FROBENIUS_TWISTED_ADDITIVE_CARD_LE).       *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_TWISTED_RELATION_POW = prove
 (`!(w:W ring) (ff:I->X->W) s D sg c.
        prime(ring_char w) /\ FINITE s /\
        (!x. x IN D ==> sg x IN D) /\
        (!i x. i IN s /\ x IN D ==> ff i x IN ring_carrier w) /\
        (!i x. i IN s /\ x IN D
               ==> ff i x = ring_pow w (ff i (sg x)) (ring_char w)) /\
        (!i. i IN s ==> c i IN ring_carrier w) /\
        (!x. x IN D ==> ring_sum w s (\i. ring_mul w (c i) (ff i x)) = ring_0 w)
        ==> !x. x IN D
                ==> ring_sum w s
                     (\i. ring_mul w (ring_pow w (c i) (ring_char w))
                                     (ff i x)) = ring_0 w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "in")
   (CONJUNCTS_THEN2 (LABEL_TAC "frob")
   (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "rel"))))))) THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(sg:X->X) x IN D` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `w:W ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`w:W ring`; `w:W ring`; `\x:W. ring_pow w x (ring_char w)`;
                 `s:I->bool`; `c:I->W`; `\i. (ff:I->X->W) i (sg(x:X))`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "cin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  USE_THEN "rel" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `(sg:X->X) x IN D`)]) THEN
  SUBGOAL_THEN `ring_pow w (ring_0 w:W) (ring_char w) = ring_0 w`
    SUBST1_TAC THENL
   [REWRITE_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "frob" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let FROBENIUS_TWISTED_INDEPENDENT = prove
 (`!(w:W ring) (ff:I->X->W) s D sg.
        field w /\ prime(ring_char w) /\ FINITE s /\
        (!x. x IN D ==> sg x IN D) /\
        (!i x. i IN s /\ x IN D ==> ff i x IN ring_carrier w) /\
        (!i x. i IN s /\ x IN D
               ==> ff i x = ring_pow w (ff i (sg x)) (ring_char w)) /\
        (!c. (!i. i IN s ==> c i IN {ring_of_int w n | n IN (:int)}) /\
             (!x. x IN D
                  ==> ring_sum w s (\i. ring_mul w (c i) (ff i x)) = ring_0 w)
             ==> !i. i IN s ==> c i = ring_0 w)
        ==> !c. (!i. i IN s ==> c i IN ring_carrier w) /\
                (!x. x IN D
                     ==> ring_sum w s (\i. ring_mul w (c i) (ff i x)) =
                         ring_0 w)
                ==> !i. i IN s ==> c i = ring_0 w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "in")
   (CONJUNCTS_THEN2 (LABEL_TAC "frob")
     (LABEL_TAC "fpind" o EQT_INTRO))))))) THEN
  ABBREV_TAC
   `rel = \c:I->W. (!i. i IN s ==> c i IN ring_carrier w) /\
                   (!x. x IN D
                        ==> ring_sum w s
                          (\i. ring_mul w (c i) ((ff:I->X->W) i x)) =
                            ring_0 w)` THEN
  SUBGOAL_THEN
   `!c:I->W. rel c ==> rel (\i. ring_pow w (c i) (ring_char w))`
  (LABEL_TAC "pow") THENL
   [EXPAND_TAC "rel" THEN GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN MATCH_MP_TAC RING_POW THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC FROBENIUS_TWISTED_RELATION_POW THEN
      EXISTS_TAC `sg:X->X` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "frob" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!c d:I->W. rel c /\ rel d
               ==> rel (\i. ring_sub w (c i) (d i))`
  (LABEL_TAC "sub") THENL
   [EXPAND_TAC "rel" THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sub w (ring_sum w s (\i. ring_mul w (c i) ((ff:I->X->W) i x)))
                 (ring_sum w s (\i. ring_mul w (d i) (ff i x)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`w:W ring`; `\i. ring_mul w (c i) ((ff:I->X->W) i x)`;
                     `\i. ring_mul w (d i) ((ff:I->X->W) i x)`; `s:I->bool`]
        RING_SUM_SUB) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c a:W. rel c /\ a IN ring_carrier w ==> rel (\i:I. ring_mul w a (c i))`
  (LABEL_TAC "smul") THENL
   [EXPAND_TAC "rel" THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul w a (ring_sum w s
                    (\i. ring_mul w (c i) ((ff:I->X->W) i x)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`w:W ring`; `\i. ring_mul w (c i) ((ff:I->X->W) i x)`;
                     `a:W`; `s:I->bool`] RING_SUM_LMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(rel:(I->W)->bool) c` MP_TAC THENL
   [EXPAND_TAC "rel" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN SPEC_TAC(`c:I->W`,`c:I->W`) THEN
  SUBGOAL_THEN
   `!m (c:I->W). rel c /\ (?i. i IN s /\ ~(c i = ring_0 w)) /\
                 CARD {i | i IN s /\ ~(c i = ring_0 w)} = m ==> F`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN
  DISCH_THEN(LABEL_TAC "min") THEN
  X_GEN_TAC `c:I->W` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `(c:I->W) i0 IN ring_carrier w` ASSUME_TAC THENL
   [UNDISCH_TAC `(rel:(I->W)->bool) c` THEN EXPAND_TAC "rel" THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c' = \i:I. ring_mul (w:W ring)
              (ring_inv w ((c:I->W) i0)) (c i)` THEN
  SUBGOAL_THEN `(rel:(I->W)->bool) c'` ASSUME_TAC THENL
   [EXPAND_TAC "c'" THEN USE_THEN "smul" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv w ((c:I->W) i0) = ring_0 w)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `(c:I->W) i0`] FIELD_MUL_LINV) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s ==> ((c':I->W) i = ring_0 w <=> (c:I->W) i = ring_0 w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN EXPAND_TAC "c'" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:I->W) i IN ring_carrier w` ASSUME_TAC THENL
     [UNDISCH_TAC `(rel:(I->W)->bool) c` THEN EXPAND_TAC "rel" THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c':I->W) i0 = ring_1 w` ASSUME_TAC THENL
   [EXPAND_TAC "c'" THEN ASM_SIMP_TAC[FIELD_MUL_LINV];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = \i:I. ring_sub (w:W ring) ((c':I->W) i)
    (ring_pow w (c' i) (ring_char w))` THEN
  SUBGOAL_THEN `(rel:(I->W)->bool) d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN s ==> (d:I->W) i = ring_0 w` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(X_CHOOSE_THEN `i1:I` STRIP_ASSUME_TAC o
      REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    USE_THEN "min" (MP_TAC o SPEC
                    `CARD {i | i IN s /\ ~((d:I->W) i = ring_0 w)}`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `d:I->W`) THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `i1:I` THEN ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `m:num`)) THEN
    MATCH_MP_TAC CARD_PSUBSET THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:I->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]] THEN
    REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:I` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~((d:I->W) i = ring_0 w)` THEN EXPAND_TAC "d" THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(c':I->W) i = ring_0 w` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[RING_POW_ZERO] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ; RING_SUB_REFL; RING_0];
      EXISTS_TAC `i0:I` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_POW_ONE; RING_SUB_REFL; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN s ==> (c':I->W) i IN ring_carrier w) /\
    (!x. x IN D
         ==> ring_sum w s
           (\i. ring_mul w (c' i) ((ff:I->X->W) i x)) = ring_0 w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(rel:(I->W)->bool) c'` THEN EXPAND_TAC "rel" THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "fpind" (MP_TAC o SPEC `c':I->W` o EQT_ELIM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `w:W ring` FROBENIUS_FIXED) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(d:I->W) i`)) (snd(strip_forall(concl th))))) THEN
    EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW] THEN
    MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC `i0:I`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]]);;

let ADDITIVE_MAP_RING_OF_INT_MUL = prove
 (`!(k:K ring) (w:W ring) f.
        (!x. x IN ring_carrier k ==> f x IN ring_carrier w) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> f(ring_add k x y) = ring_add w (f x) (f y))
        ==> !n x. x IN ring_carrier k
                  ==> f(ring_mul k (ring_of_int k n) x) =
                      ring_mul w (ring_of_int w n) (f x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "add")) THEN
  SUBGOAL_THEN `(f:K->W)(ring_0 k) = ring_0 w` ASSUME_TAC THENL
   [USE_THEN "add" (MP_TAC o SPECL [`ring_0 k:K`; `ring_0 k:K`]) THEN
    ANTS_TAC THENL [REWRITE_TAC[RING_0]; ALL_TAC] THEN
    SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
    USE_THEN "in" (MP_TAC o SPEC `ring_0 k:K`) THEN REWRITE_TAC[RING_0] THEN
    SPEC_TAC(`(f:K->W)(ring_0 k)`,`a:W`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
    UNDISCH_TAC `(a:W) IN ring_carrier w` THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k ==> (f:K->W)(ring_neg k x) = ring_neg w (f x)`
  (LABEL_TAC "neg") THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    USE_THEN "add" (MP_TAC o SPECL [`x:K`; `ring_neg k x:K`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_ADD_RNEG (ASSUME `(x:K) IN ring_carrier k`);
                ASSUME `(f:K->W)(ring_0 k) = ring_0 w`] THEN
    USE_THEN "in" (MP_TAC o SPEC `x:K`) THEN
    USE_THEN "in" (MP_TAC o SPEC `ring_neg k x:K`) THEN
    REWRITE_TAC[ASSUME `(x:K) IN ring_carrier k`;
                MATCH_MP RING_NEG (ASSUME `(x:K) IN ring_carrier k`)] THEN
    SPEC_TAC(`(f:K->W) x`,`a:W`) THEN
    SPEC_TAC(`(f:K->W)(ring_neg k x)`,`b:W`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
    MAP_EVERY UNDISCH_TAC
      [`(a:W) IN ring_carrier w`; `(b:W) IN ring_carrier w`] THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. x IN ring_carrier k
          ==> (f:K->W)(ring_mul k (ring_of_num k m) x) =
              ring_mul w (ring_of_num w m) (f x)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `x:K` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM_0; RING_MUL_LZERO] THEN
      USE_THEN "in" (MP_TAC o SPEC `x:K`) THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2 ring_of_num] THEN
    SIMP_TAC[RING_ADD_RDISTRIB; RING_OF_NUM; RING_1; RING_MUL_LID;
             ASSUME `(x:K) IN ring_carrier k`] THEN
    USE_THEN "add" (MP_TAC o SPECL
                    [`ring_mul k (ring_of_num k m) x:K`; `x:K`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM((fun th ->
                   REWRITE_TAC[MATCH_MP th
                               (ASSUME `(x:K) IN ring_carrier k`)]) o
      check (fun th -> is_forall(concl th) &&
             can (find_term ((=) `ring_of_num (k:K ring) m`)) (concl th))) THEN
    USE_THEN "in" (MP_TAC o SPEC `x:K`) THEN
    REWRITE_TAC[ASSUME `(x:K) IN ring_carrier k`] THEN
    SPEC_TAC(`(f:K->W) x`,`a:W`) THEN GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `m:num`] RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num w m:W`,`c:W`) THEN GEN_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `(a:W) IN ring_carrier w` THEN UNDISCH_TAC
      `(c:W) IN ring_carrier w` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES] THEN
  CONJ_TAC THEN X_GEN_TAC `m:num` THEN X_GEN_TAC `x:K` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SIMP_TAC[RING_MUL_LNEG; RING_OF_NUM; ASSUME `(x:K) IN ring_carrier k`] THEN
  USE_THEN "neg" (fun th -> SIMP_TAC[th; RING_MUL; RING_OF_NUM;
                                     ASSUME `(x:K) IN ring_carrier k`]) THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "in" (MP_TAC o SPEC `x:K`) THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_OF_NUM]);;

let FROBENIUS_TWISTED_ADDITIVE_CARD_LE = prove
 (`!(k:K ring) (w:W ring) xc.
        field k /\ FINITE(ring_carrier k) /\ field w /\
          FINITE(ring_carrier w) /\
        ring_char w = ring_char k /\ xc IN ring_carrier k
        ==> CARD {f | f IN EXTENSIONAL (ring_carrier k) /\
                      (!x. x IN ring_carrier k ==> f x IN ring_carrier w) /\
                      (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                             ==> f(ring_add k x y) = ring_add w (f x) (f y)) /\
                      (!x. x IN ring_carrier k
                           ==> ring_pow w (f(ring_mul k xc x)) (ring_char k) =
                               f x)}
            <= CARD(ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `p = ring_char(k:K ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(integer_mod_ring p) /\
    ring_homomorphism(integer_mod_ring p,k) (ring_of_int (k:K ring)) /\
    ring_homomorphism(integer_mod_ring p,w) (ring_of_int (w:W ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `w:W ring` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!a b. a IN ring_carrier w /\ b IN ring_carrier w
           ==> ring_pow w (ring_add w a b) p =
               ring_add w (ring_pow w a p) (ring_pow w b p)) /\
    (!a. a IN ring_carrier w
         ==> ring_pow w (ring_neg w a) p = ring_neg w (ring_pow w a p)) /\
    (!a b. a IN ring_carrier w /\ b IN ring_carrier w
           ==> ring_pow w (ring_mul w a b) p =
               ring_mul w (ring_pow w a p) (ring_pow w b p)) /\
    ring_pow w (ring_0 w) p = ring_0 (w:W ring) /\
    (!n. ring_pow w (ring_of_int w n) p = ring_of_int w n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)) THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Phi = {f:K->W | f IN EXTENSIONAL (ring_carrier (k:K ring)) /\
                    (!x. x IN ring_carrier k ==> f x IN ring_carrier
                     (w:W ring)) /\
                    (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                           ==> f(ring_add k x y) = ring_add w (f x) (f y)) /\
                    (!x. x IN ring_carrier k
                         ==> ring_pow w (f(ring_mul k xc x)) p = f x)}` THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier k) (\i:K. ring_0 (w:W ring)) IN
    (Phi:(K->W)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; RING_ADD; RING_MUL; RING_0; RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN Phi /\ g IN Phi
          ==> RESTRICTION (ring_carrier k)
                (\i:K. ring_add (w:W ring) (f i) (g i)) IN Phi`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_ADD; RING_MUL] THEN
    ASM_SIMP_TAC[RING_ADD_AC; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN Phi
        ==> RESTRICTION (ring_carrier k)
              (\i:K. ring_neg (w:W ring) (f i)) IN Phi`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_ADD; RING_MUL; RING_NEG] THEN
    ASM_SIMP_TAC[RING_NEG_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a f. f IN Phi
          ==> RESTRICTION (ring_carrier k)
                (\i:K. ring_mul (w:W ring) (ring_of_int w a) (f i)) IN Phi`
  ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; RING_ADD; RING_MUL; RING_OF_INT] THEN
    ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_OF_INT];
    ALL_TAC] THEN
  (* k as an F_p-vector space: a basis b with |k| = p^|b| *)
  MP_TAC(ISPECL [`integer_mod_ring p`; `k:K ring`; `ring_of_int (k:K ring)`;
                 `ring_additive_group(k:K ring)`; `ring_mul(k:K ring)`]
    MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `ring_additive_group(k:K ring)`;
                 `\a. ring_mul (k:K ring) (ring_of_int k a)`]
                   MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:K->bool`) THEN
  SUBGOAL_THEN `FINITE(b:K->bool) /\ b SUBSET ring_carrier k`
    STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(ring_carrier(k:K ring)) = p EXP CARD(b:K->bool)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`;
                   `(ring_additive_group(k:K ring),
                     (\a. ring_mul (k:K ring) (ring_of_int k a)))`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; FST;
                 RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[FST; RING_ADDITIVE_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the F_p-module of functions k -> w, and Phi as a submodule *)
  ABBREV_TAC `FM = free_module (w:W ring) (ring_carrier(k:K ring))` THEN
  ABBREV_TAC
   `ef = \a. SND(FM:(K->W)group#(W->(K->W)->(K->W)))
    (ring_of_int (w:W ring) a)` THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
     (FST(FM:(K->W)group#(W->(K->W)->(K->W))),(ef:int->(K->W)->(K->W)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "ef" THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `w:W ring` THEN REWRITE_TAC[PAIR; ETA_AX] THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "FM" THEN REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:K->W. f IN group_carrier(FST(FM:(K->W)group#(W->(K->W)->(K->W)))) <=>
             f IN EXTENSIONAL (ring_carrier k) /\
             (!x. x IN ring_carrier k ==> f x IN ring_carrier w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "FM" THEN REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN] THEN GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(k:K ring)` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(FST(FM:(K->W)group#(W->(K->W)->(K->W)))) =
    RESTRICTION (ring_carrier k) (\i. ring_0 w) /\
    (!f g. group_mul(FST FM) f g =
           RESTRICTION (ring_carrier k) (\i. ring_add w (f i) (g i))) /\
    (!f. group_inv(FST FM) f =
         RESTRICTION (ring_carrier k) (\i. ring_neg w (f i))) /\
    (!a f. (ef:int->(K->W)->(K->W)) a f =
           RESTRICTION (ring_carrier k)
             (\i. ring_mul w (ring_of_int w a) (f i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ef" THEN EXPAND_TAC "FM" THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (integer_mod_ring p)
      (FST(FM:(K->W)group#(W->(K->W)->(K->W))),(ef:int->(K->W)->(K->W))) Phi`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[SUBSET] THEN EXPAND_TAC "Phi" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the module N on Phi, a basis B, and |Phi| = p^|B| *)
  SUBGOAL_THEN `(Phi:(K->W)->bool) subgroup_of
                FST(FM:(K->W)group#(W->(K->W)->(K->W)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module (integer_mod_ring p)
      (subgroup_generated (FST(FM:(K->W)group#(W->(K->W)->(K->W)))) Phi,
       (ef:int->(K->W)->(K->W)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Phi:(K->W)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(FST(FM:(K->W)group#(W->(K->W)->(K->W))))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "FM" THEN MATCH_MP_TAC FINITE_FREE_MODULE THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`;
    `subgroup_generated (FST(FM:(K->W)group#(W->(K->W)->(K->W)))) Phi`;
    `ef:int->(K->W)->(K->W)`] MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:(K->W)->bool`) THEN
  SUBGOAL_THEN `(B:(K->W)->bool) SUBSET Phi /\ FINITE B` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(Phi:(K->W)->bool) = p EXP CARD(B:(K->W)->bool)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`;
                   `(subgroup_generated
                     (FST(FM:(K->W)group#(W->(K->W)->(K->W)))) Phi,
                     (ef:int->(K->W)->(K->W)))`]
      CARD_MODULE_DIMENSION) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; FST;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_SIMP_TAC[FST; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_EQ_CARD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LE_EXP; PRIME_IMP_NZ] THEN DISJ2_TAC THEN
  (* the elements of B *)
  SUBGOAL_THEN
   `!i:K->W. i IN B
       ==> (!x. x IN ring_carrier k ==> i x IN ring_carrier w) /\
           (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> i(ring_add k x y) = ring_add w (i x) (i y)) /\
           (!n x. x IN ring_carrier k
                  ==> i(ring_mul k (ring_of_int k n) x) =
                      ring_mul w (ring_of_int w n) (i x)) /\
           (!x. x IN ring_carrier k ==> ring_pow w
            (i(ring_mul k xc x)) p = i x)`
  (LABEL_TAC "B") THENL
   [X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i:K->W) IN Phi` MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "Phi" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ADDITIVE_MAP_RING_OF_INT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FUNCTIONS_INDEPENDENT_CARD_LE THEN
  MAP_EVERY EXISTS_TAC [`w:W ring`; `\i:K->W x:K. i x`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:K->W`; `x:K`] THEN STRIP_TAC THEN
    USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:(K->W)->W` THEN STRIP_TAC THEN
  ABBREV_TAC `L = \x:K. ring_sum w B (\i:K->W. ring_mul w (c i) (i x))` THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier k /\ y IN ring_carrier k
           ==> (L:K->W)(ring_add k x y) = ring_add w (L x) (L y)) /\
    (!n x. x IN ring_carrier k
           ==> L(ring_mul k (ring_of_int k n) x) =
               ring_mul w (ring_of_int w n) (L x))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w B (\i:K->W. ring_add w (ring_mul w (c i) (i x))
                                           (ring_mul w (c i) (i y)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
        BETA_TAC THEN USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_ADD_LDISTRIB THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_SUM_ADD THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
        USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[RING_MUL; CONJUNCT1 th])];
      TRANS_TAC EQ_TRANS
       `ring_sum w B (\i:K->W. ring_mul w (ring_of_int w n)
                                           (ring_mul w (c i) (i x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
        BETA_TAC THEN USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `(c:(K->W)->W) i IN ring_carrier w /\ (i:K->W) x IN ring_carrier w`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`w:W ring`; `n:int`] RING_OF_INT) THEN
        MAP_EVERY UNDISCH_TAC
         [`(c:(K->W)->W) i IN ring_carrier w`;
          `(i:K->W) x IN ring_carrier w`] THEN
        SPEC_TAC(`(i:K->W) x`,`u:W`) THEN
        SPEC_TAC(`ring_of_int w n:W`,`v:W`) THEN
        SPEC_TAC(`(c:(K->W)->W) i`,`z:W`) THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
        RING_TAC;
        MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
        X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
        USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(fun th -> ASM_SIMP_TAC[RING_MUL; CONJUNCT1 th])]];
    ALL_TAC] THEN
  (* L vanishes on all of k, by the span of b *)
  SUBGOAL_THEN `!i:K->W. i IN B ==> i(ring_0 k) = ring_0 w` ASSUME_TAC THENL
   [X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
    USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let th1 = CONJUNCT1 th and th3 = CONJUNCT1(CONJUNCT2(CONJUNCT2 th)) in
      MP_TAC(SPECL [`&0:int`; `ring_0 k:K`] th3) THEN
      MP_TAC(SPEC `ring_0 k:K` th1)) THEN
    REWRITE_TAC[RING_0; RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(L:K->W)(ring_0 k) = ring_0 w` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN BETA_TAC THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (integer_mod_ring p)
      (ring_additive_group(k:K ring),(\a. ring_mul k (ring_of_int k a)))
      {x | x IN ring_carrier k /\ (L:K->W) x = ring_0 w}`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP; SUBSET;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL [CONJ_TAC THENL [SIMP_TAC[]; CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_0]; CONJ_TAC]]; ALL_TAC] THENL
     [X_GEN_TAC `x:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
      SUBGOAL_THEN `ring_neg k x = ring_mul k (ring_of_int k (-- &1)) (x:K)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
        ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1];
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]];
      MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_ADD_LZERO; RING_0];
      MAP_EVERY X_GEN_TAC [`a:int`; `x:K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (L:K->W) x = ring_0 w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `ring_additive_group(k:K ring)`;
                   `\a. ring_mul (k:K ring) (ring_of_int k a)`; `b:K->bool`;
                   `{x | x IN ring_carrier k /\ (L:K->W) x = ring_0 w}`]
      MODULE_SPAN_MINIMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM;
                                         RING_ADDITIVE_GROUP] THEN
      X_GEN_TAC `x:K` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "L" THEN BETA_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `module_basis (integer_mod_ring p)
                  (ring_additive_group (k:K ring),
                   (\a. ring_mul k (ring_of_int k a)))
                  (b:K->bool)` THEN
    REWRITE_TAC[module_basis; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN SET_TAC[];
    ALL_TAC] THEN
  (* Artin: F_p-independence of B gives w-independence *)
  SUBGOAL_THEN
   `!c':(K->W)->W.
        (!i. i IN B ==> c' i IN {ring_of_int w n | n IN (:int)}) /\
        (!x. x IN ring_carrier k
             ==> ring_sum w B (\i. ring_mul w (c' i) (i x)) = ring_0 w)
        ==> !i. i IN B ==> c' i = ring_0 w`
  ASSUME_TAC THENL
   [X_GEN_TAC `c':(K->W)->W` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i:K->W. i IN B
               ==> c' i = ring_of_int w (@n. c' i = ring_of_int (w:W ring) n)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `(:int)`)) (concl th))) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
      DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
      ALL_TAC] THEN
    ABBREV_TAC
     `a = \i:K->W. (@n. c' i = ring_of_int (w:W ring) n) rem &p` THEN
    SUBGOAL_THEN
     `!i:K->W. i IN B ==> ring_of_int (w:W ring) ((a:(K->W)->int) i) = c' i`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`w:W ring`; `@n. c' (i:K->W) = ring_of_int (w:W ring) n`]
        RING_OF_INT_REM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term is_select) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_independent (integer_mod_ring p)
        (FST(FM:(K->W)group#(W->(K->W)->(K->W))),(ef:int->(K->W)->(K->W))) B`
    MP_TAC THENL
     [MP_TAC(ISPECL [`integer_mod_ring p`;
                     `FST(FM:(K->W)group#(W->(K->W)->(K->W)))`;
                     `ef:int->(K->W)->(K->W)`; `Phi:(K->W)->bool`;
                     `B:(K->W)->bool`]
                       MODULE_INDEPENDENT_SUBGROUP_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[module_basis];
      ALL_TAC] THEN
    REWRITE_TAC[module_independent] THEN
    DISCH_THEN(MP_TAC o SPECL [`B:(K->W)->bool`; `a:(K->W)->int`] o
               CONJUNCT2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; PRIME_IMP_NZ; IN_ELIM_THM] THEN
        X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
        REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
          MATCH_MP_TAC INT_LT_REM THEN ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
          ASM_SIMP_TAC[LE_1; PRIME_IMP_NZ]];
        ALL_TAC] THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(k:K ring)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`FST(FM:(K->W)group#(W->(K->W)->(K->W)))`;
                       `B:(K->W)->bool`;
                       `\x:K->W. RESTRICTION (ring_carrier k)
                                  (\i. ring_mul (w:W ring)
                                   (ring_of_int w (a x)) (x i))`]
          GROUP_SUM) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rhs(concl th) = `FM:(K->W)group#(W->(K->W)->(K->W))`)) THEN
      MP_TAC(ISPECL [`w:W ring`; `ring_carrier(k:K ring)`; `B:(K->W)->bool`;
                     `\x:K->W. RESTRICTION (ring_carrier k)
                                (\i. ring_mul w (ring_of_int w (a x)) (x i))`;
                     `y:K`] FREE_MODULE_GROUP_SUM_APPLY) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
        REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        X_GEN_TAC `z:K` THEN DISCH_TAC THEN REWRITE_TAC[RESTRICTION] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[RING_OF_INT] THEN
        USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w B (\i:K->W. ring_mul (w:W ring) (c' i) (i y))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
        BETA_TAC THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING] THEN DISCH_TAC THEN
    X_GEN_TAC `i:K->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ring_of_int (w:W ring)`)) (concl th) &&
      can (find_term (fun t -> t = `a:(K->W)->int`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:W ring`; `\i:K->W x:K. i x`; `B:(K->W)->bool`;
                 `ring_carrier(k:K ring)`; `\x:K. ring_mul k xc x`]
    FROBENIUS_TWISTED_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      MAP_EVERY X_GEN_TAC [`i:K->W`; `x:K`] THEN STRIP_TAC THEN
      USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`i:K->W`; `x:K`] THEN STRIP_TAC THEN
      USE_THEN "B" (MP_TAC o SPEC `i:K->W`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th ->
                 MATCH_MP_TAC(GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MP_TAC o SPEC `c:(K->W)->W`) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `L:K->W`)) (concl th) &&
      not(is_eq(snd(strip_forall(concl th)))) )) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "L" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The character of a line over Q_p. The residue field of the integral       *)
(* closure of Z_p in Q_p has p elements (PADIC_NUMBER_FIELD_RESIDUE_FIELD),  *)
(* and chi t = ring_of_int k (cyclotomic_character c p t) is a character     *)
(* into the units of k when k has characteristic p                           *)
(* (CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM). For a discrete line M    *)
(* over k, the action is SND M (rho t) for a character rho, and some finite  *)
(* s has its fixer inside the kernels of rho and chi: the stabilizer of a    *)
(* generator is open, and the elements fixing a primitive p-th root of unity *)
(* have chi = 1 (PADIC_LINE_MODULE_CHARACTER).                               *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_RESIDUE_FIELD = prove
 (`!p. prime p
       ==> ?M. maximal_ideal
                (subring_generated (padic_number_field p)
                  {x | integral_element
                        (padic_integer_ring p,padic_number_field p)
                        (I o padic_integer_inclusion p) x}) M /\
               CARD(ring_carrier
                     (quotient_ring
                       (subring_generated (padic_number_field p)
                         {x | integral_element
                               (padic_integer_ring p,padic_number_field p)
                               (I o padic_integer_inclusion p) x}) M)) = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(padic_number_field p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PADIC_NUMBER_FIELD; field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field p,padic_number_field p) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[RING_ISOMORPHISM_I];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC
   `b:num->((num->int->bool)#(num->int->bool)->bool)` o
   MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `extension_degree(padic_number_field p,padic_number_field p)
      (I:((num->int->bool)#(num->int->bool)->bool)->
         ((num->int->bool)#(num->int->bool)->bool))`;
    `b:num->((num->int->bool)#(num->int->bool)->bool)`]
   PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_REFL; EXTENSION_DEGREE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `M:((num->int->bool)#(num->int->bool)->bool)->bool`
   (X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC)) o
   CONJUNCT2) THEN
  EXISTS_TAC `M:((num->int->bool)#(num->int->bool)->bool)->bool` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `f = 1` ASSUME_TAC THENL
   [UNDISCH_TAC `e * f = 1` THEN REWRITE_TAC[MULT_EQ_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [th]) o check
   (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
              (try fst(dest_const(rator(lhs(concl th)))) = "CARD"
               with Failure _ -> false))) THEN
  UNDISCH_TAC `f = 1` THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EXP_1]);;

let CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM = prove
 (`!(h:B->A) k' (c:A ring) (k:K ring) p z.
        integral_domain c /\ z IN ring_carrier c /\ ring_order c z = p /\
        ~(p = 0) /\ ring_char k = p
        ==> group_homomorphism(galois_group(k',c) h,unit_group k)
             (\t. ring_of_int k (cyclotomic_character c p t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t. ring_of_int (k:K ring) (cyclotomic_character (c:A ring) p t)) =
    ring_of_int k o cyclotomic_character c p`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(integer_mod_ring p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_HOMOMORPHISM THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL]]);;

let PADIC_LINE_MODULE_CHARACTER = prove
 (`!p (c:C ring) h (k:K ring) (M:X group#(K->X->X)) act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        field k /\ ring_char k = p /\
        discrete_group_module k (galois_group(padic_number_field p,c) h)
          (krull_topology(padic_number_field p,c) h) M act /\
        FINITE(group_carrier(FST M)) /\ module_dimension k M = 1
        ==> ?x0 rho s.
              x0 IN group_carrier(FST M) /\ ~(x0 = group_id(FST M)) /\
              (!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                     SND M a x0 = SND M b x0 ==> a = b) /\
              (!x. x IN group_carrier(FST M)
                   ==> ?a. a IN ring_carrier k /\ x = SND M a x0) /\
              group_homomorphism
               (galois_group(padic_number_field p,c) h,unit_group k) rho /\
              (!t x. t IN group_carrier(galois_group(padic_number_field p,c)
                                        h) /\
                     x IN group_carrier(FST M)
                     ==> act t x = SND M (rho t) x) /\
              FINITE s /\ s SUBSET ring_carrier c /\
              (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                   (!x. x IN s ==> t x = x)
                   ==> rho t = ring_1 k /\
                       ring_of_int k (cyclotomic_character c p t) = ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_char(c:C ring) = 0 /\
    group_module k (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)) M act /\
    module (k:K ring) (M:X group#(K->X->X))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
      ASM_SMT_TAC[algebraic_extension; field_extension];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[discrete_group_module]; ASM_SMT_TAC[group_module]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `M:X group#(K->X->X)`]
    MODULE_DIMENSION_1_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:X` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`;
    `galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `M:X group#(K->X->X)`; `act:(C->C)->X->X`]
    GROUP_MODULE_DIMENSION_1_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:(C->C)->K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
          SND M a (x0:X) = SND (M:X group#(K->X->X)) b x0 ==> a = b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SND (M:X group#(K->X->X)) a (x0:X)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "?!"
                                 with Failure _ -> false)) (concl th))) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `FST(M:X group#(K->X->X))`;
                     `SND(M:X group#(K->X->X))`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s1. FINITE s1 /\ s1 SUBSET ring_carrier c /\
         !t. t IN group_carrier(galois_group(padic_number_field p,c)
                (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
             (!x. x IN s1 ==> t x = x)
             ==> (act:(C->C)->X->X) t x0 = x0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`;
                   `group_stabilizer (galois_group(padic_number_field p,c)
                      (h:((num->int->bool)#(num->int->bool)->bool)->C))
                      (act:(C->C)->X->X) x0`]
      OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
      EXISTS_TAC `group_carrier(FST(M:X group#(K->X->X)))` THEN
      ASM_SMT_TAC[group_module];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[discrete_group_module]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s1:C->bool` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; group_stabilizer] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:X group#(K->X->X)))
        ==> ?a. a IN ring_carrier k /\ x = SND M a (x0:X)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:X` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "?!"
                                 with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC
   [`x0:X`; `rho:(C->C)->K`; `(zt:C) INSERT s1`] THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; FORALL_IN_INSERT] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_automorphism c (t:C->C) /\ (rho:(C->C)->K) t IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME `(t:C->C) IN group_carrier(galois_group
        (padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      MP_TAC(ASSUME `group_homomorphism
        (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
        (rho:(C->C)->K)`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `SND(M:X group#(K->X->X))`)) (concl th) &&
      not(can (find_term ((=) `act:(C->C)->X->X`)) (concl th)))) THEN
    ASM_SIMP_TAC[RING_1] THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(M:X group#(K->X->X))`;
                   `SND(M:X group#(K->X->X))`] MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `zt:C`; `t:C->C`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `zt:C`)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM(MATCH_MP RING_POW_1
    (ASSUME `(zt:C) IN ring_carrier c`))] THEN
  MP_TAC(ISPECL [`c:C ring`; `zt:C`;
                 `num_of_int(cyclotomic_character (c:C ring) p t)`; `1`]
    RING_POW_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_TAC THEN UNDISCH_TAC `ring_order c (zt:C) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME; RING_0] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ; FIELD_NONTRIVIAL];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  SPEC_TAC(`cyclotomic_character (c:C ring) p t`,`a:int`) THEN
  GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (a:int)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (integer_mod_ring p) (a:int)` THEN
    SIMP_TAC[ring_unit; IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_INT_1; RING_OF_INT_EQ] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(num_of_int a == 1) (mod p)` THEN
  REWRITE_TAC[num_congruent] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* Unramified characters and the level. The quotient of two characters into  *)
(* k^x is a character (GROUP_HOMOMORPHISM_UNIT_GROUP_DIV). Let eta: G -> k^x *)
(* be trivial on the g-inertia and on the fixer of a finite set, N = |k| - 1 *)
(* and L = Q_p(mu_(p^N - 1)), with H = Gal(c/L). U = H INTER ker eta is open *)
(* and normal and holds the inertia of all finite Galois levels (the bridge  *)
(* PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA, and                               *)
(* PADIC_GALOIS_INERTIA_ROOTS_OF_UNITY for H), so G/U is finite cyclic       *)
(* (PADIC_GALOIS_INERTIA_LEVELS, PROFINITE_GROUP_FINITE_QUOTIENT). |G/H| =   *)
(* [L:Q_p] = N, so every element of H is v s^N with v in U, and eta(s)^N = 1 *)
(* in k^x (PADIC_UNRAMIFIED_CHARACTER_LEVEL). Every t in G acts on mu_(p^N - *)
(* 1) as z |-> z^(p^a) for some a (PADIC_GALOIS_ROOTS_OF_UNITY_EXPONENT), as *)
(* does f^a for a Frobenius lift f (PADIC_GALOIS_FROBENIUS_LIFT), so t is in *)
(* f^a H and eta t = (eta f)^a; hence eta f <> 1 if eta is nontrivial        *)
(* (PADIC_UNRAMIFIED_CHARACTER_FROBENIUS).                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_UNIT_GROUP_DIV = prove
 (`!(G:E group) (k:K ring) f g.
        group_homomorphism(G,unit_group k) f /\
        group_homomorphism(G,unit_group k) g
        ==> group_homomorphism(G,unit_group k)
             (\t. ring_mul k (f t) (ring_inv k (g t)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; MATCH_MP_TAC RING_UNIT_INV THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:E`; `y:E`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_unit k ((f:E->K) x) /\ ring_unit k (f y) /\
    ring_unit k ((g:E->K) x) /\ ring_unit k (g y)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_UNIT_IN_CARRIER] THEN
  MP_TAC(ISPECL [`k:K ring`; `(g:E->K) x`] RING_UNIT_INV) THEN
  MP_TAC(ISPECL [`k:K ring`; `(g:E->K) y`] RING_UNIT_INV) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER)) THEN
  SUBGOAL_THEN
   `(f:E->K) x IN ring_carrier k /\ f y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ASSUME `ring_inv k ((g:E->K) x) IN ring_carrier k`) THEN
  MP_TAC(ASSUME `ring_inv k ((g:E->K) y) IN ring_carrier k`) THEN
  MP_TAC(ASSUME `(f:E->K) x IN ring_carrier k`) THEN
  MP_TAC(ASSUME `(f:E->K) y IN ring_carrier k`) THEN
  SPEC_TAC(`ring_inv k ((g:E->K) x)`,`a:K`) THEN
  SPEC_TAC(`ring_inv k ((g:E->K) y)`,`b:K`) THEN
  SPEC_TAC(`(f:E->K) x`,`u:K`) THEN SPEC_TAC(`(f:E->K) y`,`v:K`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let PADIC_UNRAMIFIED_CHARACTER_LEVEL = prove
 (`!p (c:C ring) h g (k:K ring) et s.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\
        group_homomorphism
         (galois_group(padic_number_field p,c) h,unit_group k) et /\
        FINITE s /\ s SUBSET ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!x. x IN s ==> t x = x)
             ==> et t = ring_1 k) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> et t = ring_1 k)
        ==> !t. t IN group_carrier
                      (galois_group
                        (subfield_generated c
                          (IMAGE h (ring_carrier(padic_number_field p)) UNION
                           {x | x IN ring_carrier c /\
                                ring_pow c x
                                 (p EXP (CARD(ring_carrier k) - 1) - 1) =
                                ring_1 c}),c) I)
                ==> et t = ring_1 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let n = length ths in
    MAP_EVERY ASSUME_TAC (fst(chop_list (n - 2) ths)) THEN
    LABEL_TAC "fixs" (el (n - 2) ths) THEN
    LABEL_TAC "inert" (el (n - 1) ths)) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    finite_extension(padic_number_field p,padic_number_field p) I /\
    ring_char(padic_number_field p) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `profinite_group (galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (krull_topology(padic_number_field p,c) h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
    ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION];
    ALL_TAC] THEN
  ABBREV_TAC `N = CARD(ring_carrier(k:K ring)) - 1` THEN
  ABBREV_TAC `n = p EXP N - 1` THEN
  SUBGOAL_THEN `~(ring_0 k = ring_1(k:K ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:K ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{ring_0 k,ring_1 k}:K->bool`; `ring_carrier(k:K ring)`]
      CARD_SUBSET) THEN
    ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(p divides n)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `p EXP 1 <= p EXP N` MP_TAC THENL
     [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[DIVIDES_SUB_1; DE_MORGAN_THM; EXP_EQ_0] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(p:num) divides p EXP N` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [ASM_SMT_TAC[CONG_DIVIDES]; ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `L = subfield_generated c
         (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                (ring_carrier(padic_number_field p)) UNION
          {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c})` THEN
  SUBGOAL_THEN
   `ring_carrier(L:C ring) IN
      finite_galois_subfields(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    subfield_generated c (ring_carrier L) = L`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field p,L:C ring)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,L) h`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_carrier(L:C ring) IN
        finite_galois_subfields(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`) THEN
    REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `ring_carrier(L:C ring)`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(padic_number_field p,L:C ring)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))) /\
    CARD(group_carrier(galois_group(padic_number_field p,L) h)) = N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `L:C ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `M0:((num->int->bool)#(num->int->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`p:num`; `padic_number_field p`; `c:C ring`;
      `I:((num->int->bool)#(num->int->bool)->bool)->
         ((num->int->bool)#(num->int->bool)->bool)`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `M0:((num->int->bool)#(num->int->bool)->bool)->bool`; `n:num`]
     PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`p:num`; `N:num`] ORDER_EXP_PRED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group
      (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (group_carrier(galois_group(L,c) I)))) = N`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`;
                   `ring_carrier(L:C ring)`]
      GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `N:num` o MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `K0 = group_kernel(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C),
            unit_group(k:K ring)) (et:(C->C)->K)` THEN
  SUBGOAL_THEN
   `!t. t IN K0 <=>
        t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        (et:(C->C)->K) t = ring_1 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(K0:(C->C)->bool) normal_subgroup_of
    galois_group(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(L,c) I) <=>
        t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        !z. z IN ring_carrier c /\ ring_pow c z n = ring_1 c ==> t z = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `L:C ring` &&
      can (find_term (fun t -> try fst(dest_const t) = "UNION"
                               with Failure _ -> false)) (lhs(concl th)))) THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`;
                   `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                      (ring_carrier(padic_number_field p)) UNION
                    {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c}`;
                   `t:C->C`]
      IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_UNION; UNION_SUBSET] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[field_extension; ring_monomorphism;
                      ring_homomorphism];
        SET_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_UNION; TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
                FORALL_AND_THM; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {x | x IN ring_carrier c /\ ring_pow c x n = ring_1(c:C ring)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `n:num`] ROOTS_OF_UNITY_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(group_carrier(galois_group(L,c) I) INTER K0) normal_subgroup_of
    galois_group(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    open_in (krull_topology(padic_number_field p,c) h)
     (group_carrier(galois_group(L,c) I) INTER K0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC NORMAL_SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`;
                   `group_carrier(galois_group(L,c) I) INTER (K0:(C->C)->bool)`]
      OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN DISCH_THEN(K ALL_TAC) THEN
    EXISTS_TAC
     `(s:C->bool) UNION
      {x | x IN ring_carrier c /\ ring_pow c x n = ring_1(c:C ring)}` THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER; IN_UNION] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "fixs" MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `oe = \e. subring_generated (subfield_generated c e)
               {x | integral_element
                     (padic_integer_ring p,subfield_generated (c:C ring) e)
                     (((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                       I) o padic_integer_inclusion p) x}` THEN
  SUBGOAL_THEN
   `!e. (oe:(C->bool)->C ring) e =
        subring_generated (subfield_generated c e)
         {x | integral_element
               (padic_integer_ring p,subfield_generated (c:C ring) e)
               (((h:((num->int->bool)#(num->int->bool)->bool)->C) o I) o
                padic_integer_inclusion p) x}`
  ASSUME_TAC THENL [EXPAND_TAC "oe" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Ig = {f | f IN group_carrier(galois_group(padic_number_field p,c) h) /\
              !e Q. e IN finite_galois_subfields(padic_number_field p,c) h /\
                    maximal_ideal ((oe:(C->bool)->C ring) e) Q
                    ==> (\x. if x IN e then f x else x) IN
                        group_carrier
                         (inertia_group(padic_number_field p,
                                        subfield_generated c e) h (oe e)
                           Q)}` THEN
  SUBGOAL_THEN
   `(Ig:(C->C)->bool) SUBSET group_carrier(galois_group(L,c) I) INTER K0`
  ASSUME_TAC THENL
   [EXPAND_TAC "Ig" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`p:num`; `padic_number_field p`; `c:C ring`;
        `I:((num->int->bool)#(num->int->bool)->bool)->
           ((num->int->bool)#(num->int->bool)->bool)`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `oe:(C->bool)->C ring`; `t:C->C`]
       PADIC_GALOIS_INERTIA_ROOTS_OF_UNITY) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[];
      USE_THEN "inert" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:C` THEN STRIP_TAC THEN
      MATCH_MP_TAC PADIC_GALOIS_LEVEL_INERTIA_IMP_INERTIA THEN
      MAP_EVERY EXISTS_TAC
       [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `oe:(C->bool)->C ring`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `oe:(C->bool)->C ring`; `Ig:(C->C)->bool`]
   PADIC_GALOIS_INERTIA_LEVELS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_carrier(galois_group(L,c) I) INTER (K0:(C->C)->bool)` o
   CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group
      (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))
      (group_carrier(galois_group(L,c) I) INTER K0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROFINITE_GROUP_FINITE_QUOTIENT THEN
    EXISTS_TAC `krull_topology(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:C->C) IN group_carrier(galois_group(L,c) I)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
    `group_carrier(galois_group(L:C ring,c) I)`;
    `group_carrier(galois_group(L,c) I) INTER (K0:(C->C)->bool)`;
    `N:num`; `t:C->C`] CYCLIC_QUOTIENT_INDEX_POW) THEN
  ASM_REWRITE_TAC[INTER_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C->C` (X_CHOOSE_THEN `v:C->C`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(et:(C->C)->K) v = ring_1 k /\
    v IN group_carrier(galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(unit_group(k:K ring))) /\
    CARD(group_carrier(unit_group k)) = N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT_GROUP; FINITE_DIFF] THEN
    REWRITE_TAC[SET_RULE `!s a:K. s DIFF {a} = s DELETE a`] THEN
    ASM_SIMP_TAC[CARD_DELETE; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(et:(C->C)->K) u IN group_carrier(unit_group k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `t:C->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  MP_TAC(ISPECL [`unit_group(k:K ring)`; `(et:(C->C)->K) u`]
    GROUP_POW_GROUP_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[UNIT_GROUP] THEN ASM_SIMP_TAC[RING_MUL_LID; RING_1]);;

let PADIC_UNRAMIFIED_CHARACTER_FROBENIUS = prove
 (`!p (c:C ring) h g (k:K ring) et s.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        field k /\ FINITE(ring_carrier k) /\
        group_homomorphism
         (galois_group(padic_number_field p,c) h,unit_group k) et /\
        FINITE s /\ s SUBSET ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!x. x IN s ==> t x = x)
             ==> et t = ring_1 k) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> et t = ring_1 k) /\
        ~(!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
              ==> et t = ring_1 k)
        ==> ?f. f IN group_carrier(galois_group(padic_number_field p,c) h) /\
                ~(et f = ring_1 k) /\
                !z n. z IN ring_carrier c /\ ~(p divides n) /\
                      ring_pow c z n = ring_1 c
                      ==> f z = ring_pow c z p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP (ISPECL [`p:num`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
        `k:K ring`; `et:(C->C)->K`; `s:C->bool`]
       PADIC_UNRAMIFIED_CHARACTER_LEVEL)
      (end_itlist CONJ (butlast(CONJUNCTS th)))) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  DISCH_THEN(LABEL_TAC "level") THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    finite_extension(padic_number_field p,padic_number_field p) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `M0:((num->int->bool)#(num->int->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `M0:((num->int->bool)#(num->int->bool)->bool)->bool`]
   PADIC_GALOIS_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:C->C` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP] o check (fun th ->
      is_neg(concl th) && is_forall(rand(concl th)))) THEN
  ABBREV_TAC `N = CARD(ring_carrier(k:K ring)) - 1` THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `M0:((num->int->bool)#(num->int->bool)->bool)->bool`; `N:num`; `t:C->C`]
   PADIC_GALOIS_ROOTS_OF_UNITY_EXPONENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(ring_0 k = ring_1(k:K ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SUBGOAL_THEN `2 <= CARD(ring_carrier(k:K ring))` MP_TAC THENL
     [MP_TAC(ISPECL [`{ring_0 k,ring_1 k}:K->bool`; `ring_carrier(k:K ring)`]
        CARD_SUBSET) THEN
      ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      ARITH_TAC;
      ASM_ARITH_TAC];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(p divides p EXP N - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[DIVIDES_SUB_1; DE_MORGAN_THM; EXP_EQ_0] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; DISCH_TAC] THEN
    SUBGOAL_THEN `(p:num) divides p EXP N` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [ASM_SMT_TAC[CONG_DIVIDES]; ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (f:C->C) /\
    !j. group_pow (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)) f j
        permutes ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME `(f:C->C) IN group_carrier(galois_group
        (padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      GEN_TAC THEN
      MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)`; `f:C->C`;
          `j:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j z. z IN ring_carrier c /\ ring_pow c z (p EXP N - 1) = ring_1 c
          ==> group_pow (galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) f j z =
              ring_pow c z (p EXP j)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    REWRITE_TAC[group_pow; GALOIS_GROUP; I_THM; o_THM; EXP] THENL
     [ASM_SIMP_TAC[RING_POW_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(c,c) (f:C->C)`)] THEN
    SUBGOAL_THEN `(f:C->C) z = ring_pow c z p` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_POW_POW]];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = group_mul (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (group_inv (galois_group(padic_number_field p,c) h)
           (group_pow (galois_group(padic_number_field p,c) h) f a)) t` THEN
  SUBGOAL_THEN
   `(u:C->C) IN group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(et:(C->C)->K) u = ring_1 k` ASSUME_TAC THENL
   [USE_THEN "level" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `padic_number_field p`; `c:C ring`;
      `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
         (ring_carrier(padic_number_field p)) UNION
       {x | x IN ring_carrier c /\ ring_pow c x (p EXP N - 1) =
        ring_1(c:C ring)}`;
      `u:C->C`] IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_UNION; UNION_SUBSET] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[field_extension; ring_monomorphism;
                      ring_homomorphism];
        SET_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[IN_UNION;
                    TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
                    FORALL_AND_THM; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(ASSUME `(u:C->C) IN group_carrier(galois_group
        (padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:C` THEN STRIP_TAC THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
    SUBGOAL_THEN
     `(t:C->C) z =
      group_pow (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)) f a z`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[PERMUTES_INVERSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(et:(C->C)->K) t = ring_1 k` MP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `t = group_mul (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))
         (group_pow (galois_group(padic_number_field p,c) h) f a) u`
  SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN
    SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_MUL_RINV;
             GROUP_MUL_LID;
             ASSUME `(f:C->C) IN group_carrier(galois_group
               (padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C))`;
             ASSUME `(t:C->C) IN group_carrier(galois_group
               (padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C))`];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN
  REWRITE_TAC[UNIT_GROUP; UNIT_GROUP_POW] THEN
  ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The level moves zeta_p. For a primitive p-th root of unity zeta and a     *)
(* nonarchimedean g, g(1 - zeta)^(p-1) = g(p), as (1 - zeta)^(p-1) and p are *)
(* associates in the unit ball (RING_ASSOCIATES_PRIME_POWER_ORDER;           *)
(* NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1). If H fixed zeta, zeta would    *)
(* lie in L (FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE), and for the normalized  *)
(* g0 the value g0(1 - zeta) would be p^(-v) with v integral                 *)
(* (PADIC_ROOTS_OF_UNITY_ABSOLUTE_VALUE), while g0(p) = 1/p                  *)
(* (PADIC_DEDEKIND_VALUATION_P); so v(p - 1) = 1 and p = 2                   *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_PRIME_ROOT).                                  *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1 = prove
 (`!(c:C ring) g p z.
        field c /\ nonarchimedean_absolute_value c g /\ prime p /\
        z IN ring_carrier c /\ ring_pow c z p = ring_1 c /\ ~(z = ring_1 c)
        ==> g(ring_sub c (ring_1 c) z) pow (p - 1) = g(ring_of_num c p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC
   `r = subring_generated c
         {x | x IN ring_carrier c /\ (g:C->real) x <= &1}` THEN
  SUBGOAL_THEN
   `ring_carrier r = {x | x IN ring_carrier c /\ (g:C->real) x <= &1}`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_SMT_TAC[NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING;
                  valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r = ring_mul (c:C ring) /\ ring_1 r = ring_1 c /\
    ring_sub r = ring_sub c /\ ring_pow r = ring_pow c /\
    ring_of_num r = ring_of_num c /\ integral_domain r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    REWRITE_TAC[SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:C->real) z pow p = &1` MP_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z:C`; `p:num`]
        ABSOLUTE_VALUE_POW) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_EQ_1] THEN ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    SUBGOAL_THEN `&0 <= (g:C->real) z` MP_TAC THENL
     [ASM_SMT_TAC[absolute_value]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:C ring`; `z:C`; `p:num`; `1`]
    RING_ASSOCIATES_PRIME_POWER_ORDER) THEN
  ASM_REWRITE_TAC[EXP_1; ARITH_EQ] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL] THEN
    MP_TAC(ISPECL [`r:C ring`; `z:C`; `p:num`] RING_ORDER_UNIQUE_PRIME) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PHI_PRIME; ring_associates; ring_divides; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier c /\ y IN ring_carrier c
           ==> (g:C->real)(ring_mul c x y) = g x * g y) /\
    (!x. x IN ring_carrier c ==> &0 <= (g:C->real) x)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_sub (c:C ring) (ring_1 c) z`;
                 `p - 1`] ABSOLUTE_VALUE_POW) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `A = ring_pow c (ring_sub c (ring_1 c) z) (p - 1):C` THEN
  ABBREV_TAC `P = ring_of_num (c:C ring) p` THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b /\ b <= a ==> a = b:real`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `A:C`));
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `P:C`))] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && (lhs(concl th) = `A:C` || lhs(concl th) = `P:C`)))) THEN
  ASM_SIMP_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_PRIME_ROOT = prove
 (`!p (c:C ring) h n z.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        ~(p divides n) /\ ~(n = 0) /\
        z IN ring_carrier c /\ ring_pow c z p = ring_1 c /\ ~(z = ring_1 c)
        ==> ?t. t IN group_carrier
                      (galois_group
                        (subfield_generated c
                          (IMAGE h (ring_carrier(padic_number_field p)) UNION
                           {x | x IN ring_carrier c /\
                                ring_pow c x n = ring_1 c}),c) I) /\
                ~(t z = z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h /\
    galois_extension(padic_number_field p,c) h /\
    finite_extension(padic_number_field p,padic_number_field p) I /\
    ring_char(padic_number_field p) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[algebraic_extension]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  ABBREV_TAC
   `L = subfield_generated c
         (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                (ring_carrier(padic_number_field p)) UNION
          {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c})` THEN
  SUBGOAL_THEN
   `ring_carrier(L:C ring) IN
      finite_galois_subfields(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    subfield_generated c (ring_carrier L) = L`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(L:C ring) subfield_of c /\
    IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
      (ring_carrier(padic_number_field p)) SUBSET ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_carrier(L:C ring) IN
        finite_galois_subfields(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)`) THEN
    REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_IMP; GSYM NOT_FORALL_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier L` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`;
                   `ring_carrier(L:C ring)`]
      FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:C->real` (STRIP_ASSUME_TAC o
    REWRITE_RULE[RIGHT_IMP_FORALL_THM])) THEN
  SUBGOAL_THEN
   `ring_sub c (ring_1 c) z IN ring_carrier(L:C ring) /\
    ~(ring_sub c (ring_1 c) z = ring_0(c:C ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_SUB THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_SUBFIELD_1];
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g0:C->real`; `n:num`;
    `ring_sub c (ring_1 c) (z:C)`]
   PADIC_ROOTS_OF_UNITY_ABSOLUTE_VALUE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c
        ==> &0 <= (g0:C->real) x /\ (g0 x = &0 <=> x = ring_0 c)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[nonarchimedean_absolute_value; absolute_value];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y = ring_0(padic_number_field p))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `(g0:C->real)(ring_sub c (ring_1 c) z) =
      g0((h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_0(padic_number_field p)))` THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`)] THEN
    ASM_SIMP_TAC[RING_0; RING_SUB; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `p:num`; `z:C`]
    NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `p:num` PADIC_DEDEKIND_VALUATION_P) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num c p =
    (h:((num->int->bool)#(num->int->bool)->bool)->C)
      (ring_of_num (padic_number_field p) p)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC
   `v = dedekind_valuation (padic_integer_ring p,padic_number_field p)
         (padic_integer_inclusion p)
         (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
         (y:(num->int->bool)#(num->int->bool)->bool)` THEN
  REWRITE_TAC[GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 < (&p:real)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--v * &(p - 1) = --(&1):int` MP_TAC THENL
   [MP_TAC(SPECL [`--v * &(p - 1):int`; `--(&1):int`] INT_LT_TOTAL) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_ZPOW_MONO_LT o CONJ
     (ASSUME `&1 < (&p:real)`)) THEN
    ASM_REWRITE_TAC[REAL_LT_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[INT_MUL_LNEG; INT_EQ_NEG2; INT_MUL_EQ_1] THEN
  SUBGOAL_THEN `2 <= p` MP_TAC THENL [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `2 <= p ==> 1 <= p`] THEN
  UNDISCH_TAC `~(p = 2)` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_LE] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Kummer coordinates over L. A finite field k of characteristic p has a     *)
(* nondegenerate additive character psi: k -> mu_p                           *)
(* (FINITE_FIELD_ADDITIVE_CHARACTER), and t(psi y) = psi(chi t y) for t in G *)
(* (GALOIS_ADDITIVE_CHARACTER_ACTION). A continuous cocycle of a Galois      *)
(* group in the units is t(b)/b, by Hilbert 90                               *)
(* (GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL). For a continuous cocycle r    *)
(* with rho = chi on H, each a in k has Kummer elements alpha, with t alpha  *)
(* = psi(a r t) alpha on H; alpha^p and the quotient of two of them lie in   *)
(* L, products go with sums, and conjugation by f gives gamma for xi a with  *)
(* f(gamma^p) = alpha^p (PADIC_TWISTED_KUMMER_ELEMENTS). If every psi(a z)   *)
(* is a coboundary with values in mu_p and chi t0 <> 1, then z = (chi - 1) m *)
(* on H (TWISTED_KUMMER_COBOUNDARY_PRINCIPAL).                               *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_ADDITIVE_CHARACTER = prove
 (`!(k:K ring) (c:C ring) p zt.
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        field c /\ zt IN ring_carrier c /\ ring_order c zt = p
        ==> ?psc. (!x. x IN ring_carrier k
                       ==> psc x IN ring_carrier c /\
                           ring_pow c (psc x) p = ring_1 c) /\
                  (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                         ==> psc(ring_add k x y) = ring_mul c
                           (psc x) (psc y)) /\
                  (!n x. x IN ring_carrier k
                         ==> psc(ring_mul k (ring_of_num k n) x) =
                             ring_pow c (psc x) n) /\
                  (!x. x IN ring_carrier k /\
                       (!a. a IN ring_carrier k
                            ==> psc(ring_mul k a x) = ring_1 c)
                       ==> x = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(k:K ring) = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_CHAR THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(integer_mod_ring p) /\
    ring_homomorphism(integer_mod_ring p,k) (ring_of_int (k:K ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `k:K ring`; `ring_of_int (k:K ring)`;
                 `ring_additive_group(k:K ring)`; `ring_mul(k:K ring)`]
    MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `ring_additive_group(k:K ring)`;
                 `\a. ring_mul (k:K ring) (ring_of_int k a)`;
                 `ring_1(k:K ring)`]
    MODULE_FUNCTIONAL_EXISTS) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[FST; RING_ADDITIVE_GROUP];
      ASM_MESON_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; ring_module; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> &0 <= (f:K->int) x /\ f x < &p`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:K` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `integer_mod_ring p`)) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ring_pow c zt p = ring_1(c:C ring) /\
                ring_regular c (zt:C) /\ ~(zt = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; RING_POW_EQ_1; DIVIDES_REFL;
                 INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN] THEN
    UNDISCH_TAC `ring_order c (zt:C) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow c (ring_0 c) p = ring_1(c:C ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:K->int)(ring_0 k) = &0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`&0:int`; `ring_1(k:K ring)`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `ring_of_int (k:K ring)`)) (concl th))) THEN
    REWRITE_TAC[RING_OF_INT_0; INTEGER_MOD_RING] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_1; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_REM_ZERO] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `\x. ring_pow (c:C ring) zt (num_of_int((f:K->int) x))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k
          ==> ring_pow (c:C ring) zt (num_of_int((f:K->int)(ring_add k x y))) =
              ring_mul c (ring_pow c zt (num_of_int(f x)))
                         (ring_pow c zt (num_of_int(f y)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    ASM_SIMP_TAC[RING_POW_EQ] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; num_congruent; GSYM INT_OF_NUM_ADD] THEN
    SUBGOAL_THEN `&0 <= ((f:K->int) x + f y) rem &p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_REM_POS; INT_OF_NUM_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_REM_MOD_SELF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    INDUCT_TAC THEN X_GEN_TAC `x:K` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[ring_of_num; RING_MUL_LZERO; ring_pow] THEN
      ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; ring_pow];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ring_of_num; RING_ADD_RDISTRIB; RING_MUL_LID; RING_OF_NUM;
                 RING_1] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; ring_pow] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    X_GEN_TAC `x:K` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv k (x:K)`) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_UNIT; RING_MUL_LINV] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING] THEN
    SUBGOAL_THEN `&1 rem &p = &1:int` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_REM_LT THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN ASM_SIMP_TAC[RING_POW_1]]);;

let GALOIS_ADDITIVE_CHARACTER_ACTION = prove
 (`!(j:B->C) l (c:C ring) (k:K ring) psc p t.
        field c /\ field k /\ ring_char k = p /\ prime p /\
        (?zt. zt IN ring_carrier c /\ ring_order c zt = p) /\
        (!x. x IN ring_carrier k
             ==> psc x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c) /\
        (!n x. x IN ring_carrier k
               ==> psc(ring_mul k (ring_of_num k n) x) = ring_pow c
                 (psc x) n) /\
        t IN group_carrier(galois_group(l,c) j)
        ==> ?n. ring_of_int k (cyclotomic_character c p t) = ring_of_num k n /\
                (!u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c
                     ==> t u = ring_pow c u n) /\
                (!y. y IN ring_carrier k
                     ==> t(psc y) =
                         psc(ring_mul k
                              (ring_of_int k (cyclotomic_character c p t)) y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism c (t:C->C)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(t:C->C) IN group_carrier(galois_group(l,c) (j:B->C))`) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`; `zt:C`; `t:C->C`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  SPEC_TAC(`cyclotomic_character (c:C ring) p t`,`a:int`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (a:int)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (integer_mod_ring p) (a:int)` THEN
    SIMP_TAC[ring_unit; IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int a` THEN
  SUBGOAL_THEN `ring_of_int (k:K ring) a = ring_of_num k (num_of_int a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

let GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL = prove
 (`!(h:A->B) k l s.
        galois_extension(k,l) h /\
        continuous_map (krull_topology(k,l) h,
                        discrete_topology(group_carrier(unit_group l))) s /\
        (!t u. t IN group_carrier(galois_group(k,l) h) /\
               u IN group_carrier(galois_group(k,l) h)
               ==> s(group_mul (galois_group(k,l) h) t u) =
                   ring_mul l (s t) (t(s u)))
        ==> ?b. b IN ring_carrier l /\ ~(b = ring_0 l) /\
                !t. t IN group_carrier(galois_group(k,l) h)
                    ==> s t = ring_mul l (t b) (ring_inv l b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(k,l) (h:A->B))
        ==> (s:(B->B)->B) t IN group_carrier(unit_group l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `continuous_map (krull_topology(k,l) (h:A->B),
        discrete_topology(group_carrier(unit_group l))) (s:(B->B)->B)` THEN
    REWRITE_TAC[continuous_map; krull_topology; TOPSPACE_POINTWISE_TOPOLOGY;
                TOPSPACE_DISCRETE_TOPOLOGY] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_CONTINUOUS_CROSSED_HOMOMORPHISMS_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_carrier(galois_group(k,l) (h:A->B)))
                (s:(B->B)->B)` o
   GEN_REWRITE_RULE I [EXTENSION]) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[continuous_crossed_homomorphisms; crossed_homomorphisms;
                IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[UNIT_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `s:(B->B)->B` THEN
    ASM_REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:B` THEN
  UNDISCH_TAC `(b:B) IN group_carrier(unit_group l)` THEN
  ASM_SIMP_TAC[FIELD_UNIT_GROUP; IN_DIFF; IN_SING] THEN
  STRIP_TAC THEN X_GEN_TAC `t:B->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `t:B->B` o check (fun th ->
    is_eq(concl th) && can (find_term (fun t -> try fst(dest_const t) =
      "RESTRICTION" with Failure _ -> false)) (concl th))) THEN
  ASM_SIMP_TAC[RESTRICTION; UNIT_GROUP]);;

let PADIC_TWISTED_KUMMER_ELEMENTS = prove
 (`!p (c:C ring) h e (k:K ring) psc rho r fr.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        e IN finite_galois_subfields(padic_number_field p,c) h /\
        field k /\ ring_char k = p /\
        (!x. x IN ring_carrier k
             ==> psc x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psc(ring_add k x y) = ring_mul c (psc x) (psc y)) /\
        (!n x. x IN ring_carrier k
               ==> psc(ring_mul k (ring_of_num k n) x) = ring_pow c
                 (psc x) n) /\
        group_homomorphism
         (galois_group(padic_number_field p,c) h,unit_group k) rho /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> r t IN ring_carrier k) /\
        (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               t IN group_carrier(galois_group(padic_number_field p,c) h)
               ==> r(group_mul (galois_group(padic_number_field p,c) h) s t) =
                   ring_add k (r s) (ring_mul k (rho s) (r t))) /\
        (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
             ==> rho t = ring_of_int k (cyclotomic_character c p t)) /\
        continuous_map (krull_topology(padic_number_field p,c) h,
                        discrete_topology(ring_carrier k)) r /\
        fr IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> (!a. a IN ring_carrier k
                 ==> ?alpha.
                       alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
                       !t. t IN group_carrier
                                 (galois_group(subfield_generated c e,c) I)
                           ==> t alpha =
                               ring_mul c (psc(ring_mul k a (r t))) alpha) /\
            (!a alpha.
                a IN ring_carrier k /\ alpha IN ring_carrier c /\
                (!t. t IN group_carrier
                           (galois_group(subfield_generated c e,c) I)
                     ==> t alpha = ring_mul c (psc(ring_mul k a (r t))) alpha)
                ==> ring_pow c alpha p IN e) /\
            (!a alpha beta.
                a IN ring_carrier k /\ alpha IN ring_carrier c /\
                ~(alpha = ring_0 c) /\ beta IN ring_carrier c /\
                (!t. t IN group_carrier
                           (galois_group(subfield_generated c e,c) I)
                     ==> t alpha = ring_mul c
                       (psc(ring_mul k a (r t))) alpha) /\
                (!t. t IN group_carrier
                           (galois_group(subfield_generated c e,c) I)
                     ==> t beta = ring_mul c (psc(ring_mul k a (r t))) beta)
                ==> ring_mul c beta (ring_inv c alpha) IN e) /\
            (!a b alpha beta.
                a IN ring_carrier k /\ b IN ring_carrier k /\
                alpha IN ring_carrier c /\ beta IN ring_carrier c /\
                (!t. t IN group_carrier
                           (galois_group(subfield_generated c e,c) I)
                     ==> t alpha = ring_mul c
                       (psc(ring_mul k a (r t))) alpha) /\
                (!t. t IN group_carrier
                           (galois_group(subfield_generated c e,c) I)
                     ==> t beta = ring_mul c (psc(ring_mul k b (r t))) beta)
                ==> !t. t IN group_carrier
                              (galois_group(subfield_generated c e,c) I)
                        ==> t(ring_mul c alpha beta) =
                            ring_mul c (psc(ring_mul k (ring_add k a b) (r t)))
                                       (ring_mul c alpha beta)) /\
            (!a alpha.
                a IN ring_carrier k /\ alpha IN ring_carrier c /\
                ~(alpha = ring_0 c) /\
                (!t. t IN group_carrier
                           (galois_group(subfield_generated c e,c) I)
                     ==> t alpha = ring_mul c (psc(ring_mul k a (r t))) alpha)
                ==> ?gm.
                      gm IN ring_carrier c /\ ~(gm = ring_0 c) /\
                      (!t. t IN group_carrier
                                 (galois_group(subfield_generated c e,c) I)
                           ==> t gm =
                               ring_mul c
                                (psc(ring_mul k
                                  (ring_mul k
                                    (ring_mul k (rho fr)
                                      (ring_inv k (ring_of_int k
                                        (cyclotomic_character c p fr))))
                                    a) (r t)))
                                gm) /\
                      fr(ring_pow c gm p) = ring_pow c alpha p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_char(c:C ring) = 0 /\
    ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    field_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `field_extension(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`
    ASSUME_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
      ASM_SMT_TAC[field_extension];
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c e) = (e:C->bool) /\
    fixed_field c
     (group_carrier(galois_group(subfield_generated c e,c) I)) = e /\
    group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
    group_carrier(galois_group(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `padic_number_field p`; `c:C ring`; `e:C->bool`]
        FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `zt:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f x. f IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\ x IN e
          ==> (f:C->C) x IN e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `e:C->bool`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:C->C` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> ring_homomorphism(c,c) (t:C->C) /\ t permutes ring_carrier c /\
            (!y. y IN ring_carrier c ==> t y IN ring_carrier c)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
    SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
              RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
     (\t. ring_of_int (k:K ring) (cyclotomic_character c p t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM THEN
    EXISTS_TAC `zt:C` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> ?n. ring_of_int k (cyclotomic_character c p t) = ring_of_num k n /\
                (!u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c
                     ==> t u = ring_pow c u n) /\
                (!y. y IN ring_carrier k
                     ==> t((psc:K->C) y) =
                         psc(ring_mul k
                              (ring_of_int k (cyclotomic_character c p t)) y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `k:K ring`;
                   `psc:K->C`; `p:num`; `t:C->C`]
      GALOIS_ADDITIVE_CHARACTER_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `zt:C` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier k ==> ~((psc:K->C) y = ring_0 c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `y:K` (ASSUME `!x. x IN ring_carrier k
        ==> (psc:K->C) x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c`))
        (ASSUME `(y:K) IN ring_carrier k`)) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (e:C->bool)`; `c:C ring`;
                   `\t:C->C. (psc:K->C)(ring_mul k a (r t))`]
      GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                       `padic_number_field p`; `c:C ring`; `e:C->bool`]
          GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                       `padic_number_field p`; `c:C ring`; `e:C->bool`]
          KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        SUBGOAL_THEN
         `(\t:C->C. (psc:K->C)(ring_mul k a (r t))) =
          (\y. psc(ring_mul k a y)) o (r:(C->C)->K)`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `discrete_topology(ring_carrier(k:K ring))` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_DISCRETE_TOPOLOGY] THEN
        X_GEN_TAC `y:K` THEN DISCH_TAC THEN
        REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[FIELD_UNIT; RING_MUL];
        MAP_EVERY X_GEN_TAC [`t:C->C`; `u:C->C`] THEN STRIP_TAC THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          (u:C->C) IN group_carrier(galois_group(padic_number_field p,c) h)`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(fun th -> MP_TAC(MP (SPECL [`t:C->C`; `u:C->C`] th)
          (CONJ (ASSUME `(t:C->C) IN group_carrier(galois_group
                   (padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C))`)
                (ASSUME `(u:C->C) IN group_carrier(galois_group
                   (padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C))`)))) THEN
        REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
        DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MP (SPEC `t:C->C` th)
          (ASSUME `(t:C->C) IN group_carrier
                    (galois_group(subfield_generated c e,c) I)`)]) THEN
        FIRST_ASSUM(MP_TAC o SPEC `t:C->C` o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
          can (find_term ((=) `psc:K->C`)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) =
                          "cyclotomic_character"
                                   with Failure _ -> false)) (concl th))) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN
         `(r:(C->C)->K) t IN ring_carrier k /\ r u IN ring_carrier k`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        SUBGOAL_THEN
         `ring_mul k a (ring_add k ((r:(C->C)->K) t)
            (ring_mul k (ring_of_num k n) (r u))) =
          ring_add k (ring_mul k a (r t))
            (ring_mul k (ring_of_num k n) (ring_mul k a (r u)))`
        SUBST1_TAC THENL
         [MATCH_MP_TAC(RING_RULE
           `!r a x y z:A. a IN ring_carrier r /\ x IN ring_carrier r /\
                          y IN ring_carrier r /\ z IN ring_carrier r
                          ==> ring_mul r a (ring_add r x (ring_mul r y z)) =
                              ring_add r (ring_mul r a x)
                                         (ring_mul r y (ring_mul r a z))`) THEN
          ASM_REWRITE_TAC[RING_OF_NUM];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:C` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:C->C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(t:C->C) b IN ring_carrier c` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C))`
      MP_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `b:C`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `b:C`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `(t:C->C) b IN ring_carrier c`) THEN
    SPEC_TAC(`ring_inv c (b:C)`,`i:C`) THEN
    SPEC_TAC(`(t:C->C) b`,`tb:C`) THEN
    UNDISCH_TAC `(b:C) IN ring_carrier c` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(subfield_generated c e,c) I)
        ==> f IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
            ring_homomorphism(c,c) (f:C->C)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:C->C) IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C))`
    (fun th -> ASM_SIMP_TAC[th]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:K`; `alpha:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow c (alpha:C) p IN
      fixed_field c (group_carrier(galois_group(subfield_generated c e,c) I))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_SIMP_TAC[RING_POW] THEN
    X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
      `(f:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
      SPEC `f:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `subfield_generated (c:C ring) e`)) (concl th))) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
      (MATCH_MP RING_HOMOMORPHISM_POW th)
        (ASSUME `(alpha:C) IN ring_carrier c`)]) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_mul k a ((r:(C->C)->K) f) IN ring_carrier k`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:K`; `alpha:C`; `beta:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul c beta (ring_inv c (alpha:C)) IN
      fixed_field c (group_carrier(galois_group(subfield_generated c e,c) I))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
      `(f:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
      SPEC `f:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `subfield_generated (c:C ring) e`)) (concl th))) THEN
    SUBGOAL_THEN `ring_mul k a ((r:(C->C)->K) f) IN ring_carrier k`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul c ((f:C->C)(ring_mul c beta (ring_inv c alpha))) (f alpha) =
      f beta`
    MP_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `f:C->C`]
             RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
        (MP (ISPECL [`c:C ring`; `beta:C`; `ring_inv c alpha:C`] RING_MUL)
            (CONJ (ASSUME `(beta:C) IN ring_carrier c`)
                  (MP (ISPECL [`c:C ring`; `alpha:C`] RING_INV)
                      (ASSUME `(alpha:C) IN ring_carrier c`))))
        (ASSUME `(alpha:C) IN ring_carrier c`)))]) THEN
      AP_TERM_TAC THEN
      MP_TAC(ISPECL [`c:C ring`; `alpha:C`] FIELD_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `alpha:C`] RING_INV) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`ring_inv c (alpha:C)`,`ia:C`) THEN
      UNDISCH_TAC `(alpha:C) IN ring_carrier c` THEN
      UNDISCH_TAC `(beta:C) IN ring_carrier c` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `alpha:C`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `(psc:K->C)(ring_mul k a (r(f:C->C)))`]
      FIELD_MUL_LINV) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `alpha:C`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `(psc:K->C)(ring_mul k a (r(f:C->C)))`]
      RING_INV) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(f:C->C)(ring_mul c beta (ring_inv c alpha)) IN ring_carrier c`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_SIMP_TAC[RING_MUL; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(psc:K->C)(ring_mul k a (r(f:C->C))) IN ring_carrier c`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv c ((psc:K->C)(ring_mul k a (r(f:C->C))))`,`iu:C`) THEN
    SPEC_TAC(`ring_inv c (alpha:C)`,`ia:C`) THEN
    SPEC_TAC(`(f:C->C)(ring_mul c beta (ring_inv c alpha))`,`x:C`) THEN
    SPEC_TAC(`(psc:K->C)(ring_mul k a (r(f:C->C)))`,`u:C`) THEN
    UNDISCH_TAC `(alpha:C) IN ring_carrier c` THEN
    UNDISCH_TAC `(beta:C) IN ring_carrier c` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:K`; `b:K`; `alpha:C`; `beta:C`] THEN STRIP_TAC THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
      `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
      SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `subfield_generated (c:C ring) e`)) (concl th))) THEN
    SUBGOAL_THEN
     `ring_mul k a ((r:(C->C)->K) t) IN ring_carrier k /\
      ring_mul k b (r t) IN ring_carrier k /\
      ring_mul k (ring_add k a b) (r t) =
      ring_add k (ring_mul k a (r t)) (ring_mul k b (r t))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_ADD_RDISTRIB]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(alpha:C) IN ring_carrier c`)
            (ASSUME `(beta:C) IN ring_carrier c`))]) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `(psc:K->C)(ring_mul k a (r(t:C->C)))`;
                   `(psc:K->C)(ring_mul k b (r(t:C->C)))`;
                   `alpha:C`; `beta:C`]
     (RING_RULE `!r u v x y:A. u IN ring_carrier r /\ v IN ring_carrier r /\
                  x IN ring_carrier r /\ y IN ring_carrier r
                  ==> ring_mul r (ring_mul r u x) (ring_mul r v y) =
                      ring_mul r (ring_mul r u v) (ring_mul r x y)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `alpha:C`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Fi = group_inv (galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C)) (fr:C->C)` THEN
  SUBGOAL_THEN
   `(Fi:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
    (!x. (fr:C->C)(Fi x) = x) /\ (!x. Fi(fr x) = x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fi" THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    MATCH_MP_TAC PERMUTES_INVERSES THEN EXISTS_TAC `ring_carrier(c:C ring)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (fr:C->C) /\ ring_homomorphism(c,c) (Fi:C->C) /\
    (!y. y IN ring_carrier c ==> fr y IN ring_carrier c) /\
    (!y. y IN ring_carrier c ==> Fi y IN ring_carrier c)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (cyclotomic_character c p (Fi:C->C)) =
    ring_inv k (ring_of_int (k:K ring) (cyclotomic_character c p fr))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Fi" THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
     `group_homomorphism(galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
       (\t. ring_of_int (k:K ring) (cyclotomic_character c p t))`)) THEN
    REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho:(C->C)->K) fr IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_homomorphism
      (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
      (rho:(C->C)->K)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `fr:C->C` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k
        ==> (Fi:C->C)((psc:K->C) y) =
            psc(ring_mul k (ring_inv k (ring_of_int k
                  (cyclotomic_character c p (fr:C->C)))) y)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o C MP (ASSUME
      `(Fi:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`) o
      SPEC `Fi:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `psc:K->C`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "cyclotomic_character"
                               with Failure _ -> false)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o CONJUNCT2 o CONJUNCT2)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = ring_mul k (ring_inv k (ring_of_int k (cyclotomic_character c p fr)))
                   (ring_mul k a ((r:(C->C)->K) fr))` THEN
  SUBGOAL_THEN
   `(w:K) IN ring_carrier k /\ ring_mul k a ((r:(C->C)->K) fr) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Fi:C->C)((psc:K->C)(ring_mul k a (r(fr:C->C)))) = psc w`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k a ((r:(C->C)->K) fr)` o check
     (fun th -> is_forall(concl th) &&
                can (find_term ((=) `Fi:C->C`)) (concl th) &&
                can (find_term ((=) `psc:K->C`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul c ((Fi:C->C) alpha) ((psc:K->C) w)` THEN
  SUBGOAL_THEN
   `(Fi:C->C) alpha IN ring_carrier c /\ ~(Fi alpha = ring_0 c) /\
    (psc:K->C) w IN ring_carrier c /\ ~(psc w = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(alpha:C = ring_0 c)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(fr:C->C)(Fi(alpha:C))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `!x. (fr:C->C)(Fi x) = x`];
      REWRITE_TAC[ASSUME `(Fi:C->C) alpha = ring_0 c`] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `fr:C->C`]
           RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `fr:C->C`]
           RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[GSYM(ASSUME
      `(Fi:C->C)((psc:K->C)(ring_mul k a (r(fr:C->C)))) = psc w`)] THEN
    REWRITE_TAC[ASSUME `!x. (fr:C->C)(Fi x) = x`] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_RID; RING_POW]] THEN
  X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
    `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
    SPEC `t:C->C` o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
    can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                             with Failure _ -> false)) (concl th) &&
    can (find_term ((=) `subfield_generated (c:C ring) e`)) (concl th))) THEN
  SUBGOAL_THEN `!x. x IN e ==> (t:C->C) x = x` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)` THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `u = (fr:C->C) o (t:C->C) o (Fi:C->C)` THEN
  SUBGOAL_THEN
   `(u:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(u:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`
    MP_TAC THENL
     [SUBGOAL_THEN
       `group_mul (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C)) fr
         (group_mul (galois_group(padic_number_field p,c) h) t Fi) IN
        group_carrier(galois_group(padic_number_field p,c) h)`
      MP_TAC THENL
       [REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "u" THEN
      REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
      ALL_TAC] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
                 `k:K ring`; `rho:(C->C)->K`; `r:(C->C)->K`; `fr:C->C`;
                 `t:C->C`] TWISTED_COCYCLE_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(rho:(C->C)->K) t = ring_of_int k (cyclotomic_character c p t)`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:C->C) alpha = ring_mul c ((psc:K->C)(ring_mul k a (r u))) alpha`
  MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(u:C->C) alpha = (fr:C->C)((t:C->C)((Fi:C->C) alpha))`
    SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Fi:C->C`) THEN
  REWRITE_TAC[ASSUME `!x. (Fi:C->C)(fr x) = x`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(r:(C->C)->K) t IN ring_carrier k /\ r fr IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
    `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C))`) o
    SPEC `t:C->C` o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
    can (find_term ((=) `psc:K->C`)) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "cyclotomic_character"
                             with Failure _ -> false)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
  SUBGOAL_THEN `ring_mul k a ((r:(C->C)->K) u) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(r:(C->C)->K) u =
      ring_add k (ring_mul k (rho fr) (r t))
      (ring_mul k (ring_sub k (ring_1 k) (rho t)) (r fr))`] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[RING_SUB; RING_1; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psc:K->C)(ring_mul k a ((r:(C->C)->K) u)) IN ring_carrier c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C)((Fi:C->C) alpha) =
    ring_mul c ((psc:K->C)(ring_mul k
       (ring_inv k (ring_of_int k (cyclotomic_character c p (fr:C->C))))
       (ring_mul k a ((r:(C->C)->K) u))))
               (Fi alpha)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(t:C->C)((Fi:C->C) alpha) =
      Fi(ring_mul c ((psc:K->C)(ring_mul k a ((r:(C->C)->K) u))) alpha)`] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(c,c) (Fi:C->C)`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(psc:K->C)(ring_mul k a ((r:(C->C)->K) u)) IN ring_carrier c`)
      (ASSUME `(alpha:C) IN ring_carrier c`))]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME
      `ring_mul k a ((r:(C->C)->K) u) IN ring_carrier k`) o
      SPEC `ring_mul k a ((r:(C->C)->K) u)` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `Fi:C->C`)) (concl th) &&
      can (find_term ((=) `psc:K->C`)) (concl th))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `(Fi:C->C) alpha IN ring_carrier c`)
    (ASSUME `(psc:K->C) w IN ring_carrier c`))]) THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `w:K` th)
    (ASSUME `(w:K) IN ring_carrier k`)]) o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `t:C->C`)) (concl th) &&
    can (find_term ((=) `psc:K->C`)) (concl th) &&
    length(fst(strip_forall(concl th))) = 1)) THEN
  ALL_TAC THEN
  REWRITE_TAC[ASSUME `(t:C->C)((Fi:C->C) alpha) =
    ring_mul c ((psc:K->C)(ring_mul k
       (ring_inv k (ring_of_int k (cyclotomic_character c p (fr:C->C))))
       (ring_mul k a ((r:(C->C)->K) u)))) (Fi alpha)`] THEN
  SUBGOAL_THEN
   `ring_add k
     (ring_mul k (ring_inv k (ring_of_int k
        (cyclotomic_character c p (fr:C->C))))
       (ring_mul k a ((r:(C->C)->K) u)))
     (ring_mul k (ring_of_int k (cyclotomic_character c p (t:C->C))) w) =
    ring_add k
     (ring_mul k (ring_mul k (ring_mul k ((rho:(C->C)->K) fr)
        (ring_inv k (ring_of_int k (cyclotomic_character c p fr)))) a)
       (r t)) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `(r:(C->C)->K) u =
      ring_add k (ring_mul k (rho fr) (r t))
      (ring_mul k (ring_sub k (ring_1 k) (rho t)) (r fr))`;
      ASSUME `(rho:(C->C)->K) t =
              ring_of_int k (cyclotomic_character c p t)`] THEN
    EXPAND_TAC "w" THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `ring_of_int (k:K ring)
                    (cyclotomic_character c p (fr:C->C))`]
      RING_INV) THEN
    REWRITE_TAC[RING_OF_INT] THEN
    MP_TAC(ISPECL [`k:K ring`; `cyclotomic_character c p (t:C->C)`]
      RING_OF_INT) THEN
    MP_TAC(ASSUME `(rho:(C->C)->K) fr IN ring_carrier k`) THEN
    MP_TAC(ASSUME `(r:(C->C)->K) t IN ring_carrier k`) THEN
    MP_TAC(ASSUME `(r:(C->C)->K) fr IN ring_carrier k`) THEN
    MP_TAC(ASSUME `(a:K) IN ring_carrier k`) THEN
    SPEC_TAC(`ring_inv (k:K ring)
              (ring_of_int k (cyclotomic_character c p (fr:C->C)))`,
             `ci:K`) THEN
    SPEC_TAC(`ring_of_int (k:K ring) (cyclotomic_character c p (t:C->C))`,
             `ct:K`) THEN
    SPEC_TAC(`(rho:(C->C)->K) fr`,`rf:K`) THEN
    SPEC_TAC(`(r:(C->C)->K) t`,`x1:K`) THEN
    SPEC_TAC(`(r:(C->C)->K) fr`,`x2:K`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_inv k (ring_of_int k
        (cyclotomic_character c p (fr:C->C))))
       (ring_mul k a ((r:(C->C)->K) u)) IN ring_carrier k /\
    ring_mul k (ring_of_int k (cyclotomic_character c p (t:C->C))) w
      IN ring_carrier k /\
    ring_mul k (ring_mul k (ring_mul k ((rho:(C->C)->K) fr)
        (ring_inv k (ring_of_int k (cyclotomic_character c p fr)))) a)
       (r t) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [SIMP_TAC[RING_INV; RING_OF_INT]; FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_OF_INT];
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_INV; RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c
     ((psc:K->C)(ring_mul k (ring_inv k (ring_of_int k
        (cyclotomic_character c p (fr:C->C))))
       (ring_mul k a ((r:(C->C)->K) u))))
     (psc(ring_mul k (ring_of_int k (cyclotomic_character c p (t:C->C))) w)) =
    ring_mul c
     (psc(ring_mul k (ring_mul k (ring_mul k ((rho:(C->C)->K) fr)
        (ring_inv k (ring_of_int k (cyclotomic_character c p fr)))) a)
       (r t)))
     (psc w)`
  MP_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(psc:K->C)(ring_add k
       (ring_mul k (ring_inv k (ring_of_int k
          (cyclotomic_character c p (fr:C->C))))
         (ring_mul k a ((r:(C->C)->K) u)))
       (ring_mul k (ring_of_int k (cyclotomic_character c p (t:C->C))) w))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier k /\ y IN ring_carrier k
        ==> (psc:K->C)(ring_add k x y) = ring_mul c (psc x) (psc y)`) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ASSUME `ring_add k
       (ring_mul k (ring_inv k (ring_of_int k
          (cyclotomic_character c p (fr:C->C))))
         (ring_mul k a ((r:(C->C)->K) u)))
       (ring_mul k (ring_of_int k (cyclotomic_character c p (t:C->C))) w) =
      ring_add k
       (ring_mul k (ring_mul k (ring_mul k ((rho:(C->C)->K) fr)
          (ring_inv k (ring_of_int k (cyclotomic_character c p fr)))) a)
         (r t)) w`] THEN
      MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier k /\ y IN ring_carrier k
        ==> (psc:K->C)(ring_add k x y) = ring_mul c (psc x) (psc y)`) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b x d e:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                    x IN ring_carrier r /\ d IN ring_carrier r /\
                    e IN ring_carrier r
                    ==> ring_mul r a b = ring_mul r d e
                        ==> ring_mul r (ring_mul r a x) b =
                            ring_mul r d (ring_mul r x e)`) THEN
  ASM_SIMP_TAC[]);;

let TWISTED_KUMMER_COBOUNDARY_PRINCIPAL = prove
 (`!(H:E group) (k:K ring) (c:C ring) chi act psc z p t0.
        field k /\ ring_char k = p /\ prime p /\ field c /\
        (!x. x IN ring_carrier k
             ==> psc x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psc(ring_add k x y) = ring_mul c (psc x) (psc y)) /\
        (!n x. x IN ring_carrier k
               ==> psc(ring_mul k (ring_of_num k n) x) = ring_pow c
                 (psc x) n) /\
        (!x. x IN ring_carrier k /\
             (!a. a IN ring_carrier k ==> psc(ring_mul k a x) = ring_1 c)
             ==> x = ring_0 k) /\
        group_homomorphism(H,unit_group k) chi /\
        (!h. h IN group_carrier H
             ==> ?n. chi h = ring_of_num k n /\
                     !u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c
                         ==> act h u = ring_pow c u n) /\
        (!h. h IN group_carrier H ==> z h IN ring_carrier k) /\
        (!s t. s IN group_carrier H /\ t IN group_carrier H
               ==> z(group_mul H s t) = ring_add k (z s)
                 (ring_mul k (chi s) (z t))) /\
        (!a. a IN ring_carrier k
             ==> ?e. e IN ring_carrier c /\ ring_pow c e p = ring_1 c /\
                     !h. h IN group_carrier H
                         ==> ring_mul c (psc(ring_mul k a (z h))) e =
                             act h e) /\
        t0 IN group_carrier H /\ ~(chi t0 = ring_1 k)
        ==> ?m. m IN ring_carrier k /\
                !h. h IN group_carrier H
                    ==> z h = ring_mul k (ring_sub k (chi h) (ring_1 k)) m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let lab = ["";"";"";"";"psi1";"psiadd";"psinum";"nondeg";"";"chin";"";
               "coc";"cob";"";""] in
    EVERY (map2 (fun l t -> if l = "" then ASSUME_TAC t
                            else if l = "nondeg" then
                              LABEL_TAC l (MATCH_MP (MESON[]
                               `(!x:K. P x /\ (!a:K. Q a ==> R a
                                               x) ==> x = (z:K))
                                ==> (!x. P x /\ ~(x = z) ==> ?a. Q a /\
                                     ~R a x)`) t)
                            else LABEL_TAC l t)
                lab ths)) THEN
  SUBGOAL_THEN
   `(!h. h IN group_carrier H ==> (chi:E->K) h IN ring_carrier k /\
                                   ~(chi h = ring_0 k)) /\
    (chi:E->K)(group_id H) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(H,unit_group k) (chi:E->K)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(psc:K->C)(ring_0 k) = ring_1 c` ASSUME_TAC THENL
   [USE_THEN "psinum" (MP_TAC o SPECL [`0`; `ring_1(k:K ring)`]) THEN
    REWRITE_TAC[ring_of_num; RING_1; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> (psc:K->C)(ring_neg k x) = ring_pow c (psc x) (p - 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ring_inv c ((psc:K->C) x)` THEN
    CONJ_TAC THENL [CONV_TAC SYM_CONV; ALL_TAC] THEN
    MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW; RING_NEG] THENL
     [USE_THEN "psiadd" (MP_TAC o SPECL [`x:K`; `ring_neg k (x:K)`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_ADD_RNEG];
      REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
      SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h x. h IN group_carrier H /\ x IN ring_carrier k
          ==> (psc:K->C)(ring_mul k (chi h) x) = (act:E->C->C) h (psc x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "chin" (MP_TAC o SPEC `h:E`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (chi t0) (ring_1 k) IN ring_carrier k /\
                ~(ring_sub k ((chi:E->K) t0) (ring_1 k) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `m = ring_mul k ((z:E->K) t0)
          (ring_inv k (ring_sub k ((chi:E->K) t0) (ring_1 k)))` THEN
  SUBGOAL_THEN
   `(m:K) IN ring_carrier k /\
    ring_mul k (ring_sub k ((chi:E->K) t0) (ring_1 k)) m = z t0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r u v w:A. w IN ring_carrier r /\ u IN ring_carrier r /\
                  v IN ring_carrier r /\ ring_mul r u v = ring_1 r
                  ==> ring_mul r u (ring_mul r w v) = w`) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> !h. h IN group_carrier H
                ==> (psc:K->C)(ring_mul k a (ring_sub k ((z:E->K) h)
                      (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m))) =
                    ring_1 c`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "cob" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ee")))) THEN
    ABBREV_TAC `q = (psc:K->C)(ring_mul k a m)` THEN
    SUBGOAL_THEN `(q:C) IN ring_carrier c /\ ring_pow c q p = ring_1 c`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN USE_THEN "psi1" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    ABBREV_TAC `e' = ring_mul c (e:C) (ring_pow c q (p - 1))` THEN
    SUBGOAL_THEN `(e':C) IN ring_carrier c /\ ring_pow c e' p = ring_1 c`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "e'" THEN
      SIMP_TAC[RING_MUL; RING_POW; RING_MUL_POW; ASSUME
               `(e:C) IN ring_carrier c`;
               ASSUME `(q:C) IN ring_carrier c`] THEN
      REWRITE_TAC[ASSUME `ring_pow c (e:C) p = ring_1 c`] THEN
      SIMP_TAC[GSYM RING_POW_MUL; ASSUME `(q:C) IN ring_carrier c`] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      SIMP_TAC[RING_POW_MUL; ASSUME `(q:C) IN ring_carrier c`] THEN
      REWRITE_TAC[ASSUME `ring_pow c (q:C) p = ring_1 c`] THEN
      SIMP_TAC[RING_POW_ONE; RING_MUL_LID; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN group_carrier H
          ==> ring_mul c ((psc:K->C)(ring_mul k a (ring_sub k ((z:E->K) h)
                (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m)))) e' =
              (act:E->C->C) h e'`
    (LABEL_TAC "ee'") THENL
     [X_GEN_TAC `h:E` THEN DISCH_TAC THEN
      USE_THEN "chin" (MP_TAC o SPEC `h:E`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "actn"))) THEN
      ABBREV_TAC
       `X = (psc:K->C)(ring_mul k a (ring_sub k ((z:E->K) h)
              (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m)))` THEN
      SUBGOAL_THEN
       `(z:E->K) h IN ring_carrier k /\ (chi:E->K) h IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(X:C) IN ring_carrier c` ASSUME_TAC THENL
       [EXPAND_TAC "X" THEN
        USE_THEN "psi1" (MP_TAC o SPEC
         `ring_mul k a (ring_sub k ((z:E->K) h)
            (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m))`) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1; RING_OF_NUM];
          SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
   `(psc:K->C)(ring_mul k a ((z:E->K) h)) =
    ring_mul c X (ring_mul c ((act:E->C->C) h q) (ring_pow c q (p - 1)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k a ((z:E->K) h) =
      ring_add k (ring_mul k a (ring_sub k (z h)
        (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m)))
       (ring_add k (ring_mul k (chi h) (ring_mul k a m))
                   (ring_neg k (ring_mul k a m)))`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:K) IN ring_carrier k`; `(z:E->K) h IN ring_carrier k`;
        `(chi:E->K) h IN ring_carrier k`; `(m:K) IN ring_carrier k`] THEN
      SPEC_TAC(`(z:E->K) h`,`u:K`) THEN SPEC_TAC(`(chi:E->K) h`,`v:K`) THEN
      SPEC_TAC(`m:K`,`w:K`) THEN SPEC_TAC(`a:K`,`b:K`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k a (ring_sub k ((z:E->K) h)
        (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m)) IN
          ring_carrier k /\
      ring_mul k ((chi:E->K) h) (ring_mul k a m) IN ring_carrier k /\
      ring_neg k (ring_mul k a m) IN ring_carrier k /\
      ring_mul k a m IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_SUB ORELSE
              MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_ADD) THEN
             REPEAT CONJ_TAC) THEN
      ASM_REWRITE_TAC[RING_1];
      ALL_TAC] THEN
    USE_THEN "psiadd" (fun th -> SIMP_TAC[th; RING_ADD;
      ASSUME `ring_mul k a (ring_sub k ((z:E->K) h)
        (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m)) IN
          ring_carrier k`;
      ASSUME `ring_mul k ((chi:E->K) h) (ring_mul k a m) IN ring_carrier k`;
      ASSUME `ring_neg k (ring_mul k a (m:K)) IN ring_carrier k`]) THEN
    REWRITE_TAC[ASSUME `(psc:K->C)(ring_mul k a (ring_sub k ((z:E->K) h)
            (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m))) = X`] THEN
    SIMP_TAC[ASSUME `!h x. h IN group_carrier H /\ x IN ring_carrier k
          ==> (psc:K->C)(ring_mul k (chi h) x) = (act:E->C->C) h (psc x)`;
             ASSUME `!x. x IN ring_carrier k
        ==> (psc:K->C)(ring_neg k x) = ring_pow c (psc x) (p - 1)`;
             ASSUME `(h:E) IN group_carrier H`;
             ASSUME `ring_mul k a (m:K) IN ring_carrier k`] THEN
    REWRITE_TAC[ASSUME `(psc:K->C)(ring_mul k a m) = q`];
    ALL_TAC] THEN
      SUBGOAL_THEN
   `(act:E->C->C) h e = ring_pow c e n /\ act h q = ring_pow c q n /\
    act h e' = ring_pow c e' n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "actn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
      USE_THEN "ee" (MP_TAC o SPEC `h:E`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(psc:K->C)(ring_mul k a ((z:E->K) h)) =
    ring_mul c X (ring_mul c ((act:E->C->C) h q) (ring_pow c q (p - 1)))`;
    ASSUME `(act:E->C->C) h e = ring_pow c e n`;
    ASSUME `(act:E->C->C) h q = ring_pow c q n`;
    ASSUME `(act:E->C->C) h e' = ring_pow c e' n`] THEN
  EXPAND_TAC "e'" THEN
  SIMP_TAC[RING_MUL_POW; RING_POW; ASSUME `(e:C) IN ring_carrier c`;
           ASSUME `(q:C) IN ring_carrier c`] THEN
  SIMP_TAC[GSYM RING_POW_MUL; ASSUME `(q:C) IN ring_carrier c`] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `(p - 1) * n = n * (p - 1)`] THEN
  SIMP_TAC[RING_POW_MUL; ASSUME `(q:C) IN ring_carrier c`] THEN
      SUBGOAL_THEN
   `ring_mul c (ring_pow c (q:C) n) (ring_pow c (ring_pow c q n) (p - 1)) =
    ring_1 c`
  ASSUME_TAC THENL
   [SIMP_TAC[GSYM(CONJUNCT2 ring_pow); RING_POW;
             ASSUME `(q:C) IN ring_carrier c`] THEN
    SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[GSYM RING_POW_MUL; ASSUME `(q:C) IN ring_carrier c`] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    SIMP_TAC[RING_POW_MUL; ASSUME `(q:C) IN ring_carrier c`] THEN
    REWRITE_TAC[ASSUME `ring_pow c (q:C) p = ring_1 c`; RING_POW_ONE];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!r x e q1 qn rr en:A.
        x IN ring_carrier r /\ e IN ring_carrier r /\ q1 IN ring_carrier r /\
        qn IN ring_carrier r /\ rr IN ring_carrier r /\
        en IN ring_carrier r /\ ring_mul r qn rr = ring_1 r
        ==> ring_mul r (ring_mul r x (ring_mul r qn q1)) e = en
            ==> ring_mul r x (ring_mul r e q1) = ring_mul r en rr`) THEN
  ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `e' = ring_1(c:C ring)` ASSUME_TAC THENL
   [USE_THEN "ee'" (MP_TAC o SPEC `t0:E`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k ((z:E->K) t0)
        (ring_mul k (ring_sub k ((chi:E->K) t0) (ring_1 k)) m) = ring_0 k`
    SUBST1_TAC THENL
     [REWRITE_TAC[ASSUME `ring_mul k (ring_sub k ((chi:E->K) t0) (ring_1 k)) m =
                          (z:E->K) t0`] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LID] THEN
    USE_THEN "chin" (MP_TAC o SPEC `t0:E`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPEC `e':C`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM(MATCH_MP RING_POW_1
      (ASSUME `(e':C) IN ring_carrier c`))] THEN
    MATCH_MP_TAC(TAUT `(~q ==> ~p) ==> p ==> q`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_order c (e':C) = p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `e':C`; `1`; `n0:num`] RING_POW_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      DISCH_TAC THEN UNDISCH_TAC `ring_pow c (e':C) p = ring_1 c` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((chi:E->K) t0 = ring_1 k)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(1 == n0) (mod p)` THEN REWRITE_TAC[CONG_SYM];
    ALL_TAC] THEN
  X_GEN_TAC `h:E` THEN DISCH_TAC THEN
  USE_THEN "ee'" (MP_TAC o SPEC `h:E`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `e' = ring_1(c:C ring)`] THEN
  USE_THEN "chin" (MP_TAC o SPEC `h:E`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (CONJUNCTS_THEN2 (K ALL_TAC)
    (MP_TAC o SPEC `ring_1(c:C ring)`))) THEN
  REWRITE_TAC[RING_1; RING_POW_ONE] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MUL_RID THEN
  USE_THEN "psi1" (fun th -> MATCH_MP_TAC(CONJUNCT1(REWRITE_RULE[IMP_CONJ;
    RIGHT_FORALL_IMP_THM; FORALL_AND_THM; TAUT
      `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] th))) THEN
  REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_SUB) THEN
         REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  EXISTS_TAC `m:K` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:E` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(z:E->K) h IN ring_carrier k /\
    ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((z:E->K) h)
      (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m) = ring_0 k`
  MP_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    USE_THEN "nondeg" (MP_TAC o SPEC
     `ring_sub k ((z:E->K) h)
        (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~((psc:K->C)(ring_mul k a (ring_sub k ((z:E->K) h)
          (ring_mul k (ring_sub k ((chi:E->K) h) (ring_1 k)) m))) =
        ring_1 c)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:K` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `psc:K->C`)) (concl th) &&
      can (find_term ((=) `m:K`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `h:E`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC RING_SUB_EQ_0 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Values and residue fields. c has a nonarchimedean absolute value g0 with  *)
(* the same unit ball, normalized on Q_p and Galois invariant                *)
(* (PADIC_ALGEBRAIC_CLOSURE_NORMALIZED_ABSOLUTE_VALUE); the values of the    *)
(* nonzero elements of the level are powers of p                             *)
(* (PADIC_LEVEL_NORMALIZED_VALUES). For a finite Galois subfield e, the g0   *)
(* unit ball of e modulo {g0 < 1} is a finite field of characteristic p      *)
(* (PADIC_GALOIS_SUBFIELD_RESIDUE_FIELD), and a Frobenius lift f has g0(f x  *)
(* - x^p) < 1 on the unit ball (PADIC_FROBENIUS_LIFT_RESIDUE).               *)
(* ------------------------------------------------------------------------- *)

let PADIC_ALGEBRAIC_CLOSURE_NORMALIZED_ABSOLUTE_VALUE = prove
 (`!p (c:C ring) h.
        prime p /\ algebraic_extension(padic_number_field p,c) h
        ==> ?g. nonarchimedean_absolute_value c g /\
                (!x. x IN ring_carrier(padic_number_field p)
                     ==> g(h x) =
                         if x = ring_0(padic_number_field p) then &0
                         else &p zpow
                              --(dedekind_valuation
                                   (padic_integer_ring p,padic_number_field p)
                                   (padic_integer_inclusion p)
                                   (ideal_generated (padic_integer_ring p)
                                     {padic_integer_map p (&p)}) x)) /\
                (!x. x IN ring_carrier c
                     ==> (g x <= &1 <=>
                          integral_element (padic_integer_ring p,c)
                           (h o padic_integer_inclusion p) x)) /\
                (!s x. s IN group_carrier
                              (galois_group(padic_number_field p,c) h) /\
                       x IN ring_carrier c
                       ==> g(s x) = g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:C->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uniq")))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:C->C`; `x:C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (s:C->C) /\
    (!y. y IN ring_carrier c ==> s y IN ring_carrier c) /\
    (!y. y IN ring_carrier c ==> (s y = ring_0 c <=> y = ring_0 c)) /\
    (!y. y IN ring_carrier(padic_number_field p)
         ==> s((h:((num->int->bool)#(num->int->bool)->bool)->C) y) = h y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(s:C->C) IN group_carrier(galois_group
      (padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `s:C->C`; `y:C`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier c ==> ((g:C->real) o (s:C->C)) y = g y`
  (fun th -> MP_TAC(SPEC `x:C` th) THEN ASM_REWRITE_TAC[o_THM]) THEN
  REMOVE_THEN "uniq" MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[o_THM]] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier c /\ y IN ring_carrier c
           ==> (s:C->C)(ring_mul c x y) = ring_mul c (s x) (s y)) /\
    (!x y. x IN ring_carrier c /\ y IN ring_carrier c
           ==> (s:C->C)(ring_add c x y) = ring_add c (s x) (s y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(c,c) (s:C->C)`));
      MATCH_ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism(c,c) (s:C->C)`))];
    ALL_TAC] THEN
  UNDISCH_TAC `nonarchimedean_absolute_value c (g:C->real)` THEN
  REWRITE_TAC[nonarchimedean_absolute_value; absolute_value; o_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let PADIC_LEVEL_NORMALIZED_VALUES = prove
 (`!p (c:C ring) h g0 n x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g0 /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g0(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        (!x. x IN ring_carrier c
             ==> (g0 x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides n) /\
        x IN ring_carrier
              (subfield_generated c
                (IMAGE h (ring_carrier(padic_number_field p)) UNION
                 {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c})) /\
        ~(x = ring_0 c)
        ==> ?v. g0 x = &p zpow v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field p,padic_number_field p) I /\
    ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
      REWRITE_TAC[RING_ISOMORPHISM_I] THEN
      ASM_SMT_TAC[algebraic_extension; field_extension];
      ASM_SMT_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g0:C->real`; `n:num`;
    `x:C`] PADIC_ROOTS_OF_UNITY_ABSOLUTE_VALUE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `y = ring_0(padic_number_field p)` THENL
   [UNDISCH_TAC `(g0:C->real) x =
                 g0((h:((num->int->bool)#(num->int->bool)->bool)->C) y)` THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`)] THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`]
           NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[absolute_value] THEN
    DISCH_THEN(MP_TAC o SPEC `x:C` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

let PADIC_GALOIS_SUBFIELD_RESIDUE_FIELD = prove
 (`!p (c:C ring) h g0 e.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g0 /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g0(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        (!x. x IN ring_carrier c
             ==> (g0 x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        e IN finite_galois_subfields(padic_number_field p,c) h
        ==> ring_carrier(subfield_generated c e) = e /\
            maximal_ideal
             (subring_generated (subfield_generated c e)
               {x | x IN e /\ g0 x <= &1})
             {x | x IN e /\ g0 x < &1} /\
            field(quotient_ring
                   (subring_generated (subfield_generated c e)
                     {x | x IN e /\ g0 x <= &1})
                   {x | x IN e /\ g0 x < &1}) /\
            FINITE(ring_carrier
                    (quotient_ring
                      (subring_generated (subfield_generated c e)
                        {x | x IN e /\ g0 x <= &1})
                      {x | x IN e /\ g0 x < &1})) /\
            ring_char(quotient_ring
                       (subring_generated (subfield_generated c e)
                         {x | x IN e /\ g0 x <= &1})
                       {x | x IN e /\ g0 x < &1}) = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated c e) = (e:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(subfield_generated c (e:C->bool)) /\
    nonarchimedean_absolute_value (subfield_generated c e) (g0:C->real) /\
    ring_homomorphism(padic_number_field p,subfield_generated c e)
     (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h /\
    ring_monomorphism(subfield_generated c e,c) I /\
    ring_homomorphism(padic_integer_ring p,padic_number_field p)
     (padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; DISCH_TAC] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `nonarchimedean_absolute_value c (g0:C->real)` THEN
      REWRITE_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE] THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
      MP_TAC(ISPECL [`c:C ring`; `e:C->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[];
      ASM_SMT_TAC[finite_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[algebraic_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[ring_monomorphism; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                  I_THM] THEN MESON_TAC[];
      MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN ASM_REWRITE_TAC[] THEN
      SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal
     (subring_generated (subfield_generated c e)
       {x | x IN e /\ (g0:C->real) x <= &1})
     {x | x IN e /\ g0 x < &1}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated c (e:C->bool)`; `g0:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated (subfield_generated c e)
       {x | x IN e /\ (g0:C->real) x <= &1})
     {x | x IN e /\ g0 x < &1}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
  SUBGOAL_THEN
   `{x | integral_element (padic_integer_ring p,subfield_generated c e)
           ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
            padic_integer_inclusion p) x} =
    {x | x IN e /\ (g0:C->real) x <= &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `subfield_generated c (e:C->bool)`;
        `c:C ring`;
        `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p`; `I:C->C`; `x:C`]
       INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[I_O_ID; I_THM; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
      STRIP_TAC THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE THEN
      MAP_EVERY EXISTS_TAC [`c:C ring`; `I:C->C`] THEN
      ASM_REWRITE_TAC[I_O_ID; I_THM] THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `subfield_generated c (e:C->bool)`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `{x | x IN e /\ (g0:C->real) x < &1}`]
      PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` PADIC_DEDEKIND_VALUATION_P) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num c p IN e /\ (g0:C->real)(ring_of_num c p) < &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num c p =
      (h:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_of_num (padic_number_field p) p)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_MINUS1] THEN
    MATCH_MP_TAC REAL_INV_LT_1 THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `R = subring_generated (subfield_generated c e)
         {x | x IN e /\ (g0:C->real) x <= &1}` THEN
  ABBREV_TAC `m = {x | x IN e /\ (g0:C->real) x < &1}` THEN
  SUBGOAL_THEN `ring_ideal R (m:C->bool) /\ maximal_ideal R m` STRIP_ASSUME_TAC
  THENL [MAP_EVERY EXPAND_TAC ["R"; "m"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier R = {x | x IN e /\ (g0:C->real) x <= &1} /\
                ring_of_num R p = ring_of_num (c:C ring) p /\
                ring_0 R = ring_0 c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
                CONJUNCT2 SUBRING_GENERATED; CONJUNCT2 SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MP_TAC(ISPECL [`subfield_generated c (e:C->bool)`; `g0:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(quotient_ring R (m:C->bool)) divides p`
  MP_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:num` o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[QUOTIENT_RING] THEN
    MP_TAC(ISPECL [`R:C ring`; `m:C->bool`; `ring_of_num R p:C`;
                   `ring_0 R:C`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`R:C ring`; `ring_of_num R p:C`] RING_SUB_RZERO) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "m" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring R (m:C->bool)) = 1 \/
    ring_char(quotient_ring R m) = p`
  MP_TAC THENL [ASM_SMT_TAC[prime]; ALL_TAC] THEN
  REWRITE_TAC[RING_CHAR_EQ_1; TRIVIAL_RING_10] THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING]);;

let PADIC_FROBENIUS_LIFT_RESIDUE = prove
 (`!p (c:C ring) h g0 f x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g0 /\
        (!x. x IN ring_carrier c
             ==> (g0 x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        (!s x. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               x IN ring_carrier c
               ==> g0(s x) = g0 x) /\
        f IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!z n. z IN ring_carrier c /\ ~(p divides n) /\
               ring_pow c z n = ring_1 c
               ==> f z = ring_pow c z p) /\
        x IN ring_carrier c /\ g0 x <= &1
        ==> g0(ring_sub c (f x) (ring_pow c x p)) < &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [NONARCHIMEDEAN_ABSOLUTE_VALUE]) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier c /\ b IN ring_carrier c
          ==> (g0:C->real)(ring_sub c a b) <= max (g0 a) (g0 b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `b:C`] ABSOLUTE_VALUE_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (f:C->C) /\
    (!y. y IN ring_carrier c ==> f y IN ring_carrier c)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `(f:C->C) IN group_carrier(galois_group
      (padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
    SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `x:C`]
    PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
                 `!a u v:real. a <= max u v /\ u < &1 /\ v < &1 ==>
                  a < &1`) THEN
    EXISTS_TAC `(g0:C->real)((f:C->C) x)` THEN
    EXISTS_TAC `(g0:C->real)(ring_pow c (x:C) p)` THEN
    ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(g0:C->real) x` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real) z = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((p:num) divides n)` THEN
      ASM_REWRITE_TAC[DIVIDES_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g0:C->real) z pow n = &1` MP_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `z:C`; `n:num`]
        ABSOLUTE_VALUE_POW) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_1] THEN
    SUBGOAL_THEN `&0 <= (g0:C->real) z` MP_TAC THENL
     [ASM_SIMP_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:C->C) z = ring_pow c z p` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `f:C->C`)) (concl th))) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c ((f:C->C) x) (ring_pow c x p) =
    ring_add c (ring_sub c (f x) (f z))
               (ring_sub c (ring_pow c z p) (ring_pow c x p))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `(f:C->C) x`; `ring_pow c (z:C) p`;
                   `ring_pow c (x:C) p`]
     (RING_RULE `!r a b d:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                   d IN ring_carrier r
                   ==> ring_sub r a d =
                       ring_add r (ring_sub r a b) (ring_sub r b d)`)) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
               `!a u v:real. a <= max u v /\ u < &1 /\ v < &1 ==> a < &1`) THEN
  EXISTS_TAC `(g0:C->real)(ring_sub c ((f:C->C) x) (f z))` THEN
  EXISTS_TAC `(g0:C->real)(ring_sub c (ring_pow c z p) (ring_pow c x p))` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> try fst(dest_const t) = "real_max"
                               with Failure _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_add"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW];
    SUBGOAL_THEN `ring_sub c ((f:C->C) x) (f z) = f(ring_sub c x z)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = subring_generated c
         {y | y IN ring_carrier c /\ (g0:C->real) y <= &1}` THEN
  SUBGOAL_THEN
   `ring_carrier R = {y | y IN ring_carrier c /\ (g0:C->real) y <= &1} /\
    ring_sub R = ring_sub (c:C ring) /\ ring_pow R = ring_pow c /\
    ring_mul R = ring_mul c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                CONJUNCT2 SUBRING_GENERATED] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:C ring`; `z:C`; `x:C`; `p:num`] RING_DIVIDES_SUB_POW) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LE_REFL; ring_divides] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(g0:C->real)(ring_sub c z x)` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RING_SUB];
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `ring_sub c x (z:C)`]
      ABSOLUTE_VALUE_NEG) THEN
    ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB]]);;

(* ------------------------------------------------------------------------- *)
(* p-th roots and the unit logarithm. y^n - 1 is the product of the y - z^j  *)
(* for z of order n (RING_POW_SUB_1_PRODUCT_ROOTS). For p odd, an x in e     *)
(* with g0(x - 1) <= p^-2 is a p-th power in e: the root nearest 1 is within *)
(* g0(1 - zeta) of 1 and is fixed by Gal(c/e) (PADIC_PTH_ROOT_NEAR_ONE).     *)
(* With Q = |O_e/m_e| - 1, lam(w) = the class of (w^Q - 1)/p is additive on  *)
(* units, kills p-th powers, has lam(f w) = lam(w)^p for a Frobenius lift f, *)
(* and is 0 only on p-th powers (PADIC_GALOIS_SUBFIELD_UNIT_LOG).            *)
(* ------------------------------------------------------------------------- *)

let RING_POW_SUB_1_PRODUCT_ROOTS = prove
 (`!(r:A ring) z n y.
        integral_domain r /\ z IN ring_carrier r /\ ring_order r z = n /\
        ~(n = 0) /\ y IN ring_carrier r
        ==> ring_sub r (ring_pow r y n) (ring_1 r) =
            ring_product r {j | j < n} (\j. ring_sub r y (ring_pow r z j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `n:num`] POLY_VAR_POW_SUB_1_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\q. poly_eval (r:A ring) q y`) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[POLY_EVAL_RING_PRODUCT; FINITE_NUMSEG_LT; IN_ELIM_THM;
               GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST; RING_POW; RING_POLYNOMIAL_POW;
               RING_POLYNOMIAL_1] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_1;
               POLY_EVAL_CONST; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_POW;
               RING_POLYNOMIAL_1; RING_POLYNOMIAL_CONST; RING_POW]);;

let PADIC_PTH_ROOT_NEAR_ONE = prove
 (`!p (c:C ring) h g0 e x.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g0 /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g0(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        (!s x. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               x IN ring_carrier c
               ==> g0(s x) = g0 x) /\
        e subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET e /\
        x IN e /\ g0(ring_sub c x (ring_1 c)) <= inv(&p) pow 2
        ==> ?b. b IN e /\ ring_pow c b p = x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_char(c:C ring) = 0 /\
    ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    field_extension(padic_number_field p,c) h /\
    (x:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `field_extension(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`
    ASSUME_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
      ASM_SMT_TAC[field_extension];
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [NONARCHIMEDEAN_ABSOLUTE_VALUE]) THEN
  SUBGOAL_THEN `(g0:C->real)(ring_of_num c p) = inv(&p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_DEDEKIND_VALUATION_P) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_num c p =
      (h:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_of_num (padic_number_field p) p)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_MINUS1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `zt:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_pow c zt p = ring_1(c:C ring) /\ ~(zt = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_order c (zt:C) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d = (g0:C->real)(ring_sub c (ring_1 c) zt)` THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier c /\ ring_pow c w p = ring_1 c /\
        ~(w = ring_1 c)
        ==> (g0:C->real)(ring_sub c (ring_1 c) w) = d`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `p - 1` THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `p:num`; `w:C`]
      NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1) THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `p:num`; `zt:C`]
      NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d /\ d pow (p - 1) = inv(&p)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `p:num`; `zt:C`]
      NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `x:C`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(g0:C->real)(ring_sub c x (ring_1 c)) =
    product {j | j < p} (\j. g0(ring_sub c y (ring_pow c zt j)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `zt:C`; `p:num`; `y:C`]
      RING_POW_SUB_1_PRODUCT_ROOTS) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`;
                   `\j. ring_sub c y (ring_pow c (zt:C) j)`; `{j:num | j < p}`]
      ABSOLUTE_VALUE_RING_PRODUCT) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_SUB;
                 RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `IMAGE (\j. (g0:C->real)(ring_sub c y (ring_pow c zt j))) {j | j < p}`
   INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; IMAGE_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN ASM_SIMP_TAC[PRIME_IMP_NZ; LE_1];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && can (find_term (fun t -> try fst(dest_const t) =
      "inf" with Failure _ -> false)) (lhs(concl th)))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(g0:C->real)(ring_sub c y (ring_pow c zt j0)) < d`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `d pow p <= inv(&p) pow 2` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(g0:C->real)(ring_sub c x (ring_1 c))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`d:real`; `{j:num | j < p}`] PRODUCT_CONST) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC PRODUCT_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS
       `(g0:C->real)(ring_sub c y (ring_pow c zt j0))` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `d pow p = inv(&p) * d` SUBST1_TAC THENL
     [SUBGOAL_THEN `p = SUC(p - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `3 <= p` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(&p) /\ inv(&p) < &1 /\ &3 <= (&p:real)`
      STRIP_ASSUME_TAC
    THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_SIMP_TAC[REAL_OF_NUM_LE] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
                      ALL_TAC] THEN
      MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_SIMP_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `d <= inv(&p)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `inv(&p)` THEN
      ASM_REWRITE_TAC[GSYM REAL_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `inv(&p) <= inv(&p) pow 2` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `inv(&p) pow (p - 1)` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o check
          (fun th -> is_eq(concl th) && lhs(concl th) =
           `(d:real) pow (p - 1)`)) THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_POW_MONO_INV THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2; REAL_NOT_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real) zt = &1 /\ (d:real) < &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(g0:C->real) zt pow p = &1` MP_TAC THENL
       [MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `zt:C`; `p:num`]
          ABSOLUTE_VALUE_POW) THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_POW_EQ_1; PRIME_IMP_NZ] THEN
      SUBGOAL_THEN `&0 <= (g0:C->real) zt` MP_TAC THENL
       [ASM_SIMP_TAC[]; REAL_ARITH_TAC];
      REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`p - 1`; `d:real`] REAL_POW_LE_1) THEN
      ASM_REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_INV_LT_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c zt (p - j0) IN ring_carrier c /\
    ring_mul c (ring_pow c zt (p - j0)) (ring_pow c zt j0) =
    ring_1(c:C ring) /\
    ring_pow c (ring_pow c zt (p - j0)) p = ring_1 c /\
    (g0:C->real)(ring_pow c zt (p - j0)) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD; SUB_ADD; LT_IMP_LE] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; REAL_POW_ONE; FIELD_NONTRIVIAL] THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  ABBREV_TAC `y0 = ring_mul c y (ring_pow c zt (p - j0)):C` THEN
  SUBGOAL_THEN `(y0:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN
    SIMP_TAC[RING_MUL; RING_POW; ASSUME `(y:C) IN ring_carrier c`;
             ASSUME `(zt:C) IN ring_carrier c`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (y0:C) p = x` ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN
    SIMP_TAC[RING_MUL_POW; RING_POW; ASSUME `(y:C) IN ring_carrier c`;
             ASSUME `(zt:C) IN ring_carrier c`] THEN
    REWRITE_TAC[ASSUME `ring_pow c (y:C) p = x`;
      ASSUME `ring_pow c (ring_pow c zt (p - j0)) p = ring_1(c:C ring)`] THEN
    SIMP_TAC[RING_MUL_RID; ASSUME `(x:C) IN ring_carrier c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c y0 (ring_1 c) =
    ring_mul c (ring_pow c zt (p - j0))
               (ring_sub c y (ring_pow c (zt:C) j0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN
    MP_TAC(ASSUME `ring_mul c (ring_pow c zt (p - j0)) (ring_pow c zt j0) =
                   ring_1(c:C ring)`) THEN
    MP_TAC(ISPECL [`c:C ring`; `zt:C`; `(p:num) - j0`] RING_POW) THEN
    MP_TAC(ISPECL [`c:C ring`; `zt:C`; `j0:num`] RING_POW) THEN
    REWRITE_TAC[ASSUME `(zt:C) IN ring_carrier c`] THEN
    SPEC_TAC(`ring_pow c (zt:C) j0`,`w:C`) THEN
    SPEC_TAC(`ring_pow c (zt:C) (p - j0)`,`u:C`) THEN
    MP_TAC(ASSUME `(y:C) IN ring_carrier c`) THEN
    SPEC_TAC(`y:C`,`v:C`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)(ring_sub c y0 (ring_1 c)) < d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)(ring_1 c) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
     ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real) y0 = &1` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(y0:C) = ring_add c (ring_1 c) (ring_sub c y0 (ring_1 c))`
    SUBST1_TAC THENL
     [MP_TAC(ASSUME `(y0:C) IN ring_carrier c`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(g0:C->real)(ring_1 c)` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
    REWRITE_TAC[ASSUME `nonarchimedean_absolute_value c (g0:C->real)`] THEN
    SIMP_TAC[RING_1; RING_SUB; ASSUME `(y0:C) IN ring_carrier c`] THEN
    REWRITE_TAC[ASSUME `(g0:C->real)(ring_1 c) = &1`] THEN
    MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `d:real` THEN
    REWRITE_TAC[ASSUME `(g0:C->real)(ring_sub c y0 (ring_1 c)) < d`;
                ASSUME `(d:real) < &1`];
    ALL_TAC] THEN
  EXISTS_TAC `y0:C` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `e:C->bool`]
    FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[IN_FIXED_FIELD] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `e:C->bool`; `t:C->C`]
    IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
  ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(t:C->C) IN group_carrier(galois_group
      (padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier c /\ b IN ring_carrier c
          ==> (g0:C->real)(ring_sub c a b) <= max (g0 a) (g0 b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `b:C`] ABSOLUTE_VALUE_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> try fst(dest_const t) = "real_max"
                               with Failure _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_add"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) y0 IN ring_carrier c /\ ring_pow c (t y0) p = x /\
    (g0:C->real)(ring_sub c (t y0) (ring_1 c)) < d`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
             RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(y0:C) IN ring_carrier c`))]) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `ring_sub c ((t:C->C) y0) (ring_1 c) =
                    t(ring_sub c y0 (ring_1 c))` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_1; RING_1];
        TRANS_TAC REAL_LET_TRANS `(g0:C->real)(ring_sub c y0 (ring_1 c))` THEN
        REWRITE_TAC[ASSUME `(g0:C->real)(ring_sub c y0 (ring_1 c)) < d`] THEN
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
          can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                               with Failure _ -> false)) (concl th) &&
          can (find_term ((=) `g0:C->real`)) (concl th))) THEN
        ASM_SIMP_TAC[RING_SUB; RING_1]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)(ring_0 c) = &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y0 = ring_0(c:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(g0:C->real) y0 = &1` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c (y0:C) (ring_inv c y0) = ring_1 c /\
                ring_inv c (y0:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV; FIELD_UNIT; RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `w = ring_mul c ((t:C->C) y0) (ring_inv c y0)` THEN
  SUBGOAL_THEN `(w:C) IN ring_carrier c /\ (t:C->C) y0 = ring_mul c y0 w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul c (y0:C) (ring_inv c y0) = ring_1 c` THEN
    MP_TAC(ASSUME `ring_inv c (y0:C) IN ring_carrier c`) THEN
    MP_TAC(ASSUME `(t:C->C) y0 IN ring_carrier c`) THEN
    MP_TAC(ASSUME `(y0:C) IN ring_carrier c`) THEN
    SPEC_TAC(`ring_inv c (y0:C)`,`u:C`) THEN
    SPEC_TAC(`(t:C->C) y0`,`v:C`) THEN SPEC_TAC(`y0:C`,`a:C`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `v:C`] RING_MUL_RID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (w:C) p = ring_1 c` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_mul c (ring_pow c y0 p) (ring_pow c (w:C) p) =
                  ring_mul c (ring_pow c y0 p) (ring_1 c)`
    MP_TAC THENL
     [SIMP_TAC[GSYM RING_MUL_POW; ASSUME `(y0:C) IN ring_carrier c`;
               ASSUME `(w:C) IN ring_carrier c`] THEN
      REWRITE_TAC[SYM(ASSUME `(t:C->C) y0 = ring_mul c y0 w`)] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_POW];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `ring_pow c (y0:C) p`] THEN
    ASM_SIMP_TAC[RING_POW; RING_1; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_CASES_TAC `w = ring_1(c:C ring)` THENL
   [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)(ring_sub c (ring_1 c) w) = d` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `d:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c ((t:C->C) y0) y0 =
    ring_mul c y0 (ring_neg c (ring_sub c (ring_1 c) w))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `(w:C) IN ring_carrier c`) THEN
    MP_TAC(ASSUME `(y0:C) IN ring_carrier c`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)(ring_sub c ((t:C->C) y0) y0) = d` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_1] THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `ring_sub c (ring_1 c) (w:C)`]
      ABSOLUTE_VALUE_NEG) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; REAL_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
  MATCH_MP_TAC(REAL_ARITH `!x:real. x < d ==> ~(x = d)`) THEN
  SUBGOAL_THEN
   `ring_sub c ((t:C->C) y0) y0 =
    ring_sub c (ring_sub c (t y0) (ring_1 c)) (ring_sub c y0 (ring_1 c))`
  SUBST1_TAC THENL
   [MP_TAC(ASSUME `(t:C->C) y0 IN ring_carrier c`) THEN
    MP_TAC(ASSUME `(y0:C) IN ring_carrier c`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `max ((g0:C->real)(ring_sub c ((t:C->C) y0) (ring_1 c)))
                  (g0(ring_sub c y0 (ring_1 c)))` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term (fun t -> try fst(dest_const t) = "real_max"
                               with Failure _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_sub"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1];
    ASM_REWRITE_TAC[REAL_MAX_LT]]);;

let PADIC_GALOIS_SUBFIELD_UNIT_LOG = prove
 (`!p (c:C ring) h g0 e R m.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g0 /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g0(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        (!x. x IN ring_carrier c
             ==> (g0 x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        (!s x. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               x IN ring_carrier c
               ==> g0(s x) = g0 x) /\
        e IN finite_galois_subfields(padic_number_field p,c) h /\
        (!x. x IN e /\ ~(x = ring_0 c) ==> ?v. g0 x = &p zpow v) /\
        R = subring_generated (subfield_generated c e)
              {x | x IN e /\ g0 x <= &1} /\
        m = {x | x IN e /\ g0 x < &1}
        ==> ?lam. (!w. w IN e /\ g0 w = &1
                       ==> lam w IN ring_carrier(quotient_ring R m)) /\
                  (!u v. u IN e /\ g0 u = &1 /\ v IN e /\ g0 v = &1
                         ==> lam(ring_mul c u v) =
                             ring_add (quotient_ring R m) (lam u) (lam v)) /\
                  (!w. w IN e /\ g0 w = &1
                       ==> lam(ring_pow c w p) = ring_0(quotient_ring R m)) /\
                  (!f w. f IN group_carrier
                              (galois_group(padic_number_field p,c) h) /\
                         (!z n. z IN ring_carrier c /\ ~(p divides n) /\
                                ring_pow c z n = ring_1 c
                                ==> f z = ring_pow c z p) /\
                         w IN e /\ g0 w = &1
                         ==> lam(f w) = ring_pow (quotient_ring R m)
                           (lam w) p) /\
                  (!w. w IN e /\ g0 w = &1 /\
                       lam w = ring_0(quotient_ring R m)
                       ==> ?b. b IN e /\ ring_pow c b p = w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let n = length ths in
    MAP_EVERY ASSUME_TAC (fst(chop_list (n - 2) ths)) THEN
    LABEL_TAC "Rdef" (SYM(el (n - 2) ths)) THEN
    LABEL_TAC "mdef" (SYM(el (n - 1) ths))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `e:C->bool`]
    PADIC_GALOIS_SUBFIELD_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ASSUME `subring_generated (subfield_generated c e)
                {x | x IN e /\ (g0:C->real) x <= &1} = R`;
              ASSUME `{x | x IN e /\ (g0:C->real) x < &1} = m`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
              [IN_FINITE_GALOIS_SUBFIELDS] o
    check (fun th -> can (find_term (fun t -> try fst(dest_const t) =
      "finite_galois_subfields" with Failure _ -> false)) (concl th))) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_char(c:C ring) = 0 /\
    ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `field_extension(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`
    MP_TAC THENL
     [UNDISCH_TAC `algebraic_extension(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
      SIMP_TAC[algebraic_extension];
      ALL_TAC] THEN
    REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [NONARCHIMEDEAN_ABSOLUTE_VALUE] o check (fun th ->
      concl th = `nonarchimedean_absolute_value c (g0:C->real)`)) THEN
  SUBGOAL_THEN `(e:C->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated c (e:C->bool)) /\
    nonarchimedean_absolute_value (subfield_generated c e) (g0:C->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    UNDISCH_TAC `nonarchimedean_absolute_value c (g0:C->real)` THEN
    REWRITE_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE] THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED;
                ASSUME `ring_carrier(subfield_generated c
                                     (e:C->bool)) = e`] THEN
    MP_TAC(ASSUME `(e:C->bool) SUBSET ring_carrier c`) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier R = {x | x IN e /\ (g0:C->real) x <= &1} /\
    ring_sub R = ring_sub (c:C ring) /\ ring_mul R = ring_mul c /\
    ring_add R = ring_add c /\ ring_pow R = ring_pow c /\
    ring_1 R = ring_1 c /\ ring_0 R = ring_0 c /\
    ring_of_num R = ring_of_num c`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "Rdef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                RING_OF_NUM_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                RING_OF_NUM_SUBFIELD_GENERATED; CONJUNCT2
                  SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    MP_TAC(ISPECL [`subfield_generated c (e:C->bool)`; `g0:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal R (m:C->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` PADIC_DEDEKIND_VALUATION_P) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num c p IN e /\ (g0:C->real)(ring_of_num c p) = inv(&p)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num c p =
      (h:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_of_num (padic_number_field p) p)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_MINUS1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(&p) /\ inv(&p) < &1 /\ &1 < (&p:real)`
    STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num c p = ring_0(c:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(g0:C->real)(ring_of_num c p) = inv(&p)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g0:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_0]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv c (ring_of_num c p) IN e /\
    ring_mul c (ring_of_num c p) (ring_inv c (ring_of_num c p)) =
    ring_1(c:C ring) /\
    (g0:C->real)(ring_inv c (ring_of_num c p)) = &p`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MUL_RINV THEN ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM];
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(g0:C->real)(ring_1 c) =
        g0(ring_of_num c p) * g0(ring_inv c (ring_of_num c p))`
      MP_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
         [SYM(ASSUME `ring_mul c (ring_of_num c p)
                        (ring_inv c (ring_of_num c p)) =
                          ring_1(c:C ring)`)] THEN
        MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                  ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`) THEN
        SIMP_TAC[RING_OF_NUM; RING_INV];
        ALL_TAC] THEN
      REWRITE_TAC[ASSUME `(g0:C->real)(ring_of_num c p) = inv(&p)`] THEN
      SUBGOAL_THEN `(g0:C->real)(ring_1 c) = &1` SUBST1_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
         ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      DISCH_TAC THEN MATCH_MP_TAC(REAL_FIELD
       `!a x:real. ~(a = &0) /\ &1 = inv a * x ==> x = a`) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Q = CARD(ring_carrier(quotient_ring R (m:C->bool))) - 1` THEN
  SUBGOAL_THEN `~(p divides Q) /\ ~(Q = 0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_ring R (m:C->bool)`
           FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "Q" THEN
    REWRITE_TAC[ASSUME `CARD(ring_carrier(quotient_ring R (m:C->bool))) =
                        p EXP f`] THEN
    SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `p EXP 1 <= p EXP f` MP_TAC THENL
     [REWRITE_TAC[LE_EXP] THEN
      MAP_EVERY UNDISCH_TAC [`2 <= p`; `~(f = 0)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MAP_EVERY UNDISCH_TAC [`2 <= p`; `p <= p EXP f`] THEN ARITH_TAC] THEN
    REWRITE_TAC[DIVIDES_SUB_1; DE_MORGAN_THM; EXP_EQ_0] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(p:num) divides p EXP f` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [ASM_SMT_TAC[CONG_DIVIDES]; ALL_TAC] THEN
    REWRITE_TAC[DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN e /\ (g0:C->real) x < &1 ==> g0 x <= inv(&p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x = ring_0(c:C ring)` THENL
     [SUBGOAL_THEN `(g0:C->real)(ring_0 c) = &0` (fun th ->
        ASM_REWRITE_TAC[th]) THENL [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> try fst(dest_const t) = "real_zpow"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `e:C->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v:int` ASSUME_TAC) THEN
    UNDISCH_TAC `(g0:C->real) x < &1` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM REAL_ZPOW_MINUS1] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[INT_ARITH `v <= --(&1):int <=> v < &0`] THEN
    REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `&p zpow v < &1` THEN REWRITE_TAC[REAL_NOT_LT] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM(SPEC `&p:real` REAL_ZPOW_0)] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN e /\ (g0:C->real) w = &1
        ==> g0(ring_sub c (ring_pow c w Q) (ring_1 c)) < &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:C) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset R m (w:C) IN
      group_carrier(unit_group(quotient_ring R m))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT_GROUP; IN_DIFF; IN_SING] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:C ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
        ASM_SIMP_TAC[QUOTIENT_RING] THEN
        MP_TAC(ISPECL [`R:C ring`; `m:C->bool`; `w:C`; `ring_0 R:C`]
          RING_COSET_EQ) THEN
        ASM_SIMP_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[RING_SUB_RZERO] THEN
        USE_THEN "mdef" (SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(quotient_ring R (m:C->bool))`;
                   `ring_coset R m (w:C)`] GROUP_POW_GROUP_ORDER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_UNIT_GROUP; FINITE_DIFF];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(group_carrier(unit_group(quotient_ring R (m:C->bool)))) = Q`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT_GROUP] THEN
      REWRITE_TAC[SET_RULE `!s a:C->bool. s DIFF {a} = s DELETE a`] THEN
      ASM_SIMP_TAC[CARD_DELETE] THEN REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW (MATCH_MP RING_HOMOMORPHISM_RING_COSET
      (ASSUME `ring_ideal R (m:C->bool)`))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(w:C) IN ring_carrier R`))]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING] THEN
    MP_TAC(ISPECL [`R:C ring`; `m:C->bool`; `ring_pow R (w:C) Q`;
                   `ring_1 R:C`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_POW; RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "mdef" (SUBST1_TAC o SYM) THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\ x IN e
          ==> (f:C->C) x IN e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `e:C->bool`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[galois_extension] THEN
        ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                     SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
        ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:C->C` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = \w:C. ring_mul c (ring_sub c (ring_pow c w Q) (ring_1 c))
                        (ring_inv c (ring_of_num c p))` THEN
  SUBGOAL_THEN
   `!w. w IN e /\ (g0:C->real) w = &1
        ==> ring_sub c (ring_pow c w Q) (ring_1 c) IN e /\
            (D:C->C) w IN e /\ g0(D w) <= &1 /\
            g0(ring_sub c (ring_pow c w Q) (ring_1 c)) <= inv(&p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C` THEN STRIP_TAC THEN EXPAND_TAC "D" THEN
    SUBGOAL_THEN `ring_sub c (ring_pow c w Q) (ring_1 c) IN (e:C->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBFIELD_POW THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBFIELD_1 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g0:C->real)(ring_sub c (ring_pow c w Q) (ring_1 c)) <= inv(&p)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> try fst(dest_const t) = "real_inv"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(g0:C->real)(ring_mul c (ring_sub c (ring_pow c w Q) (ring_1 c))
                              (ring_inv c (ring_of_num c p))) =
      g0(ring_sub c (ring_pow c w Q) (ring_1 c)) * &p`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(g0:C->real)(ring_sub c (ring_pow c w Q) (ring_1 c)) *
                  g0(ring_inv c (ring_of_num c p))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&p) * &p` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_MUL_LINV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(R,quotient_ring R m) (ring_coset R (m:C->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier R /\ y IN ring_carrier R
          ==> (ring_coset R (m:C->bool) x = ring_coset R m y <=>
               ring_sub c x y IN e /\ (g0:C->real)(ring_sub c x y) < &1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:C ring`; `m:C->bool`; `x:C`; `y:C`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "mdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `\w:C. ring_coset R (m:C->bool) ((D:C->C) w)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. w IN e /\ (g0:C->real) w = &1 ==> (D:C->C) w IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN e /\ (g0:C->real) w = &1
        ==> ring_coset R (m:C->bool) ((D:C->C) w) IN
            ring_carrier(quotient_ring R m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:C ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN e /\ (g0:C->real) u = &1 /\ v IN e /\ g0 v = &1
          ==> ring_coset R (m:C->bool) ((D:C->C)(ring_mul c u v)) =
              ring_add (quotient_ring R m) (ring_coset R m (D u))
                                           (ring_coset R m (D v))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:C`; `v:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul c u v IN e /\ (g0:C->real)(ring_mul c u v) = &1 /\
      (u:C) IN ring_carrier c /\ (v:C) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
      CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(g0:C->real) u * g0 v` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`) THEN
        ASM SET_TAC[];
        ASM_REWRITE_TAC[REAL_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(D:C->C) u IN ring_carrier R /\ D v IN ring_carrier R /\
      D(ring_mul c u v) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
      `ring_homomorphism(R,quotient_ring R m) (ring_coset R (m:C->bool))`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
      (ASSUME `(D:C->C) u IN ring_carrier R`)
      (ASSUME `(D:C->C) v IN ring_carrier R`)))]) THEN
    MP_TAC(ISPECL [`R:C ring`; `(D:C->C) u`; `(D:C->C) v`] RING_ADD) THEN
    REWRITE_TAC[ASSUME `(D:C->C) u IN ring_carrier R`;
                ASSUME `(D:C->C) v IN ring_carrier R`] THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(D:C->C)(ring_mul c u v) IN ring_carrier R`)
      (ASSUME `ring_add R ((D:C->C) u) (D v) IN ring_carrier R`))]) o check
      (fun th -> is_forall(concl th) &&
       length(fst(strip_forall(concl th))) = 2 &&
                 can (find_term (fun t -> try fst(dest_const t) = "ring_coset"
                                          with Failure _ -> false))
                                            (concl th))) THEN
    REWRITE_TAC[ASSUME `ring_add R = ring_add (c:C ring)`] THEN
    SUBGOAL_THEN
     `ring_sub c ((D:C->C)(ring_mul c u v)) (ring_add c (D u) (D v)) =
      ring_mul c (ring_sub c (ring_pow c u Q) (ring_1 c)) (D v)`
    SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN REWRITE_TAC[] THEN
      SIMP_TAC[RING_MUL_POW; ASSUME `(u:C) IN ring_carrier c`;
               ASSUME `(v:C) IN ring_carrier c`] THEN
      MP_TAC(ISPECL [`c:C ring`; `ring_of_num c p:C`] RING_INV) THEN
      REWRITE_TAC[RING_OF_NUM] THEN
      MP_TAC(ISPECL [`c:C ring`; `u:C`; `Q:num`] RING_POW) THEN
      MP_TAC(ISPECL [`c:C ring`; `v:C`; `Q:num`] RING_POW) THEN
      REWRITE_TAC[ASSUME `(u:C) IN ring_carrier c`;
                  ASSUME `(v:C) IN ring_carrier c`] THEN
      SPEC_TAC(`ring_inv c (ring_of_num c p):C`,`i:C`) THEN
      SPEC_TAC(`ring_pow c (u:C) Q`,`a:C`) THEN
      SPEC_TAC(`ring_pow c (v:C) Q`,`b:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    MP_TAC(MP (SPEC `u:C` (ASSUME `!w. w IN e /\ (g0:C->real) w = &1
          ==> ring_sub c (ring_pow c w Q) (ring_1 c) IN e /\
              (D:C->C) w IN e /\ g0(D w) <= &1 /\
              g0(ring_sub c (ring_pow c w Q) (ring_1 c)) <= inv(&p)`))
       (CONJ (ASSUME `(u:C) IN e`) (ASSUME `(g0:C->real) u = &1`))) THEN
    MP_TAC(MP (SPEC `v:C` (ASSUME `!w. w IN e /\ (g0:C->real) w = &1
          ==> ring_sub c (ring_pow c w Q) (ring_1 c) IN e /\
              (D:C->C) w IN e /\ g0(D w) <= &1 /\
              g0(ring_sub c (ring_pow c w Q) (ring_1 c)) <= inv(&p)`))
       (CONJ (ASSUME `(v:C) IN e`) (ASSUME `(g0:C->real) v = &1`))) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&p) * &1` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `(g0:C->real)(ring_mul c (ring_sub c (ring_pow c u Q) (ring_1 c)) (D v)) =
      g0(ring_sub c (ring_pow c u Q) (ring_1 c)) * g0((D:C->C) v)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                  ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w. w IN e /\ (g0:C->real) w = &1
          ==> ring_pow c w n IN e /\ g0(ring_pow c w n) = &1 /\
              ring_coset R (m:C->bool) ((D:C->C)(ring_pow c w n)) =
              ring_mul (quotient_ring R m) (ring_of_num (quotient_ring R m) n)
                       (ring_coset R m (D w))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `w:C` THEN STRIP_TAC THENL
     [REWRITE_TAC[ring_pow; RING_OF_NUM_0] THEN
      SUBGOAL_THEN `ring_1 c IN (e:C->bool)` ASSUME_TAC THENL
       [MATCH_MP_TAC IN_SUBFIELD_1 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(g0:C->real)(ring_1 c) = &1` ASSUME_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
         ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      SUBGOAL_THEN `(D:C->C)(ring_1 c) = ring_0 c` SUBST1_TAC THENL
       [EXPAND_TAC "D" THEN REWRITE_TAC[RING_POW_ONE] THEN
        SIMP_TAC[RING_SUB_REFL; RING_1] THEN
        MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_INV THEN
        REWRITE_TAC[RING_OF_NUM];
        ALL_TAC] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
        `ring_homomorphism(R,quotient_ring R m)
         (ring_coset R (m:C->bool))`)) THEN
      REWRITE_TAC[ASSUME `ring_0 R = ring_0 (c:C ring)`] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MP (SPEC `w:C` th)
      (CONJ (ASSUME `(w:C) IN e`) (ASSUME `(g0:C->real) w = &1`)))) THEN
    STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT2 ring_pow; CONJUNCT2 ring_of_num] THEN
    SUBGOAL_THEN `(w:C) IN ring_carrier c /\ ring_pow c w n IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul c w (ring_pow c w n) IN e /\
      (g0:C->real)(ring_mul c w (ring_pow c w n)) = &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(g0:C->real) w * g0(ring_pow c w n)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[REAL_MUL_LID]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_coset R (m:C->bool) ((D:C->C)(ring_mul c w (ring_pow c w n))) =
      ring_add (quotient_ring R m) (ring_coset R m (D w))
                                   (ring_coset R m (D(ring_pow c w n)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r x a:A. x IN ring_carrier r /\ a IN ring_carrier r
                ==> ring_add r x (ring_mul r a x) =
                    ring_mul r (ring_add r a (ring_1 r)) x`) THEN
    REWRITE_TAC[RING_OF_NUM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:C` THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MP (SPECL [`p:num`; `w:C`] th)
      (CONJ (ASSUME `(w:C) IN e`) (ASSUME `(g0:C->real) w = &1`)))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_of_num (quotient_ring R (m:C->bool)) p = ring_0(quotient_ring R m)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:C->C`; `w:C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(c,c) (f:C->C) /\
      (!y. y IN ring_carrier c ==> f y IN ring_carrier c)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `(f:C->C) IN group_carrier(galois_group
        (padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))`) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(D:C->C)(f w) = f(D w)` SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN REWRITE_TAC[] THEN
      MP_TAC(ASSUME `ring_homomorphism(c,c) (f:C->C)`) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_POW th;
        MATCH_MP RING_HOMOMORPHISM_1 th;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
        MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ (ASSUME `field(c:C ring)`) th);
        RING_POW; RING_SUB; RING_INV; RING_OF_NUM; RING_1]);
      ALL_TAC] THEN
    SUBGOAL_THEN `(D:C->C) w IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(D:C->C) w IN e /\ (g0:C->real)(D w) <= &1 /\ D w IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(D:C->C) w IN ring_carrier R` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:C->C)((D:C->C) w) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `(g0:C->real)((f:C->C)((D:C->C) w)) = g0(D w)`
        SUBST1_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
      `ring_homomorphism(R,quotient_ring R m) (ring_coset R (m:C->bool))`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(D:C->C) w IN ring_carrier R`))]) THEN
    SUBGOAL_THEN `ring_pow R ((D:C->C) w) p IN ring_carrier R` MP_TAC THENL
     [MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `ring_pow R = ring_pow (c:C ring)`] THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(f:C->C)((D:C->C) w) IN ring_carrier R`)
      (ASSUME `ring_pow c ((D:C->C) w) p IN ring_carrier R`))]) o check
      (fun th -> is_forall(concl th) &&
       length(fst(strip_forall(concl th))) = 2 &&
                 can (find_term (fun t -> try fst(dest_const t) = "ring_coset"
                                          with Failure _ -> false))
                                            (concl th))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_SUB THEN ASM_SIMP_TAC[IN_SUBFIELD_POW] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `g0:C->real`; `f:C->C`; `(D:C->C) w`]
        PADIC_FROBENIUS_LIFT_RESIDUE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((w:C) = ring_0 c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(MP (SPEC `ring_0 c:C` (ASSUME `!x. x IN ring_carrier c
        ==> &0 <= (g0:C->real) x /\ (g0 x = &0 <=> x = ring_0 c)`))
        (ISPEC `c:C ring` RING_0)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:C->C) w IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:C->C) w IN e /\ D w IN ring_carrier c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(D:C->C) w IN ring_carrier R` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)((D:C->C) w) <= inv(&p)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
      `ring_homomorphism(R,quotient_ring R m) (ring_coset R (m:C->bool))`)) THEN
    REWRITE_TAC[ASSUME `ring_0 R = ring_0 (c:C ring)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_coset R (m:C->bool) ((D:C->C) w) = ring_coset R m (ring_0 c)`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_0 c IN ring_carrier (R:C ring)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `ring_0 R = ring_0 (c:C ring)`); RING_0];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(D:C->C) w IN ring_carrier R`)
      (ASSUME `ring_0 c IN ring_carrier (R:C ring)`))]) o check
      (fun th -> is_forall(concl th) &&
       length(fst(strip_forall(concl th))) = 2 &&
                 can (find_term (fun t -> try fst(dest_const t) = "ring_coset"
                                          with Failure _ -> false))
                                            (concl th))) THEN
    SIMP_TAC[RING_SUB_RZERO; ASSUME `(D:C->C) w IN ring_carrier c`] THEN
    STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g0:C->real)(ring_sub c (ring_pow c w Q) (ring_1 c)) <= inv(&p) pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub c (ring_pow c w Q) (ring_1 c) =
      ring_mul c (ring_of_num c p) ((D:C->C) w)`
    SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN REWRITE_TAC[] THEN
      MP_TAC(ASSUME `ring_mul c (ring_of_num c p)
                     (ring_inv c (ring_of_num c p)) =
                     ring_1 (c:C ring)`) THEN
      MP_TAC(MP (ISPECL [`c:C ring`; `ring_of_num c p:C`] RING_INV)
                (ISPECL [`c:C ring`; `p:num`] RING_OF_NUM)) THEN
      MP_TAC(ISPECL [`c:C ring`; `p:num`] RING_OF_NUM) THEN
      MP_TAC(MP (ISPECL [`c:C ring`; `w:C`; `Q:num`] RING_POW)
                (ASSUME `(w:C) IN ring_carrier c`)) THEN
      SPEC_TAC(`ring_inv c (ring_of_num c p):C`,`i:C`) THEN
      SPEC_TAC(`ring_of_num c p:C`,`q:C`) THEN
      SPEC_TAC(`ring_pow c (w:C) Q`,`a:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g0:C->real)(ring_mul c (ring_of_num c p) ((D:C->C) w)) =
      g0(ring_of_num c p) * g0(D w)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`) THEN
      ASM_REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `e:C->bool`; `ring_pow c (w:C) Q`]
    PADIC_PTH_ROOT_NEAR_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[IN_SUBFIELD_POW]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?s t. Q * s = 1 + t * p` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`Q:num`; `1`; `p:num`] CONG_SOLVE) THEN ANTS_TAC THENL
     [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN EXISTS_TAC `s:num` THEN
    UNDISCH_TAC `(Q * s == 1) (mod p)` THEN REWRITE_TAC[CONG_TO_1] THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul c (ring_pow c b s) (ring_pow c (ring_inv c w) t):C` THEN
  SUBGOAL_THEN `(b:C) IN ring_carrier c /\ ring_inv c w IN e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM SET_TAC[]; MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_POW];
    ALL_TAC] THEN
  SIMP_TAC[RING_MUL_POW; RING_POW; RING_INV; ASSUME `(b:C) IN ring_carrier c`;
           ASSUME `(w:C) IN ring_carrier c`] THEN
  SUBGOAL_THEN
   `ring_pow c (ring_pow c (b:C) s) p =
    ring_mul c w (ring_pow c (ring_pow c w t) p)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_pow c (ring_pow c (b:C) p) s` THEN CONJ_TAC THENL
     [SIMP_TAC[RING_POW_POW; ASSUME `(b:C) IN ring_carrier c`] THEN
      AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_POW_POW; ASSUME `(w:C) IN ring_carrier c`] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_POW_ADD; RING_POW_1; ASSUME `(w:C) IN ring_carrier c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_pow c (ring_pow c (w:C) t) p)
               (ring_pow c (ring_pow c (ring_inv c w) t) p) = ring_1 c`
  MP_TAC THENL
   [SIMP_TAC[GSYM RING_MUL_POW; RING_POW; RING_INV;
             ASSUME `(w:C) IN ring_carrier c`] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_pow c (ring_pow c (w:C) t) p`;
                 `ring_pow c (ring_pow c (ring_inv c (w:C)) t) p`; `w:C`]
   (RING_RULE `!r x y w:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                w IN ring_carrier r
                ==> ring_mul r x y = ring_1 r
                    ==> ring_mul r (ring_mul r w x) y = w`)) THEN
  ASM_SIMP_TAC[RING_POW; RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* Unit Kummer elements. An integer function on k that is additive mod n and *)
(* invariant under multiplication by some xi <> 1 is 0 mod n                 *)
(* (FIELD_ADDITIVE_CONG_INVARIANT_ZERO), and every power of p is a value of  *)
(* a nonzero element of e (ABSOLUTE_VALUE_ZPOW_ELEMENT). The valuations of   *)
(* the alpha^p are additive and xi-invariant mod p, so the Kummer elements   *)
(* can be chosen with g0(alpha^p) = 1 (PADIC_TWISTED_KUMMER_UNIT_ELEMENTS).  *)
(* ------------------------------------------------------------------------- *)

let FIELD_ADDITIVE_CONG_INVARIANT_ZERO = prove
 (`!(k:K ring) (v:K->int) xc n.
        field k /\ xc IN ring_carrier k /\ ~(xc = ring_1 k) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> (v(ring_add k x y) == v x + v y) (mod n)) /\
        (!x. x IN ring_carrier k ==> (v(ring_mul k xc x) == v x) (mod n))
        ==> !x. x IN ring_carrier k ==> (v x == &0) (mod n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  ABBREV_TAC
   `z = ring_mul k (ring_inv k (ring_sub k xc (ring_1 k))) (x:K)` THEN
  SUBGOAL_THEN
   `(z:K) IN ring_carrier k /\ ring_mul k xc z = ring_add k x z`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k xc (ring_1 k))
                 (ring_inv k (ring_sub k xc (ring_1 k))) = ring_1 (k:K ring)`
    MP_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
      ALL_TAC] THEN
    MP_TAC(MP (ISPECL [`k:K ring`; `ring_sub k xc (ring_1 k):K`] RING_INV)
              (MP (ISPECL [`k:K ring`; `xc:K`; `ring_1 k:K`] RING_SUB)
                  (CONJ (ASSUME `(xc:K) IN ring_carrier k`)
                        (ISPEC `k:K ring` RING_1)))) THEN
    MP_TAC(ASSUME `(x:K) IN ring_carrier k`) THEN
    MP_TAC(ASSUME `(xc:K) IN ring_carrier k`) THEN
    SPEC_TAC(`ring_inv k (ring_sub k xc (ring_1 k)):K`,`i:K`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; RING_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:K` o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 1)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:K`; `z:K`]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE);;

let ABSOLUTE_VALUE_ZPOW_ELEMENT = prove
 (`!(c:C ring) g e x q.
        field c /\ absolute_value c g /\ e subfield_of c /\ x IN e /\
        g x = inv q /\ &0 < q
        ==> !z. ?b. b IN e /\ ~(b = ring_0 c) /\ g b = q zpow z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  SUBGOAL_THEN `~(x:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(MP (SPEC `x:C` (ASSUME `!x. x IN ring_carrier c
        ==> &0 <= (g:C->real) x /\ (g x = &0 <=> x = ring_0 c)`))
      (ASSUME `(x:C) IN ring_carrier c`)) THEN
    ASM_REWRITE_TAC[REAL_INV_EQ_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv c (x:C) IN e /\ (g:C->real)(ring_inv c x) = q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `x:C`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `g:C->real`) THEN
    ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN
    UNDISCH_TAC `&0 < (q:real)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_INT_CASES; REAL_ZPOW_POW] THEN CONJ_TAC THEN
  X_GEN_TAC `n:num` THENL
   [EXISTS_TAC `ring_pow c (ring_inv c x) n:C`;
    EXISTS_TAC `ring_pow c (x:C) n`] THEN
  ASM_SIMP_TAC[IN_SUBFIELD_POW; ABSOLUTE_VALUE_POW; RING_INV;
               FIELD_NONTRIVIAL] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_INV] THEN
  REWRITE_TAC[REAL_POW_INV] THEN
  MP_TAC(ISPECL [`c:C ring`; `x:C`] FIELD_INV_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let PADIC_TWISTED_KUMMER_UNIT_ELEMENTS = prove
 (`!p (c:C ring) h g0 e (k:K ring) psc rho r fr.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g0 /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g0(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        (!s x. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               x IN ring_carrier c
               ==> g0(s x) = g0 x) /\
        e IN finite_galois_subfields(padic_number_field p,c) h /\
        (!x. x IN e /\ ~(x = ring_0 c) ==> ?v. g0 x = &p zpow v) /\
        field k /\ ring_char k = p /\
        (!x. x IN ring_carrier k
             ==> psc x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psc(ring_add k x y) = ring_mul c (psc x) (psc y)) /\
        (!n x. x IN ring_carrier k
               ==> psc(ring_mul k (ring_of_num k n) x) = ring_pow c
                 (psc x) n) /\
        group_homomorphism
         (galois_group(padic_number_field p,c) h,unit_group k) rho /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h)
             ==> r t IN ring_carrier k) /\
        (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               t IN group_carrier(galois_group(padic_number_field p,c) h)
               ==> r(group_mul (galois_group(padic_number_field p,c) h) s t) =
                   ring_add k (r s) (ring_mul k (rho s) (r t))) /\
        (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
             ==> rho t = ring_of_int k (cyclotomic_character c p t)) /\
        continuous_map (krull_topology(padic_number_field p,c) h,
                        discrete_topology(ring_carrier k)) r /\
        fr IN group_carrier(galois_group(padic_number_field p,c) h) /\
        ~(ring_mul k (rho fr)
           (ring_inv k (ring_of_int k (cyclotomic_character c p fr))) =
          ring_1 k)
        ==> !a. a IN ring_carrier k
                ==> ?alpha.
                      alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
                      ring_pow c alpha p IN e /\
                      g0(ring_pow c alpha p) = &1 /\
                      !t. t IN group_carrier
                                (galois_group(subfield_generated c e,c) I)
                          ==> t alpha =
                              ring_mul c (psc(ring_mul k a (r t))) alpha`,
  let zpow_inj_lemma = prove
   (`!x m n. &1 < x ==> (x zpow m = x zpow n <=> m = n)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    MP_TAC(SPECL [`m:int`; `n:int`] INT_LT_TOTAL) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_ZPOW_MONO_LT o CONJ
     (ASSUME `&1 < (x:real)`)) THEN
    REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `e:C->bool`; `k:K ring`; `psc:K->C`; `rho:(C->C)->K`;
                 `r:(C->C)->K`; `fr:C->C`] PADIC_TWISTED_KUMMER_ELEMENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `A:K->C`) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num c p =
    (h:((num->int->bool)#(num->int->bool)->bool)->C)
      (ring_of_num (padic_number_field p) p)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)(ring_of_num c p) = inv(&p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_DEDEKIND_VALUATION_P) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ZPOW_MINUS1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num c p IN (e:C->bool)` ASSUME_TAC THENL
   [ONCE_ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`padic_number_field p`; `p:num`] RING_OF_NUM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subfield_generated c e) = (e:C->bool) /\
                e SUBSET ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
    group_carrier(galois_group(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
        ==> ring_homomorphism(c,c) (t:C->C) /\ (!x. x IN e ==> t x = x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> ring_pow c ((A:K->C) a) p IN e /\
            ~(ring_pow c (A a) p = ring_0 c) /\
            A a IN ring_carrier c /\ ~(A a = ring_0 c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
      SPEC `a:K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `A:K->C`)) (concl th))) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_pow"
                                 with Failure _ -> false)) (concl th))) THEN
      EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v:K->int. !a. a IN ring_carrier k
                   ==> (g0:C->real)(ring_pow c ((A:K->C) a) p) = &p zpow (v a)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "real_zpow"
                               with Failure _ -> false)) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (&p:real) /\ ~((&p:real) = &0)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[REAL_OF_NUM_LT; REAL_OF_NUM_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier k /\ b IN ring_carrier k
          ==> ((v:K->int)(ring_add k a b) == v a + v b) (mod &p)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:K`; `b:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_add k a b IN ring_carrier (k:K ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
      SPEC `a:K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `A:K->C`)) (concl th) &&
        can (find_term ((=) `psc:K->C`)) (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(b:K) IN ring_carrier k`) o
      SPEC `b:K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `A:K->C`)) (concl th) &&
        can (find_term ((=) `psc:K->C`)) (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP
      (ASSUME `ring_add k a b IN ring_carrier (k:K ring)`) o
      SPEC `ring_add k a b:K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `A:K->C`)) (concl th) &&
        can (find_term ((=) `psc:K->C`)) (concl th))) THEN
    SUBGOAL_THEN
     `!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
          ==> t(ring_mul c ((A:K->C) a) (A b)) =
              ring_mul c ((psc:K->C)(ring_mul k (ring_add k a b) (r t)))
                         (ring_mul c (A a) (A b))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul c ((A:K->C)(ring_add k a b))
                 (ring_inv c (ring_mul c (A a) (A b))) IN e`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 3)) THEN
      EXISTS_TAC `ring_add k a b:K` THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ABBREV_TAC
     `l = ring_mul c ((A:K->C)(ring_add k a b))
                     (ring_inv c (ring_mul c (A a) (A b)))` THEN
    SUBGOAL_THEN
     `(l:C) IN ring_carrier c /\ ~(l = ring_0 c) /\
      (A:K->C)(ring_add k a b) = ring_mul c l (ring_mul c (A a) (A b))`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_mul c ((A:K->C) a) (A b) IN ring_carrier c /\
                    ~(ring_mul c ((A:K->C) a) (A b) = ring_0 c)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      EXPAND_TAC "l" THEN
      SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0;
               ASSUME `field(c:C ring)`;
               ASSUME `(A:K->C)(ring_add k a b) IN ring_carrier c`;
               ASSUME `~((A:K->C)(ring_add k a b) = ring_0 c)`;
               ASSUME `ring_mul c ((A:K->C) a) (A b) IN ring_carrier c`;
               ASSUME `~(ring_mul c ((A:K->C) a) (A b) = ring_0 c)`] THEN
      MP_TAC(ISPECL [`c:C ring`; `ring_mul c ((A:K->C) a) (A b)`]
        FIELD_MUL_LINV) THEN
      REWRITE_TAC[ASSUME `field(c:C ring)`;
                  ASSUME `ring_mul c ((A:K->C) a) (A b) IN ring_carrier c`;
                  ASSUME `~(ring_mul c ((A:K->C) a) (A b) = ring_0 c)`] THEN
      MP_TAC(MP (ISPECL [`c:C ring`; `ring_mul c ((A:K->C) a) (A b)`] RING_INV)
        (ASSUME `ring_mul c ((A:K->C) a) (A b) IN ring_carrier c`)) THEN
      MP_TAC(ASSUME `(A:K->C)(ring_add k a b) IN ring_carrier c`) THEN
      MP_TAC(ASSUME `ring_mul c ((A:K->C) a) (A b) IN ring_carrier c`) THEN
      SPEC_TAC(`ring_inv c (ring_mul c ((A:K->C) a) (A b))`,`i:C`) THEN
      SPEC_TAC(`ring_mul c ((A:K->C) a) (A b)`,`y:C`) THEN
      SPEC_TAC(`(A:K->C)(ring_add k a b)`,`x:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `z:int` o C MP
      (CONJ (ASSUME `(l:C) IN e`) (ASSUME `~(l:C = ring_0 c)`)) o
      SPEC `l:C` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "real_zpow"
                               with Failure _ -> false)) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    SUBGOAL_THEN
     `&p zpow ((v:K->int)(ring_add k a b)) = &p zpow (z * &p + v a + v b)`
    MP_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MP (SPEC `ring_add k a b:K` th)
        (ASSUME `ring_add k a b IN ring_carrier (k:K ring)`))]) o check
        (fun th -> is_forall(concl th) &&
           can (find_term ((=) `v:K->int`)) (concl th))) THEN
      REWRITE_TAC[ASSUME `(A:K->C)(ring_add k a b) =
                          ring_mul c l (ring_mul c (A a) (A b))`] THEN
      SIMP_TAC[RING_MUL_POW; RING_MUL; RING_POW;
               ASSUME `(l:C) IN ring_carrier c`;
               ASSUME `(A:K->C) a IN ring_carrier c`;
               ASSUME `(A:K->C) b IN ring_carrier c`] THEN
      SIMP_TAC[ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`;
               RING_POW; RING_MUL;
               ASSUME `(l:C) IN ring_carrier c`;
               ASSUME `(A:K->C) a IN ring_carrier c`;
               ASSUME `(A:K->C) b IN ring_carrier c`] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `a:K` th)
        (ASSUME `(a:K) IN ring_carrier k`); MP (SPEC `b:K` th)
        (ASSUME `(b:K) IN ring_carrier k`)]) o check
        (fun th -> is_forall(concl th) &&
           can (find_term ((=) `v:K->int`)) (concl th))) THEN
      MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `l:C`; `p:num`]
        ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN
      ASM_SIMP_TAC[REAL_ZPOW_ADD] THEN REWRITE_TAC[REAL_MUL_ASSOC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[zpow_inj_lemma] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(C->C)->K) fr IN ring_carrier k /\
    ring_mul k (rho fr)
      (ring_inv k (ring_of_int k (cyclotomic_character c p (fr:C->C)))) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `group_homomorphism
        (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
        (rho:(C->C)->K)`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `fr:C->C` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
      DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> ((v:K->int)
              (ring_mul k (ring_mul k (rho fr)
                (ring_inv k (ring_of_int k
                  (cyclotomic_character c p (fr:C->C))))) a) ==
             v a) (mod &p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    ABBREV_TAC
     `b = ring_mul k (ring_mul k (rho fr)
            (ring_inv k (ring_of_int k
              (cyclotomic_character c p (fr:C->C))))) (a:K)` THEN
    SUBGOAL_THEN `(b:K) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
      SPEC `a:K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `A:K->C`)) (concl th) &&
        can (find_term ((=) `psc:K->C`)) (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(b:K) IN ring_carrier k`) o
      SPEC `b:K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `A:K->C`)) (concl th) &&
        can (find_term ((=) `psc:K->C`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a:K`; `(A:K->C) a`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `fr:C->C`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `gam:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_mul c ((A:K->C) b) (ring_inv c gam) IN e`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 3)) THEN
      EXISTS_TAC `b:K` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `l = ring_mul c ((A:K->C) b) (ring_inv c gam)` THEN
    SUBGOAL_THEN
     `(l:C) IN ring_carrier c /\ ~(l = ring_0 c) /\
      (A:K->C) b = ring_mul c l gam`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN
      SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0;
               ASSUME `field(c:C ring)`;
               ASSUME `(A:K->C) b IN ring_carrier c`;
               ASSUME `~((A:K->C) b = ring_0 c)`;
               ASSUME `(gam:C) IN ring_carrier c`;
               ASSUME `~(gam:C = ring_0 c)`] THEN
      MP_TAC(ISPECL [`c:C ring`; `gam:C`] FIELD_MUL_LINV) THEN
      REWRITE_TAC[ASSUME `field(c:C ring)`;
                  ASSUME `(gam:C) IN ring_carrier c`;
                  ASSUME `~(gam:C = ring_0 c)`] THEN
      MP_TAC(MP (ISPECL [`c:C ring`; `gam:C`] RING_INV)
        (ASSUME `(gam:C) IN ring_carrier c`)) THEN
      MP_TAC(ASSUME `(A:K->C) b IN ring_carrier c`) THEN
      MP_TAC(ASSUME `(gam:C) IN ring_carrier c`) THEN
      SPEC_TAC(`ring_inv c (gam:C)`,`i:C`) THEN
      SPEC_TAC(`gam:C`,`y:C`) THEN
      SPEC_TAC(`(A:K->C) b`,`x:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `z:int` o C MP
      (CONJ (ASSUME `(l:C) IN e`) (ASSUME `~(l:C = ring_0 c)`)) o
      SPEC `l:C` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "real_zpow"
                               with Failure _ -> false)) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    SUBGOAL_THEN `(g0:C->real)(ring_pow c gam p) = &p zpow ((v:K->int) a)`
    ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MP (SPEC `a:K` th)
        (ASSUME `(a:K) IN ring_carrier k`))]) o check
        (fun th -> is_forall(concl th) &&
           can (find_term ((=) `v:K->int`)) (concl th))) THEN
      REWRITE_TAC[GSYM(ASSUME `(fr:C->C)(ring_pow c gam p) =
                               ring_pow c ((A:K->C) a) p`)] THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `g0:C->real`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&p zpow ((v:K->int) b) = &p zpow (z * &p + v a)`
    MP_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MP (SPEC `b:K` th)
        (ASSUME `(b:K) IN ring_carrier k`))]) o check
        (fun th -> is_forall(concl th) &&
           can (find_term ((=) `v:K->int`)) (concl th))) THEN
      REWRITE_TAC[ASSUME `(A:K->C) b = ring_mul c l gam`] THEN
      SIMP_TAC[RING_MUL_POW; ASSUME `(l:C) IN ring_carrier c`;
               ASSUME `(gam:C) IN ring_carrier c`] THEN
      SIMP_TAC[ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`;
               RING_POW; ASSUME `(l:C) IN ring_carrier c`;
               ASSUME `(gam:C) IN ring_carrier c`] THEN
      REWRITE_TAC[ASSUME `(g0:C->real)(ring_pow c gam p) =
                          &p zpow ((v:K->int) a)`] THEN
      MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `l:C`; `p:num`]
        ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN
      ASM_SIMP_TAC[REAL_ZPOW_ADD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[zpow_inj_lemma] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->int`;
                 `ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                   (ring_inv k (ring_of_int k
                     (cyclotomic_character c p (fr:C->C))))`; `&p:int`]
    FIELD_ADDITIVE_CONG_INVARIANT_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
    SPEC `a:K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `A:K->C`)) (concl th) &&
      can (find_term ((=) `psc:K->C`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
    SPEC `a:K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `A:K->C`)) (concl th) &&
      not(can (find_term ((=) `psc:K->C`)) (concl th)) &&
      not(can (find_term ((=) `v:K->int`)) (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
    SPEC `a:K` o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `v:K->int`)) (concl th) &&
      can (find_term ((=) `&0:int`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "=="
                               with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[int_congruent; INT_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `e:C->bool`; `ring_of_num c p:C`;
                 `&p:real`] ABSOLUTE_VALUE_ZPOW_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wb:C` STRIP_ASSUME_TAC o SPEC `--m:int`) THEN
  SUBGOAL_THEN `(wb:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul c ((A:K->C) a) wb` THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_MUL_POW] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_POW];
    SIMP_TAC[ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`;
             RING_POW; ASSUME `(wb:C) IN ring_carrier c`;
             ASSUME `(A:K->C) a IN ring_carrier c`] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `a:K` th)
      (ASSUME `(a:K) IN ring_carrier k`)]) o check
      (fun th -> is_forall(concl th) &&
         can (find_term ((=) `v:K->int`)) (concl th) &&
         can (find_term ((=) `g0:C->real`)) (concl th))) THEN
    MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `wb:C`; `p:num`]
      ABSOLUTE_VALUE_POW) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN
    ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN
    REWRITE_TAC[INT_ARITH `&p * m + --m * &p:int = &0`; REAL_ZPOW_0];
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
      `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
      SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                               with Failure _ -> false)) (concl th))) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(A:K->C) a IN ring_carrier c`)
      (ASSUME `(wb:C) IN ring_carrier c`))]) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k a ((r:(C->C)->K) t) IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r u x y:A. u IN ring_carrier r /\ x IN ring_carrier r /\
                  y IN ring_carrier r
                  ==> ring_mul r (ring_mul r u x) y =
                      ring_mul r u (ring_mul r x y)`) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The count. A map on the continuous cocycles into a finite set that        *)
(* identifies exactly the cocycles differing by principal ones bounds |H^1|  *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1_CARD_LE, from                              *)
(* ISOMORPHIC_QUOTIENT_MODULE_BIJ). cmap r = (a |-> lam(alpha_a^p)) is an    *)
(* additive map with cmap r (xi a)^p = cmap r a, and cmap r = cmap r'        *)
(* exactly when r - r' = (rho - 1) b, by the unit logarithm,                 *)
(* TWISTED_KUMMER_COBOUNDARY_PRINCIPAL and                                   *)
(* TWISTED_COCYCLE_RESTRICTION_PRINCIPAL (PADIC_TWISTED_KUMMER_CLASS_MAP).   *)
(* With FROBENIUS_TWISTED_ADDITIVE_CARD_LE, |H^1| <= |k|, so H^1 is finite   *)
(* of dimension at most 1 (PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1).      *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_1_CARD_LE = prove
 (`!(k:K ring) G (top:E topology) (M:X group#(K->X->X)) act
    (cmap:(E->X)->W) t.
        profinite_group G top /\ discrete_group_module k G top M act /\
        FINITE t /\
        (!f. f IN continuous_crossed_homomorphisms G top M act
             ==> cmap f IN t) /\
        (!f f'. f IN continuous_crossed_homomorphisms G top M act /\
                f' IN continuous_crossed_homomorphisms G top M act
                ==> (cmap f = cmap f' <=>
                     group_div (product_group (group_carrier G) (\g. FST M))
                               f f' IN
                     principal_crossed_homomorphisms G M act))
        ==> FINITE(group_carrier
                    (FST(group_continuous_cohomology G top M act 1))) /\
            CARD(group_carrier
                  (FST(group_continuous_cohomology G top M act 1))) <=
            CARD t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:E group`; `top:E topology`;
                 `M:X group#(K->X->X)`; `act:E->X->X`]
                GROUP_CONTINUOUS_COHOMOLOGY_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
    [`cmap:(E->X)->W`;
     `IMAGE (cmap:(E->X)->W)
            (continuous_crossed_homomorphisms G top (M:X group#(K->X->X))
             (act:E->X->X))`] o
    MATCH_MP ISOMORPHIC_QUOTIENT_MODULE_BIJ) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `G:E group`; `top:E topology`;
                   `M:X group#(K->X->X)`; `act:E->X->X`]
                  PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS) THEN
    MP_TAC(ISPECL [`k:K ring`; `G:E group`; `top:E topology`;
                   `M:X group#(K->X->X)`; `act:E->X->X`]
                  SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
    MP_TAC(ISPECL [`k:K ring`; `G:E group`;
                   `M:X group#(K->X->X)`; `act:E->X->X`]
                  SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS) THEN
    MP_TAC(ISPECL [`k:K ring`; `G:E group`;
                   `M:X group#(K->X->X)`; `act:E->X->X`]
                  GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[product_module; FST] THEN
    REPEAT DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP)) THEN
    ASM_REWRITE_TAC[ABELIAN_PRODUCT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(((num->E)->X)->bool)->W` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `IMAGE (g:(((num->E)->X)->bool)->W)
      (group_carrier(FST(group_continuous_cohomology G top (M:X group#(K->X->X))
                         (act:E->X->X) 1))) =
    IMAGE (cmap:(E->X)->W)
      (continuous_crossed_homomorphisms G top (M:X group#(K->X->X))
       (act:E->X->X))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (cmap:(E->X)->W)
    (continuous_crossed_homomorphisms G top (M:X group#(K->X->X)) (act:E->X->X))
    SUBSET t`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`g:(((num->E)->X)->bool)->W`;
      `group_carrier(FST(group_continuous_cohomology G top
         (M:X group#(K->X->X)) (act:E->X->X) 1))`] FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FINITE_SUBSET];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`g:(((num->E)->X)->bool)->W`;
      `group_carrier(FST(group_continuous_cohomology G top
         (M:X group#(K->X->X)) (act:E->X->X) 1))`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]);;

let PADIC_TWISTED_KUMMER_CLASS_MAP = prove
 (`!p (c:C ring) h g0 e R m (k:K ring) psc rho fr t0.
        prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g0 /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g0(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        (!x. x IN ring_carrier c
             ==> (g0 x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        (!s x. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               x IN ring_carrier c
               ==> g0(s x) = g0 x) /\
        e IN finite_galois_subfields(padic_number_field p,c) h /\
        (!x. x IN e /\ ~(x = ring_0 c) ==> ?v. g0 x = &p zpow v) /\
        R = subring_generated (subfield_generated c e)
              {x | x IN e /\ g0 x <= &1} /\
        m = {x | x IN e /\ g0 x < &1} /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        (!x. x IN ring_carrier k
             ==> psc x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k
               ==> psc(ring_add k x y) = ring_mul c (psc x) (psc y)) /\
        (!n x. x IN ring_carrier k
               ==> psc(ring_mul k (ring_of_num k n) x) = ring_pow c
                 (psc x) n) /\
        (!x. x IN ring_carrier k /\
             (!a. a IN ring_carrier k ==> psc(ring_mul k a x) = ring_1 c)
             ==> x = ring_0 k) /\
        group_homomorphism
         (galois_group(padic_number_field p,c) h,unit_group k) rho /\
        (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
             ==> rho t = ring_of_int k (cyclotomic_character c p t)) /\
        fr IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!z n. z IN ring_carrier c /\ ~(p divides n) /\
               ring_pow c z n = ring_1 c
               ==> fr z = ring_pow c z p) /\
        ~(ring_mul k (rho fr)
           (ring_inv k (ring_of_int k (cyclotomic_character c p fr))) =
          ring_1 k) /\
        t0 IN group_carrier(galois_group(subfield_generated c e,c) I) /\
        ~(ring_of_int k (cyclotomic_character c p t0) = ring_1 k)
        ==> ?cmap.
              (!r. (!t. t IN group_carrier
                           (galois_group(padic_number_field p,c) h)
                        ==> r t IN ring_carrier k) /\
                   (!s t. s IN group_carrier
                             (galois_group(padic_number_field p,c) h) /\
                          t IN group_carrier
                             (galois_group(padic_number_field p,c) h)
                          ==> r(group_mul
                                 (galois_group(padic_number_field p,c) h) s t) =
                              ring_add k (r s) (ring_mul k (rho s) (r t))) /\
                   continuous_map (krull_topology(padic_number_field p,c) h,
                                   discrete_topology(ring_carrier k)) r
                   ==> cmap r IN
                       {f | f IN EXTENSIONAL (ring_carrier k) /\
                            (!x. x IN ring_carrier k
                                 ==> f x IN ring_carrier(quotient_ring R m)) /\
                            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                                   ==> f(ring_add k x y) =
                                       ring_add (quotient_ring R m)
                                         (f x) (f y)) /\
                            (!x. x IN ring_carrier k
                                 ==> ring_pow (quotient_ring R m)
                                      (f(ring_mul k
                                          (ring_mul k (rho fr)
                                            (ring_inv k (ring_of_int k
                                              (cyclotomic_character c p fr))))
                                          x))
                                      (ring_char k) =
                                     f x)}) /\
              (!r r'. (!t. t IN group_carrier
                              (galois_group(padic_number_field p,c) h)
                           ==> r t IN ring_carrier k /\ r' t IN
                             ring_carrier k) /\
                      (!s t. s IN group_carrier
                                (galois_group(padic_number_field p,c) h) /\
                             t IN group_carrier
                                (galois_group(padic_number_field p,c) h)
                             ==> r(group_mul
                                    (galois_group(padic_number_field p,c) h)
                                    s t) =
                                 ring_add k (r s) (ring_mul k (rho s) (r t)) /\
                                 r'(group_mul
                                    (galois_group(padic_number_field p,c) h)
                                    s t) =
                                 ring_add k (r' s)
                                   (ring_mul k (rho s) (r' t))) /\
                      continuous_map (krull_topology(padic_number_field p,c) h,
                                      discrete_topology(ring_carrier k)) r /\
                      continuous_map (krull_topology(padic_number_field p,c) h,
                                      discrete_topology(ring_carrier k)) r'
                      ==> (cmap r = cmap r' <=>
                           ?b. b IN ring_carrier k /\
                               !t. t IN group_carrier
                                         (galois_group(padic_number_field p,c)
                                          h)
                                   ==> r t =
                                       ring_add k (r' t)
                                        (ring_mul k
                                          (ring_sub k (rho t) (ring_1 k)) b)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let ths1,ths2 = chop_list 10 ths in
    MAP_EVERY ASSUME_TAC ths1 THEN
    LABEL_TAC "Rdef" (SYM(el 0 ths2)) THEN
    LABEL_TAC "mdef" (SYM(el 1 ths2)) THEN
    MAP_EVERY ASSUME_TAC (tl(tl ths2))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && is_eq(rand(snd(strip_forall(concl th)))) &&
    can (find_term ((=) `ring_0 (k:K ring)`)) (concl th) &&
    can (find_term ((=) `psc:K->C`)) (concl th))) THEN
  ONCE_REWRITE_TAC[MESON[]
   `(!x:K. P x /\ Q x ==> x = z) <=> (!x. P x /\ ~(x = z) ==> ~Q x)`] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `e:C->bool`; `R:C ring`; `m:C->bool`]
    PADIC_GALOIS_SUBFIELD_UNIT_LOG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:C->C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_char(c:C ring) = 0 /\
    ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    field_extension(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `field_extension(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`
    ASSUME_TAC THENL [ASM_MESON_TAC[algebraic_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
      ASM_MESON_TAC[field_extension];
      ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c e) = (e:C->bool) /\
    e SUBSET ring_carrier c /\
    fixed_field c
     (group_carrier(galois_group(subfield_generated c e,c) I)) = e /\
    group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
    group_carrier(galois_group(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `padic_number_field p`; `c:C ring`; `e:C->bool`]
        FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
             ==> t x = x)
        ==> (x:C) IN e`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
      (fun th -> is_eq(concl th) &&
         can (find_term (fun t -> try fst(dest_const t) = "fixed_field"
                                  with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> ring_homomorphism(c,c) (t:C->C) /\ t permutes ring_carrier c /\
            (!y. y IN ring_carrier c ==> t y IN ring_carrier c) /\
            (!y. y IN e ==> t y IN e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(p /\ q /\ r) /\ s ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(t:C->C) IN group_carrier(galois_group
        (padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `e:C->bool`]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
        ==> t IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
            ring_homomorphism(c,c) (t:C->C) /\ (!x. x IN e ==> t x = x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]] THEN
    UNDISCH_TAC
     `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)` THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `zt:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
     (\t. ring_of_int (k:K ring) (cyclotomic_character c p t)) /\
    group_homomorphism(galois_group(subfield_generated c e,c) I,unit_group k)
     (\t. ring_of_int (k:K ring) (cyclotomic_character c p t))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC
    CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM THEN
    EXISTS_TAC `zt:C` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> ?n. ring_of_int k (cyclotomic_character c p t) = ring_of_num k n /\
                (!u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c
                     ==> t u = ring_pow c u n) /\
                (!y. y IN ring_carrier k
                     ==> t((psc:K->C) y) =
                         psc(ring_mul k
                              (ring_of_int k (cyclotomic_character c p t)) y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `k:K ring`;
                   `psc:K->C`; `p:num`; `t:C->C`]
      GALOIS_ADDITIVE_CHARACTER_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `zt:C` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier k ==> ~((psc:K->C) y = ring_0 c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:K` THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `y:K` (ASSUME `!x. x IN ring_carrier k
        ==> (psc:K->C) x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c`))
        (ASSUME `(y:K) IN ring_carrier k`)) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN group_carrier(galois_group(padic_number_field p,c)
              (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          t IN group_carrier(galois_group(subfield_generated c e,c) I)
          ==> group_mul (galois_group(padic_number_field p,c) h)
               (group_inv (galois_group(padic_number_field p,c) h) s)
               (group_mul (galois_group(padic_number_field p,c) h) t s) IN
              group_carrier(galois_group(subfield_generated c e,c) I)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
      `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
      SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `subfield_generated (c:C ring) e`)) (concl th))) THEN
    SUBGOAL_THEN
     `group_mul (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))
       (group_inv (galois_group(padic_number_field p,c) h) s)
       (group_mul (galois_group(padic_number_field p,c) h) t s) IN
      group_carrier(galois_group(padic_number_field p,c) h)`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:C->C) permutes ring_carrier c` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP));
                CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(s:C->C) x IN e` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(MATCH_MP PERMUTES_INVERSES
      (ASSUME `(s:C->C) permutes ring_carrier c`)) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN group_carrier(galois_group(padic_number_field p,c)
              (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          t IN group_carrier(galois_group(padic_number_field p,c) h)
          ==> ring_of_int k (cyclotomic_character c p
               (group_mul (galois_group(padic_number_field p,c) h)
                 (group_inv (galois_group(padic_number_field p,c) h) s)
                 (group_mul (galois_group(padic_number_field p,c) h) t s))) =
              ring_of_int (k:K ring) (cyclotomic_character c p t)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `padic_number_field p`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "group_homomorphism"
                               with Failure _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "cyclotomic_character"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)) s IN
      group_carrier(galois_group(padic_number_field p,c) h) /\
      group_mul (galois_group(padic_number_field p,c) h) t s IN
      group_carrier(galois_group(padic_number_field p,c) h)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `s:C->C` th)
      (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)]) o check
      (fun th -> is_forall(concl th) &&
         can (find_term (fun t -> try fst(dest_const t) = "group_inv"
                                  with Failure _ -> false)) (concl th))) THEN
    SUBGOAL_THEN
     `ring_unit k (ring_of_int (k:K ring)
        (cyclotomic_character (c:C ring) p (s:C->C))) /\
      ring_unit k (ring_of_int (k:K ring)
        (cyclotomic_character (c:C ring) p (t:C->C)))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
      `ring_of_int (k:K ring) (cyclotomic_character (c:C ring) p (s:C->C))`]
      RING_MUL_LINV) THEN
    ANTS_TAC THENL [REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K ring`;
      `ring_of_int (k:K ring) (cyclotomic_character (c:C ring) p (s:C->C))`]
      RING_INV) THEN
    REWRITE_TAC[RING_OF_INT] THEN
    MP_TAC(ISPECL [`k:K ring`; `cyclotomic_character (c:C ring) p (s:C->C)`]
      RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:K ring`; `cyclotomic_character (c:C ring) p (t:C->C)`]
      RING_OF_INT) THEN
    SPEC_TAC(`ring_inv k (ring_of_int (k:K ring)
               (cyclotomic_character (c:C ring) p (s:C->C)))`,`i:K`) THEN
    SPEC_TAC(`ring_of_int (k:K ring)
               (cyclotomic_character (c:C ring) p (s:C->C))`,`u:K`) THEN
    SPEC_TAC(`ring_of_int (k:K ring)
               (cyclotomic_character (c:C ring) p (t:C->C))`,`v:K`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. (!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring))
                                h) ==> (r:(C->C)->K) t IN ring_carrier k) /\
       (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\ t IN
        group_carrier(galois_group(padic_number_field p,c) h)
              ==> r(group_mul (galois_group(padic_number_field p,c) h) s t) =
                  ring_add k (r s) (ring_mul k (rho s) (r t))) /\
       continuous_map (krull_topology(padic_number_field p,c) h,
                       discrete_topology(ring_carrier k)) r
        ==> !a. a IN ring_carrier k
                ==> ?alpha. alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
       ring_pow c alpha p IN e /\ (g0:C->real)(ring_pow c alpha p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t alpha = ring_mul c ((psc:K->C)(ring_mul k a (r t))) alpha)`
  MP_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g0:C->real`; `e:C->bool`; `k:K ring`; `psc:K->C`;
                   `rho:(C->C)->K`; `r:(C->C)->K`; `fr:C->C`]
      PADIC_TWISTED_KUMMER_UNIT_ELEMENTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:K`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `A:((C->C)->K)->K->C`) THEN
  SUBGOAL_THEN
   `!r a alpha beta.
       (!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring))
                               h) ==> (r:(C->C)->K) t IN ring_carrier k) /\
       (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\ t IN
        group_carrier(galois_group(padic_number_field p,c) h)
              ==> r(group_mul (galois_group(padic_number_field p,c) h) s t) =
                  ring_add k (r s) (ring_mul k (rho s) (r t))) /\
       continuous_map (krull_topology(padic_number_field p,c) h,
                       discrete_topology(ring_carrier k)) r /\
       a IN ring_carrier k /\
       alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
       ring_pow c alpha p IN e /\ (g0:C->real)(ring_pow c alpha p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t alpha = ring_mul c ((psc:K->C)(ring_mul k a (r t))) alpha) /\
       beta IN ring_carrier c /\ ~(beta = ring_0 c) /\
       ring_pow c beta p IN e /\ (g0:C->real)(ring_pow c beta p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t beta = ring_mul c ((psc:K->C)(ring_mul k a (r t))) beta)
       ==> (lam:C->C->bool)(ring_pow c alpha p) = lam(ring_pow c beta p)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `e:C->bool`; `k:K ring`; `psc:K->C`; `rho:(C->C)->K`;
                   `r:(C->C)->K`; `fr:C->C`] PADIC_TWISTED_KUMMER_ELEMENTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:K`; `alpha:C`; `beta:C`] o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `l = ring_mul c beta (ring_inv c (alpha:C))` THEN
    SUBGOAL_THEN
     `(l:C) IN ring_carrier c /\ ~(l = ring_0 c) /\ beta = ring_mul c l alpha`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "l" THEN
      SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0;
               ASSUME `field(c:C ring)`; ASSUME `(alpha:C) IN ring_carrier c`;
               ASSUME `~(alpha:C = ring_0 c)`; ASSUME
                 `(beta:C) IN ring_carrier c`;
               ASSUME `~(beta:C = ring_0 c)`] THEN
      MP_TAC(ISPECL [`c:C ring`; `alpha:C`] FIELD_MUL_LINV) THEN
      REWRITE_TAC[ASSUME `field(c:C ring)`; ASSUME
                  `(alpha:C) IN ring_carrier c`;
                  ASSUME `~(alpha:C = ring_0 c)`] THEN
      MP_TAC(MP (ISPECL [`c:C ring`; `alpha:C`] RING_INV)
        (ASSUME `(alpha:C) IN ring_carrier c`)) THEN
      MP_TAC(ASSUME `(alpha:C) IN ring_carrier c`) THEN
      MP_TAC(ASSUME `(beta:C) IN ring_carrier c`) THEN
      SPEC_TAC(`ring_inv c (alpha:C)`,`i:C`) THEN
      SPEC_TAC(`alpha:C`,`x:C`) THEN SPEC_TAC(`beta:C`,`y:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(g0:C->real) l = &1` ASSUME_TAC THENL
     [SUBGOAL_THEN `(g0:C->real) l pow p = &1` MP_TAC THENL
       [MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `l:C`; `p:num`]
          ABSOLUTE_VALUE_POW) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `(g0:C->real)(ring_pow c beta p) = &1` THEN
        REWRITE_TAC[ASSUME `beta = ring_mul c l (alpha:C)`] THEN
        SIMP_TAC[RING_MUL_POW; ASSUME `(l:C) IN ring_carrier c`;
                 ASSUME `(alpha:C) IN ring_carrier c`] THEN
        SIMP_TAC[ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                  ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`;
                 RING_POW; ASSUME `(l:C) IN ring_carrier c`;
                 ASSUME `(alpha:C) IN ring_carrier c`] THEN
        ASM_REWRITE_TAC[REAL_MUL_RID];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_POW_EQ_1; PRIME_IMP_NZ] THEN
      MP_TAC(MP (SPEC `l:C` (ASSUME `!x. x IN ring_carrier c
          ==> &0 <= (g0:C->real) x /\ (g0 x = &0 <=> x = ring_0 c)`))
        (ASSUME `(l:C) IN ring_carrier c`)) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `beta = ring_mul c l (alpha:C)`] THEN
    SIMP_TAC[RING_MUL_POW; ASSUME `(l:C) IN ring_carrier c`;
             ASSUME `(alpha:C) IN ring_carrier c`] THEN
    SUBGOAL_THEN
     `ring_pow c (l:C) p IN e /\ (g0:C->real)(ring_pow c l p) = &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBFIELD_POW; ABSOLUTE_VALUE_POW; REAL_POW_ONE;
                   FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPECL
      [`ring_pow c (l:C) p`; `ring_pow c (alpha:C) p`] th)
      (CONJ (ASSUME `ring_pow c (l:C) p IN e`)
       (CONJ (ASSUME `(g0:C->real)(ring_pow c l p) = &1`)
        (CONJ (ASSUME `ring_pow c (alpha:C) p IN e`)
              (ASSUME `(g0:C->real)(ring_pow c alpha p) = &1`))))]) o check
      (fun th -> is_forall(concl th) &&
         length(fst(strip_forall(concl th))) = 2 &&
         can (find_term ((=) `lam:C->C->bool`)) (concl th))) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `l:C` th)
      (CONJ (ASSUME `(l:C) IN e`) (ASSUME `(g0:C->real) l = &1`))]) o check
      (fun th -> is_forall(concl th) &&
         length(fst(strip_forall(concl th))) = 1 &&
         can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
         can (find_term (fun t -> try fst(dest_const t) = "ring_0"
                                  with Failure _ -> false)) (concl th) &&
         not(can (find_term ((=) `b:C`)) (concl th)))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_LZERO THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_carrier"
                               with Failure _ -> false))
                                 (rand(concl(SPEC_ALL th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(C->C)->K) fr IN ring_carrier k /\ ring_mul k (rho fr)
    (ring_inv k (ring_of_int k (cyclotomic_character c p (fr:C->C)))) IN
    ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `group_homomorphism
        (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
        (rho:(C->C)->K)`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `fr:C->C` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
      DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r a b alpha beta.
       (!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring))
                               h) ==> (r:(C->C)->K) t IN ring_carrier k) /\
       (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\ t IN
        group_carrier(galois_group(padic_number_field p,c) h)
              ==> r(group_mul (galois_group(padic_number_field p,c) h) s t) =
                  ring_add k (r s) (ring_mul k (rho s) (r t))) /\
       continuous_map (krull_topology(padic_number_field p,c) h,
                       discrete_topology(ring_carrier k)) r /\
       a IN ring_carrier k /\ b IN ring_carrier k /\
       alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
       ring_pow c alpha p IN e /\ (g0:C->real)(ring_pow c alpha p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t alpha = ring_mul c ((psc:K->C)(ring_mul k a (r t))) alpha) /\
       beta IN ring_carrier c /\ ~(beta = ring_0 c) /\
       ring_pow c beta p IN e /\ (g0:C->real)(ring_pow c beta p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t beta = ring_mul c ((psc:K->C)(ring_mul k b (r t))) beta)
       ==> (ring_mul c alpha beta) IN ring_carrier c /\
         ~((ring_mul c alpha beta) = ring_0 c) /\
       ring_pow c (ring_mul c alpha beta) p IN e /\
         (g0:C->real)(ring_pow c (ring_mul c alpha beta) p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t (ring_mul c alpha beta) = ring_mul c
              ((psc:K->C)(ring_mul k (ring_add k a b) (r t)))
              (ring_mul c alpha beta))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `e:C->bool`; `k:K ring`; `psc:K->C`; `rho:(C->C)->K`;
                   `r:(C->C)->K`; `fr:C->C`] PADIC_TWISTED_KUMMER_ELEMENTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:K`; `b:K`; `alpha:C`; `beta:C`] o
      check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 4)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MUL; RING_MUL_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
             FIELD_IMP_INTEGRAL_DOMAIN;
             ASSUME `field(c:C ring)`; ASSUME `(alpha:C) IN ring_carrier c`;
             ASSUME `(beta:C) IN ring_carrier c`;
             ASSUME `~(alpha:C = ring_0 c)`; ASSUME `~(beta:C = ring_0 c)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
              ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`;
             RING_POW; ASSUME `(alpha:C) IN ring_carrier c`;
             ASSUME `(beta:C) IN ring_carrier c`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r a alpha.
       (!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring))
                               h) ==> (r:(C->C)->K) t IN ring_carrier k) /\
       (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\ t IN
        group_carrier(galois_group(padic_number_field p,c) h)
              ==> r(group_mul (galois_group(padic_number_field p,c) h) s t) =
                  ring_add k (r s) (ring_mul k (rho s) (r t))) /\
       continuous_map (krull_topology(padic_number_field p,c) h,
                       discrete_topology(ring_carrier k)) r /\
       a IN ring_carrier k /\
       alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
       ring_pow c alpha p IN e /\ (g0:C->real)(ring_pow c alpha p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t alpha = ring_mul c ((psc:K->C)(ring_mul k a (r t))) alpha)
       ==> ?gam. gam IN ring_carrier c /\ ~(gam = ring_0 c) /\
       ring_pow c gam p IN e /\ (g0:C->real)(ring_pow c gam p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t gam = ring_mul c
              ((psc:K->C)(ring_mul k
                          (ring_mul k (ring_mul k (rho fr)
                                       (ring_inv k (ring_of_int k
                                                    (cyclotomic_character c p
                                                     (fr:C->C))))) a)
                          (r t))) gam) /\
                 fr(ring_pow c gam p) = ring_pow c alpha p`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `e:C->bool`; `k:K ring`; `psc:K->C`; `rho:(C->C)->K`;
                   `r:(C->C)->K`; `fr:C->C`] PADIC_TWISTED_KUMMER_ELEMENTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:K`; `alpha:C`] o
      check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `fr:C->C`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `gam:C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `gam:C` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul (k:K ring)
                  (ring_mul k (rho fr)
                   (ring_inv k (ring_of_int k
                                (cyclotomic_character c p (fr:C->C))))) a IN
                  ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        not(can (find_term ((=) `fr:C->C`)) (concl th)) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_pow"
                                 with Failure _ -> false)) (concl th))) THEN
      EXISTS_TAC `ring_mul (k:K ring)
                  (ring_mul k (rho fr)
                   (ring_inv k (ring_of_int k
                                (cyclotomic_character c p (fr:C->C))))) a` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(g0:C->real)(fr(ring_pow c (gam:C) p))` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `g0:C->real`)) (concl th) &&
        can (find_term ((=) `padic_number_field p`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_POW];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r r' a alpha beta.
       (!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring))
                               h) ==> (r:(C->C)->K) t IN ring_carrier k) /\
       (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\ t IN
        group_carrier(galois_group(padic_number_field p,c) h)
              ==> r(group_mul (galois_group(padic_number_field p,c) h) s t) =
                  ring_add k (r s) (ring_mul k (rho s) (r t))) /\
       continuous_map (krull_topology(padic_number_field p,c) h,
                       discrete_topology(ring_carrier k)) r /\
       (!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring))
                               h) ==> (r':(C->C)->K) t IN ring_carrier k) /\
       (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\ t IN
        group_carrier(galois_group(padic_number_field p,c) h)
              ==> r'(group_mul (galois_group(padic_number_field p,c) h) s t) =
                  ring_add k (r' s) (ring_mul k (rho s) (r' t))) /\
       continuous_map (krull_topology(padic_number_field p,c) h,
                       discrete_topology(ring_carrier k)) r' /\
       a IN ring_carrier k /\
       alpha IN ring_carrier c /\ ~(alpha = ring_0 c) /\
       ring_pow c alpha p IN e /\ (g0:C->real)(ring_pow c alpha p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t alpha = ring_mul c ((psc:K->C)(ring_mul k a (r t))) alpha) /\
       beta IN ring_carrier c /\ ~(beta = ring_0 c) /\
       ring_pow c beta p IN e /\ (g0:C->real)(ring_pow c beta p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t beta = ring_mul c ((psc:K->C)(ring_mul k a (r' t))) beta)
       ==> ring_mul c alpha (ring_inv c (beta:C)) IN ring_carrier c /\
         ~(ring_mul c alpha (ring_inv c (beta:C)) = ring_0 c) /\
       ring_pow c (ring_mul c alpha (ring_inv c (beta:C))) p IN e /\
       (g0:C->real)(ring_pow c
                    (ring_mul c alpha (ring_inv c (beta:C))) p) = &1 /\
       (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
            ==> t(ring_mul c alpha (ring_inv c (beta:C))) =
                ring_mul c ((psc:K->C)(ring_mul k a
                  (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))
                 (ring_mul c alpha (ring_inv c (beta:C)))) /\
       ring_pow c alpha p =
       ring_mul c (ring_pow c (ring_mul c alpha (ring_inv c (beta:C))) p)
         (ring_pow c beta p)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "continuous_map"
                               with Failure _ -> false)) (concl th)))) THEN
    SUBGOAL_THEN
     `ring_inv c (beta:C) IN ring_carrier c /\
      ring_mul c beta (ring_inv c beta) = ring_1 c`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul c alpha (ring_inv c (beta:C)) IN ring_carrier c /\
      ~(ring_mul c alpha (ring_inv c (beta:C)) = ring_0 c) /\
      ring_mul c (ring_mul c alpha (ring_inv c (beta:C))) beta = alpha`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN;
                   FIELD_INV_EQ_0] THEN
      UNDISCH_TAC `ring_mul c beta (ring_inv c beta) = ring_1 (c:C ring)` THEN
      MP_TAC(ASSUME `ring_inv c (beta:C) IN ring_carrier c`) THEN
      MP_TAC(ASSUME `(alpha:C) IN ring_carrier c`) THEN
      MP_TAC(ASSUME `(beta:C) IN ring_carrier c`) THEN
      SPEC_TAC(`ring_inv c (beta:C)`,`i:C`) THEN
      SPEC_TAC(`alpha:C`,`x:C`) THEN SPEC_TAC(`beta:C`,`y:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
          ==> t(ring_mul c alpha (ring_inv c (beta:C))) =
              ring_mul c ((psc:K->C)(ring_mul k a
                (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))
               (ring_mul c alpha (ring_inv c (beta:C)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
        `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
        SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `subfield_generated (c:C ring) e`))
          (concl th))) THEN
      SUBGOAL_THEN
       `(r:(C->C)->K) t IN ring_carrier k /\ (r':(C->C)->K) t IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k a ((r:(C->C)->K) t) IN ring_carrier k /\
        ring_mul k a ((r':(C->C)->K) t) IN ring_carrier k /\
        ring_mul k a (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)) IN
        ring_carrier k /\
        ring_add k (ring_mul k a (ring_sub k (r t) (r' t)))
                   (ring_mul k a (r' t)) = ring_mul k a (r t)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
        UNDISCH_TAC `(a:K) IN ring_carrier k` THEN
        UNDISCH_TAC `(r:(C->C)->K) t IN ring_carrier k` THEN
        UNDISCH_TAC `(r':(C->C)->K) t IN ring_carrier k` THEN
        SPEC_TAC(`(r:(C->C)->K) t`,`x:K`) THEN
        SPEC_TAC(`(r':(C->C)->K) t`,`y:K`) THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul c ((psc:K->C)(ring_mul k a
          (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))
          (psc(ring_mul k a (r' t))) =
        psc(ring_mul k a (r t))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
          [SYM th]) THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier k /\ y IN ring_carrier k
          ==> (psc:K->C)(ring_add k x y) = ring_mul c (psc x) (psc y)`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `(alpha:C) IN ring_carrier c`)
        (ASSUME `ring_inv c (beta:C) IN ring_carrier c`))]) THEN
      MP_TAC(MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ (ASSUME `field(c:C ring)`)
        (ASSUME `ring_homomorphism(c,c) (t:C->C)`))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(beta:C) IN ring_carrier c`)]) THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_inv c (ring_mul c
                    ((psc:K->C)(ring_mul k a ((r':(C->C)->K) t))) beta)
        IN ring_carrier c /\
        ring_mul c (ring_mul c (psc(ring_mul k a (r' t))) beta)
         (ring_inv c (ring_mul c (psc(ring_mul k a (r' t))) beta)) = ring_1 c`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; RING_MUL] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
        ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      UNDISCH_TAC `ring_mul c (ring_mul c ((psc:K->C)(ring_mul k a
          ((r':(C->C)->K) t))) beta)
         (ring_inv c (ring_mul c (psc(ring_mul k a (r' t))) beta)) =
         ring_1 c` THEN
      UNDISCH_TAC `ring_mul c ((psc:K->C)(ring_mul k a
          (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))
          (psc(ring_mul k a (r' t))) =
        psc(ring_mul k a (r t))` THEN
      UNDISCH_TAC `ring_mul c beta (ring_inv c beta) = ring_1 (c:C ring)` THEN
      SUBGOAL_THEN
       `(psc:K->C)(ring_mul k a ((r:(C->C)->K) t)) IN ring_carrier c /\
        psc(ring_mul k a ((r':(C->C)->K) t)) IN ring_carrier c /\
        psc(ring_mul k a (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)))
        IN ring_carrier c`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ASSUME `ring_inv c (beta:C) IN ring_carrier c`) THEN
      MP_TAC(ASSUME
       `ring_inv c (ring_mul c
                    ((psc:K->C)(ring_mul k a ((r':(C->C)->K) t))) beta)
        IN ring_carrier c`) THEN
      MP_TAC(ASSUME `(alpha:C) IN ring_carrier c`) THEN
      MP_TAC(ASSUME `(beta:C) IN ring_carrier c`) THEN
      SPEC_TAC(`ring_inv c (ring_mul c ((psc:K->C)(ring_mul k a
                 ((r':(C->C)->K) t))) beta)`,`i1:C`) THEN
      SPEC_TAC(`ring_inv c (beta:C)`,`ib:C`) THEN
      SPEC_TAC(`(psc:K->C)(ring_mul k a ((r:(C->C)->K) t))`,`u:C`) THEN
      SPEC_TAC(`(psc:K->C)(ring_mul k a ((r':(C->C)->K) t))`,`v:C`) THEN
      SPEC_TAC(`(psc:K->C)(ring_mul k a
                 (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)))`,`w:C`) THEN
      SPEC_TAC(`alpha:C`,`x:C`) THEN SPEC_TAC(`beta:C`,`y:C`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow c (ring_mul c alpha (ring_inv c (beta:C))) p IN e`
      ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> try fst(dest_const t) = "IN"
                                 with Failure _ -> false))
                                   (rand(concl(SPEC_ALL th))) &&
        rand(rand(concl(SPEC_ALL th))) = `e:C->bool`)) THEN
      ASM_SIMP_TAC[RING_POW] THEN X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
        `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
        SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `subfield_generated (c:C ring) e`))
          (concl th))) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `ring_mul c alpha (ring_inv c (beta:C)) IN
                 ring_carrier c`)]) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MP (SPEC `t:C->C` th)
        (ASSUME `(t:C->C) IN group_carrier
                   (galois_group(subfield_generated c e,c) I)`)]) THEN
      SUBGOAL_THEN `(r:(C->C)->K) t IN ring_carrier k /\
                    (r':(C->C)->K) t IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k a (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)) IN
        ring_carrier k`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(psc:K->C)(ring_mul k a (ring_sub k ((r:(C->C)->K) t)
           ((r':(C->C)->K) t))) IN ring_carrier c /\
        ring_pow c ((psc:K->C)(ring_mul k a (ring_sub k ((r:(C->C)->K) t)
           ((r':(C->C)->K) t)))) p = ring_1 c`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_MUL; RING_INV; RING_POW; RING_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow c alpha p =
      ring_mul c (ring_pow c (ring_mul c alpha (ring_inv c (beta:C))) p)
        (ring_pow c beta p)`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [SYM(ASSUME `ring_mul c (ring_mul c alpha (ring_inv c (beta:C))) beta =
                    alpha`)] THEN
      MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g0:C->real)(ring_pow c
                               (ring_mul c alpha (ring_inv c (beta:C))) p) = &1`
      ASSUME_TAC THENL
     [UNDISCH_TAC `(g0:C->real)(ring_pow c alpha p) = &1` THEN
      REWRITE_TAC[ASSUME `ring_pow c alpha p =
        ring_mul c (ring_pow c (ring_mul c alpha (ring_inv c (beta:C))) p)
          (ring_pow c beta p)`] THEN
      SIMP_TAC[ASSUME `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                ==> (g0:C->real)(ring_mul c x y) = g0 x * g0 y`;
               RING_POW; ASSUME `(beta:C) IN ring_carrier c`;
               ASSUME `ring_mul c alpha (ring_inv c (beta:C)) IN
                       ring_carrier c`] THEN
      ASM_REWRITE_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\r:(C->C)->K. RESTRICTION (ring_carrier k)
      (\a:K. (lam:C->C->bool)(ring_pow c ((A:((C->C)->K)->K->C) r a) p))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `r:(C->C)->K` THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `r:(C->C)->K` o check (fun th ->
      is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "r"))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "Ar") THEN DISCH_THEN(LABEL_TAC "CIr") THEN
    DISCH_THEN(LABEL_TAC "PRr") THEN DISCH_THEN(LABEL_TAC "TWr") THEN
    DISCH_THEN(LABEL_TAC "DFr") THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "Ar" (MP_TAC o SPEC `x:K`) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_carrier"
                                 with Failure _ -> false))
            (rand(concl(SPEC_ALL th))))) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_add k x y IN ring_carrier (k:K ring)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "Ar" (MP_TAC o SPEC `x:K`) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      USE_THEN "Ar" (MP_TAC o SPEC `y:K`) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      USE_THEN "Ar" (MP_TAC o SPEC `ring_add k x y:K`) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      USE_THEN "PRr" (MP_TAC o SPECL
        [`x:K`; `y:K`; `(A:((C->C)->K)->K->C) r x`;
         `(A:((C->C)->K)->K->C) r y`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      USE_THEN "CIr" (MP_TAC o SPECL
        [`ring_add k x y:K`; `(A:((C->C)->K)->K->C) r (ring_add k x y)`;
         `ring_mul c ((A:((C->C)->K)->K->C) r x) (A r y)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN
        SUBST1_TAC THEN
      REWRITE_TAC[MATCH_MP RING_MUL_POW (CONJ
        (ASSUME `(A:((C->C)->K)->K->C) r x IN ring_carrier c`)
        (ASSUME `(A:((C->C)->K)->K->C) r y IN ring_carrier c`))] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_add"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_mul k
                    (ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                     (ring_inv k (ring_of_int k
                                  (cyclotomic_character c p (fr:C->C))))) x IN
                    ring_carrier (k:K ring)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "Ar" (MP_TAC o SPEC `x:K`) THEN ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      USE_THEN "Ar" (MP_TAC o SPEC
                     `ring_mul k (ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                                  (ring_inv k (ring_of_int k
                                               (cyclotomic_character c p
                                                (fr:C->C))))) x`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      USE_THEN "TWr" (MP_TAC o SPECL [`x:K`; `(A:((C->C)->K)->K->C) r x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `gam:C` STRIP_ASSUME_TAC) THEN
      USE_THEN "CIr" (MP_TAC o SPECL
        [`ring_mul k (ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                      (ring_inv k (ring_of_int k
                                   (cyclotomic_character c p (fr:C->C))))) x`;
         `(A:((C->C)->K)->K->C) r
          (ring_mul k (ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                       (ring_inv k (ring_of_int k
                                    (cyclotomic_character c p (fr:C->C))))) x)`;
         `gam:C`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_THEN
        SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`fr:C->C`; `ring_pow c (gam:C) p`] o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 2 &&
          can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                                   with Failure _ -> false)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:(C->C)->K`; `r':(C->C)->K`] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
    [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:(C->C)->K` o check
              (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "r" &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `A:((C->C)->K)->K->C`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "Ar")] THEN
  FIRST_ASSUM(MP_TAC o SPEC `r':(C->C)->K` o check
              (fun th -> is_forall(concl th) &&
      fst(dest_var(fst(dest_forall(concl th)))) = "r" &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `A:((C->C)->K)->K->C`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "Ar'")] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> ring_mul c ((A:((C->C)->K)->K->C) r a)
          (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN ring_carrier c /\
            ~(ring_mul c ((A:((C->C)->K)->K->C) r a)
              (ring_inv c ((A:((C->C)->K)->K->C) r' a)) = ring_0 c) /\
            ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                        (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p IN e /\
            (g0:C->real)(ring_pow c
                         (ring_mul c ((A:((C->C)->K)->K->C) r a)
                          (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p) = &1 /\
            (!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
                 ==> t(ring_mul c ((A:((C->C)->K)->K->C) r a)
                       (ring_inv c ((A:((C->C)->K)->K->C) r' a))) =
                     ring_mul c ((psc:K->C)(ring_mul k a
                       (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))
                      (ring_mul c ((A:((C->C)->K)->K->C) r a)
                       (ring_inv c ((A:((C->C)->K)->K->C) r' a)))) /\
            ring_pow c ((A:((C->C)->K)->K->C) r a) p =
            ring_mul c (ring_pow c
                        (ring_mul c ((A:((C->C)->K)->K->C) r a)
                         (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p)
              (ring_pow c ((A:((C->C)->K)->K->C) r' a) p) /\
            (lam:C->C->bool)(ring_pow c ((A:((C->C)->K)->K->C) r a) p) =
            ring_add (quotient_ring R m)
              (lam(ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                               (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p))
                (lam(ring_pow c ((A:((C->C)->K)->K->C) r' a) p)) /\
            lam(ring_pow c ((A:((C->C)->K)->K->C) r' a) p) IN
              ring_carrier(quotient_ring R m) /\
            lam(ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                            (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p) IN
              ring_carrier(quotient_ring R m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "Ar" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "Ar'" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
      [`r:(C->C)->K`; `r':(C->C)->K`; `a:K`; `(A:((C->C)->K)->K->C) r a`;
       `(A:((C->C)->K)->K->C) r' a`] o
      check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 5 &&
      fst(dest_var(fst(dest_forall(concl th)))) = "r" &&
      can (find_term ((=) `r':(C->C)->K`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> c /\ a /\ b`) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_carrier"
                                 with Failure _ -> false))
            (rand(concl(SPEC_ALL th))))) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_carrier"
                                 with Failure _ -> false))
            (rand(concl(SPEC_ALL th))))) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_add"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN group_carrier(galois_group(padic_number_field p,(c:C ring)) h)
         ==> ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t) IN
           ring_carrier k) /\
    (!s t. s IN group_carrier(galois_group(padic_number_field p,c) h) /\ t IN
     group_carrier(galois_group(padic_number_field p,c) h)
           ==> ring_sub k (r(group_mul (galois_group(padic_number_field p,c) h)
                             s t)) (r'(group_mul
                                       (galois_group(padic_number_field p,
                                                     c) h) s t)) =
               ring_add k (ring_sub k (r s) (r' s))
                (ring_mul k (rho s) (ring_sub k (r t) (r' t))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(rho:(C->C)->K) s IN ring_carrier k /\ (r:(C->C)->K) s IN
      ring_carrier k /\
      r t IN ring_carrier k /\ (r':(C->C)->K) s IN ring_carrier k /\
      r' t IN ring_carrier k`
    MP_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ASSUME `group_homomorphism
        (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
        (rho:(C->C)->K)`) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `s:C->C` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SPEC_TAC(`(rho:(C->C)->K) s`,`u:K`) THEN
    SPEC_TAC(`(r:(C->C)->K) s`,`x1:K`) THEN
    SPEC_TAC(`(r:(C->C)->K) t`,`x2:K`) THEN
    SPEC_TAC(`(r':(C->C)->K) s`,`y1:K`) THEN
    SPEC_TAC(`(r':(C->C)->K) t`,`y2:K`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> ?z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c /\
                !t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
                    ==> ring_mul c ((psc:K->C)(ring_mul k a
                                               (ring_sub k ((r:(C->C)->K) t)
                                                ((r':(C->C)->K) t)))) z = t z`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C AP_THM `a:K` o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "RESTRICTION"
                               with Failure _ -> false)) (concl th))) THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
      SPEC `a:K` o check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `r':(C->C)->K`)) (concl th) &&
        can (find_term ((=) `lam:C->C->bool`)) (concl th))) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(lam:C->C->bool)(ring_pow c
                       (ring_mul c ((A:((C->C)->K)->K->C) r a)
                        (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p) =
      ring_0(quotient_ring R m)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring R (m:C->bool)`;
        `(lam:C->C->bool)(ring_pow c
                          (ring_mul c ((A:((C->C)->K)->K->C) r a)
                           (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p)`;
        `(lam:C->C->bool)(ring_pow c ((A:((C->C)->K)->K->C) r' a) p)`]
       (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_add r x y = y ==> x = ring_0 r`)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_add"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `lam:C->C->bool`)) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC
                `ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                             (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p` o
                check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `wb:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(ring_pow c (wb:C) p = ring_0 c)` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME
                  `ring_pow c (wb:C) p = ring_pow c
                   (ring_mul c ((A:((C->C)->K)->K->C) r a)
                    (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p`] THEN
      MP_TAC(ISPECL [`c:C ring`;
                     `ring_mul c ((A:((C->C)->K)->K->C) r a)
                      (ring_inv c ((A:((C->C)->K)->K->C) r' a))`; `p:num`]
             INTEGRAL_DOMAIN_POW_EQ_0) THEN
      REWRITE_TAC[ASSUME
                  `ring_mul c ((A:((C->C)->K)->K->C) r a)
                   (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN ring_carrier c`;
                  MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN (ASSUME `field(c:C ring)`);
                  ASSUME `~(ring_mul c ((A:((C->C)->K)->K->C) r a)
                            (ring_inv c ((A:((C->C)->K)->K->C) r' a)) =
                            ring_0 c)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(wb:C) IN ring_carrier c /\ ~(wb = ring_0 c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
      UNDISCH_TAC `~(ring_pow c (wb:C) p = ring_0 c)` THEN
      REWRITE_TAC[ASSUME `wb = ring_0 (c:C ring)`; RING_POW_ZERO] THEN
      MP_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime p`)) THEN SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul c
                (ring_mul c ((A:((C->C)->K)->K->C) r a)
                 (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                (ring_inv c wb)` THEN
    SUBGOAL_THEN `ring_inv c (wb:C) IN ring_carrier c /\
                  ring_mul c wb (ring_inv c wb) = ring_1 c`
    STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      SIMP_TAC[RING_MUL_POW; ASSUME
               `ring_mul c ((A:((C->C)->K)->K->C) r a)
                (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN ring_carrier c`;
               ASSUME `ring_inv c (wb:C) IN ring_carrier c`] THEN
      REWRITE_TAC[GSYM(ASSUME
                       `ring_pow c (wb:C) p = ring_pow c
                        (ring_mul c ((A:((C->C)->K)->K->C) r a)
                         (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p`)] THEN
      SIMP_TAC[GSYM RING_MUL_POW; ASSUME `(wb:C) IN ring_carrier c`;
               ASSUME `ring_inv c (wb:C) IN ring_carrier c`] THEN
      REWRITE_TAC[ASSUME `ring_mul c wb (ring_inv c wb) = ring_1 (c:C ring)`;
                  RING_POW_ONE];
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME
        `(t:C->C) IN group_carrier(galois_group(subfield_generated c e,c) I)`) o
        SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `subfield_generated (c:C ring) e`))
          (concl th))) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `ring_mul c ((A:((C->C)->K)->K->C) r a)
                 (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN ring_carrier c`)
        (ASSUME `ring_inv c (wb:C) IN ring_carrier c`))]) THEN
      MP_TAC(MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ (ASSUME `field(c:C ring)`)
        (ASSUME `ring_homomorphism(c,c) (t:C->C)`))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(wb:C) IN ring_carrier c`)]) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `wb:C` th)
        (ASSUME `(wb:C) IN e`)]) o check (fun th -> concl th =
          `!x. x IN e ==> (t:C->C) x = x`)) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `t:C->C` th)
        (ASSUME `(t:C->C) IN group_carrier
           (galois_group(subfield_generated c e,c) I)`)]) o check
        (fun th -> is_forall(concl th) &&
           length(fst(strip_forall(concl th))) = 1 &&
           can (find_term ((=) `r':(C->C)->K`)) (concl th) &&
           can (find_term (fun t -> try fst(dest_const t) = "ring_sub"
                                    with Failure _ -> false)) (concl th))) THEN
      SUBGOAL_THEN
       `(r:(C->C)->K) t IN ring_carrier k /\ (r':(C->C)->K) t IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul k a
                    (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)) IN
                    ring_carrier k` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(MP (SPEC `ring_mul k a
                       (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))`
                 (ASSUME `!x. x IN ring_carrier k
        ==> (psc:K->C) x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c`))
        (ASSUME `ring_mul k a
                 (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)) IN
                 ring_carrier k`)) THEN
      STRIP_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r u x y:A. u IN ring_carrier r /\ x IN ring_carrier r /\
                    y IN ring_carrier r
                    ==> ring_mul r u (ring_mul r x y) =
                        ring_mul r (ring_mul r u x) y`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ALL_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k /\
        (!a. a IN ring_carrier k ==> (psc:K->C)(ring_mul k a x) = ring_1 c)
        ==> x = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:K = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(x:K) IN ring_carrier k`)
      (ASSUME `~(x:K = ring_0 k)`)) o SPEC `x:K` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `psc:K->C`)) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
      SPEC `a:K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `x:K`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subfield_generated (c:C ring) e,c) I)
        ==> ?n. ring_of_int (k:K ring) (cyclotomic_character c p t) =
                ring_of_num k n /\
                !u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c
                    ==> t u = ring_pow c u n`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:C->C) IN
                  group_carrier(galois_group(padic_number_field p,(c:C ring))
                                h)` ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
        group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MP
                (ASSUME `(t:C->C) IN
                         group_carrier(galois_group(padic_number_field p,
                                                    (c:C ring)) h)`) o
      SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `psc:K->C`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "cyclotomic_character"
                               with Failure _ -> false)) (concl th))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN group_carrier(galois_group(subfield_generated (c:C ring) e,c)
                            I) ==> ring_sub k ((r:(C->C)->K) t)
     ((r':(C->C)->K) t) IN ring_carrier k) /\
    (!s t. s IN group_carrier(galois_group(subfield_generated (c:C ring) e,c)
                              I) /\ t IN
     group_carrier(galois_group(subfield_generated (c:C ring) e,c) I)
           ==> ring_sub k ((r:(C->C)->K)
                 (group_mul (galois_group(subfield_generated c e,c) I) s t))
                 ((r':(C->C)->K)
                 (group_mul (galois_group(subfield_generated c e,c) I) s t)) =
               ring_add k (ring_sub k (r s) (r' s))
                (ring_mul k (ring_of_int k (cyclotomic_character c p s))
                  (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
        group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (galois_group(subfield_generated c e,c) I) s t =
      group_mul (galois_group(padic_number_field p,(c:C ring)) h) (s:C->C) t`
    SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:C->C) IN
                  group_carrier(galois_group(padic_number_field p,(c:C ring))
                                h) /\ (t:C->C) IN
                  group_carrier(galois_group(padic_number_field p,
                                             (c:C ring)) h)`
    STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
        group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MP (SPECL [`s:C->C`; `t:C->C`] th)
      (CONJ (ASSUME `(s:C->C) IN
           group_carrier(galois_group(padic_number_field p,(c:C ring)) h)`)
        (ASSUME `(t:C->C) IN
           group_carrier(galois_group(padic_number_field p,(c:C ring))
                         h)`))]) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `s:C->C` th)
      (ASSUME `(s:C->C) IN
               group_carrier(galois_group(subfield_generated (c:C ring) e,c)
                             I)`)]) o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `rho:(C->C)->K`)) (concl th) &&
      is_eq(rand(snd(strip_forall(concl th))))));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated c e,c) (I:C->C)`;
                 `k:K ring`; `c:C ring`;
                 `\t:C->C. ring_of_int (k:K ring) (cyclotomic_character c p t)`;
                 `\h:C->C. \u:C. h u`; `psc:K->C`;
                 `\t:C->C. ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)`;
                 `p:num`; `t0:C->C`]
    TWISTED_KUMMER_COBOUNDARY_PRINCIPAL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`galois_group(padic_number_field p,(c:C ring)) h`; `k:K ring`;
                 `rho:(C->C)->K`;
                 `\t:C->C. ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)`;
                 `t0:C->C`; `mm:K`]
    TWISTED_COCYCLE_RESTRICTION_PRINCIPAL) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t0:C->C) IN
                group_carrier(galois_group(padic_number_field p,(c:C ring)) h)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
        group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(C->C)->K) t0 = ring_of_int k (cyclotomic_character c p t0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [UNDISCH_THEN
     `!x. x IN ring_carrier k /\
          (!a. a IN ring_carrier k ==> (psc:K->C)(ring_mul k a x) = ring_1 c)
          ==> x = ring_0 k`
     (fun th -> ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
                ASSUME_TAC th) THEN
    X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (galois_group(padic_number_field p,(c:C ring)) h)
      (group_inv (galois_group(padic_number_field p,(c:C ring)) h) s)
      (group_mul (galois_group(padic_number_field p,(c:C ring)) h) t0 s) IN
      group_carrier(galois_group(subfield_generated (c:C ring) e,c) I)`
    ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC
      `group_mul (galois_group(padic_number_field p,(c:C ring)) h)
       (group_inv (galois_group(padic_number_field p,(c:C ring)) h) s)
       (group_mul (galois_group(padic_number_field p,(c:C ring)) h) t0 s)` th)
      (ASSUME `group_mul (galois_group(padic_number_field p,(c:C ring)) h)
               (group_inv (galois_group(padic_number_field p,(c:C ring)) h) s)
                (group_mul (galois_group(padic_number_field p,(c:C ring)) h) t0
                 s) IN group_carrier(galois_group(subfield_generated (c:C ring)
                                                  e,c) I)`)]) o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `mm:K`)) (concl th))) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN EXISTS_TAC `mm:K` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MP
                (ASSUME `(t:C->C) IN
                         group_carrier(galois_group(padic_number_field p,
                                                    (c:C ring)) h)`) o
                SPEC `t:C->C` o
    check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `mm:K`)) (concl th) &&
      can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
  SUBGOAL_THEN `(rho:(C->C)->K) t IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_homomorphism
      (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
      (rho:(C->C)->K)`) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(C->C)->K) t IN ring_carrier k /\ (r':(C->C)->K) t IN ring_carrier k /\
    ring_mul k (ring_sub k ((rho:(C->C)->K) t) (ring_1 k)) mm IN ring_carrier k`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1]];
    ALL_TAC] THEN
  SPEC_TAC(`ring_mul k (ring_sub k ((rho:(C->C)->K) t) (ring_1 k))
            mm`,`w:K`) THEN
  SPEC_TAC(`(r:(C->C)->K) t`,`x:K`) THEN SPEC_TAC(`(r':(C->C)->K) t`,`y:K`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    DISCH_THEN(X_CHOOSE_THEN `b:K` STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `a:K` THEN
  REWRITE_TAC[RESTRICTION] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(a:K) IN ring_carrier k`) o
    SPEC `a:K` o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `r':(C->C)->K`)) (concl th) &&
      can (find_term ((=) `lam:C->C->bool`)) (concl th))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k a b IN ring_carrier (k:K ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(MP (SPEC `ring_mul k a b:K` (ASSUME `!x. x IN ring_carrier k
      ==> (psc:K->C) x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c`))
      (ASSUME `ring_mul k a b IN ring_carrier (k:K ring)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((psc:K->C)(ring_mul k a b) = ring_0 c)` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv c ((psc:K->C)(ring_mul k a b)) IN ring_carrier c /\
    ring_mul c ((psc:K->C)(ring_mul k a b))
      (ring_inv c ((psc:K->C)(ring_mul k a b))) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c
                (ring_mul c ((A:((C->C)->K)->K->C) r a)
                 (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                (ring_inv c ((psc:K->C)(ring_mul k a b))) IN e` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      can (find_term (fun t -> try fst(dest_const t) = "IN"
                               with Failure _ -> false))
          (rand(concl(SPEC_ALL th))) &&
      rand(rand(concl(SPEC_ALL th))) = `e:C->bool`)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP
                (ASSUME `(t:C->C) IN
                         group_carrier(galois_group(subfield_generated
                                                    (c:C ring) e,c) I)`) o
      SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_homomorphism"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `subfield_generated (c:C ring) e`))
          (concl th))) THEN
    SUBGOAL_THEN
     `(r:(C->C)->K) t IN ring_carrier k /\ (r':(C->C)->K) t IN ring_carrier k /\
      (rho:(C->C)->K) t = ring_of_int k (cyclotomic_character c p t)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(t:C->C) IN group_carrier
       (galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`) o
      SPEC `t:C->C` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `psc:K->C`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "cyclotomic_character"
                               with Failure _ -> false)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
    SUBGOAL_THEN
     `ring_add k (ring_mul k a
                  (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)))
      (ring_mul k a b) =
      ring_mul k (ring_of_int k (cyclotomic_character c p (t:C->C)))
                 (ring_mul k a b) /\
      ring_mul k a (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)) IN
        ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(t:C->C) IN group_carrier
         (galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C))`) o
        SPEC `t:C->C` o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `b:K`)) (concl th))) THEN
      REWRITE_TAC[ASSUME `(rho:(C->C)->K) t =
                          ring_of_int k (cyclotomic_character c p t)`] THEN
      MP_TAC(ISPECL [`k:K ring`; `cyclotomic_character (c:C ring) p (t:C->C)`]
        RING_OF_INT) THEN
      MP_TAC(ASSUME `(a:K) IN ring_carrier k`) THEN
      MP_TAC(ASSUME `(b:K) IN ring_carrier k`) THEN
      MP_TAC(ASSUME `(r:(C->C)->K) t IN ring_carrier k`) THEN
      MP_TAC(ASSUME `(r':(C->C)->K) t IN ring_carrier k`) THEN
      SPEC_TAC(`ring_of_int (k:K ring)
                (cyclotomic_character (c:C ring) p (t:C->C))`,
               `ct:K`) THEN
      SPEC_TAC(`(r:(C->C)->K) t`,`x:K`) THEN
      SPEC_TAC(`(r':(C->C)->K) t`,`y:K`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THENL
       [RING_TAC;
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUB]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:C->C)((psc:K->C)(ring_mul k a b)) =
      ring_mul c ((psc:K->C)(ring_mul k a
                             (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))
        ((psc:K->C)(ring_mul k a b))`
    ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `ring_mul k a b:K` th)
        (ASSUME `ring_mul k a b IN ring_carrier (k:K ring)`)]) o check
        (fun th -> is_forall(concl th) &&
           length(fst(strip_forall(concl th))) = 1 &&
           can (find_term ((=) `t:C->C`)) (concl th) &&
           can (find_term ((=) `psc:K->C`)) (concl th) &&
           can (find_term (fun t -> try fst(dest_const t) =
                           "cyclotomic_character"
                                    with Failure _ -> false)) (concl th))) THEN
      REWRITE_TAC[GSYM(ASSUME
                       `ring_add k (ring_mul k a
                                    (ring_sub k ((r:(C->C)->K) t)
                                     ((r':(C->C)->K) t))) (ring_mul k a b) =
        ring_mul k (ring_of_int k (cyclotomic_character c p (t:C->C)))
                   (ring_mul k a b)`)] THEN
      MATCH_MP_TAC(ASSUME `!x y. x IN ring_carrier k /\ y IN ring_carrier k
        ==> (psc:K->C)(ring_add k x y) = ring_mul c (psc x) (psc y)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `ring_mul c ((A:((C->C)->K)->K->C) r a)
               (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN ring_carrier c`)
      (ASSUME `ring_inv c ((psc:K->C)(ring_mul k a b)) IN
               ring_carrier c`))]) THEN
    MP_TAC(MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ (ASSUME `field(c:C ring)`)
      (ASSUME `ring_homomorphism(c,c) (t:C->C)`))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(psc:K->C)(ring_mul k a b) IN ring_carrier c`)]) THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `t:C->C` th)
      (ASSUME `(t:C->C) IN
               group_carrier(galois_group(subfield_generated (c:C ring) e,c)
                             I)`)]) o check
      (fun th -> is_forall(concl th) &&
         length(fst(strip_forall(concl th))) = 1 &&
         can (find_term ((=) `r':(C->C)->K`)) (concl th) &&
         is_eq(rand(snd(strip_forall(concl th)))))) THEN
    REWRITE_TAC[ASSUME `(t:C->C)((psc:K->C)(ring_mul k a b)) =
      ring_mul c ((psc:K->C)(ring_mul k a
                             (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))))
        ((psc:K->C)(ring_mul k a b))`] THEN
    MP_TAC(MP (SPEC `ring_mul k a
                     (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t))`
               (ASSUME `!x. x IN ring_carrier k
      ==> (psc:K->C) x IN ring_carrier c /\ ring_pow c (psc x) p = ring_1 c`))
      (ASSUME `ring_mul k a (ring_sub k ((r:(C->C)->K) t) ((r':(C->C)->K) t)) IN
               ring_carrier k`)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv c (ring_mul c
                  ((psc:K->C)(ring_mul k a
                              (ring_sub k ((r:(C->C)->K) t)
                               ((r':(C->C)->K) t))))
                  ((psc:K->C)(ring_mul k a b))) IN
      ring_carrier c /\
      ring_mul c (ring_mul c
                  ((psc:K->C)(ring_mul k a
                              (ring_sub k ((r:(C->C)->K) t)
                               ((r':(C->C)->K) t))))
                  ((psc:K->C)(ring_mul k a b)))
       (ring_inv c (ring_mul c
                    ((psc:K->C)(ring_mul k a
                                (ring_sub k ((r:(C->C)->K) t)
                                 ((r':(C->C)->K) t))))
                    ((psc:K->C)(ring_mul k a b)))) =
      ring_1 c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC FIELD_MUL_RINV THEN
        ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN] THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul c (ring_mul c
                  ((psc:K->C)(ring_mul k a
                              (ring_sub k ((r:(C->C)->K) t)
                               ((r':(C->C)->K) t))))
                  ((psc:K->C)(ring_mul k a b)))
       (ring_inv c (ring_mul c
                    ((psc:K->C)(ring_mul k a
                                (ring_sub k ((r:(C->C)->K) t)
                                 ((r':(C->C)->K) t))))
                    ((psc:K->C)(ring_mul k a b)))) =
      ring_1 c` THEN
    UNDISCH_TAC `ring_mul c ((psc:K->C)(ring_mul k a b))
                 (ring_inv c ((psc:K->C)(ring_mul k a b))) = ring_1 c` THEN
    MP_TAC(ASSUME `(psc:K->C)(ring_mul k a
                              (ring_sub k ((r:(C->C)->K) t)
                               ((r':(C->C)->K) t))) IN ring_carrier c`) THEN
    MP_TAC(ASSUME `(psc:K->C)(ring_mul k a b) IN ring_carrier c`) THEN
    MP_TAC(ASSUME `ring_inv c ((psc:K->C)(ring_mul k a b)) IN
                   ring_carrier c`) THEN
    MP_TAC(ASSUME
     `ring_inv c (ring_mul c
                  ((psc:K->C)(ring_mul k a
                              (ring_sub k ((r:(C->C)->K) t)
                               ((r':(C->C)->K) t))))
                  ((psc:K->C)(ring_mul k a b))) IN
      ring_carrier c`) THEN
    MP_TAC(ASSUME `ring_mul c ((A:((C->C)->K)->K->C) r a)
                   (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN
                   ring_carrier c`) THEN
    SPEC_TAC(`ring_inv c
              (ring_mul c ((psc:K->C)(ring_mul k a
                                      (ring_sub k ((r:(C->C)->K) t)
                                       ((r':(C->C)->K) t))))
               ((psc:K->C)(ring_mul k a b)))`,`iX:C`) THEN
    SPEC_TAC(`ring_inv c ((psc:K->C)(ring_mul k a b))`,`iE:C`) THEN
    SPEC_TAC(`(psc:K->C)(ring_mul k a
                         (ring_sub k ((r:(C->C)->K) t)
                          ((r':(C->C)->K) t)))`,`u:C`) THEN
    SPEC_TAC(`(psc:K->C)(ring_mul k a b)`,`ee:C`) THEN
    SPEC_TAC(`ring_mul c ((A:((C->C)->K)->K->C) r a)
              (ring_inv c ((A:((C->C)->K)->K->C) r' a))`,`q:C`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ALL_TAC THEN
  SUBGOAL_THEN
   `ring_mul c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
    (ring_inv c ((psc:K->C)(ring_mul k a b))) IN ring_carrier c /\
    ~(ring_mul c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                  (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
      (ring_inv c ((psc:K->C)(ring_mul k a b))) = ring_0 c) /\
    ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p = ring_pow c
      (ring_mul c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                   (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
       (ring_inv c ((psc:K->C)(ring_mul k a b)))) p`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               FIELD_INV_EQ_0; ASSUME `field(c:C ring)`;
               ASSUME `ring_mul c ((A:((C->C)->K)->K->C) r a)
                       (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN
                       ring_carrier c`;
               ASSUME `ring_inv c ((psc:K->C)(ring_mul k a b)) IN
                       ring_carrier c`;
               ASSUME `(psc:K->C)(ring_mul k a b) IN ring_carrier c`;
               ASSUME `~(ring_mul c ((A:((C->C)->K)->K->C) r a)
                         (ring_inv c ((A:((C->C)->K)->K->C) r' a)) = ring_0 c)`;
               ASSUME `~((psc:K->C)(ring_mul k a b) = ring_0 c)`];
      DISCH_TAC THEN
      SUBGOAL_THEN `ring_mul c ((A:((C->C)->K)->K->C) r a)
                    (ring_inv c ((A:((C->C)->K)->K->C) r' a)) = ring_mul c
                    (ring_mul c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                                 (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                     (ring_inv c ((psc:K->C)(ring_mul k a b))))
                    ((psc:K->C)(ring_mul k a b))` (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
       [UNDISCH_TAC `ring_mul c ((psc:K->C)(ring_mul k a b))
                     (ring_inv c ((psc:K->C)(ring_mul k a b))) = ring_1 c` THEN
        MP_TAC(ASSUME `ring_mul c ((A:((C->C)->K)->K->C) r a)
                       (ring_inv c ((A:((C->C)->K)->K->C) r' a)) IN
                       ring_carrier c`) THEN
        MP_TAC(ASSUME `(psc:K->C)(ring_mul k a b) IN ring_carrier c`) THEN
        MP_TAC(ASSUME `ring_inv c ((psc:K->C)(ring_mul k a b)) IN
                       ring_carrier c`) THEN
        SPEC_TAC(`ring_inv c ((psc:K->C)(ring_mul k a b))`,`iE:C`) THEN
        SPEC_TAC(`(psc:K->C)(ring_mul k a b)`,`ee:C`) THEN
        SPEC_TAC(`ring_mul c ((A:((C->C)->K)->K->C) r a)
                  (ring_inv c ((A:((C->C)->K)->K->C) r' a))`,`q:C`) THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
        ALL_TAC] THEN
      SIMP_TAC[RING_MUL_POW; ASSUME
               `ring_mul c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                            (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                (ring_inv c ((psc:K->C)(ring_mul k a b))) IN ring_carrier c`;
               ASSUME `(psc:K->C)(ring_mul k a b) IN ring_carrier c`] THEN
      REWRITE_TAC[ASSUME
                  `ring_pow c ((psc:K->C)(ring_mul k a b)) p = ring_1 c`] THEN
      MATCH_MP_TAC RING_MUL_RID THEN MATCH_MP_TAC RING_POW THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)(ring_mul c
                             (ring_mul c ((A:((C->C)->K)->K->C) r a)
                              (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                             (ring_inv c ((psc:K->C)(ring_mul k a b)))) = &1`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `(g0:C->real)(ring_mul c
                               (ring_mul c ((A:((C->C)->K)->K->C) r a)
                                (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                               (ring_inv c ((psc:K->C)(ring_mul k a b)))) pow
                  p = &1` MP_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g0:C->real`;
                     `ring_mul c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                                  (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                      (ring_inv c ((psc:K->C)(ring_mul k a b)))`; `p:num`]
        ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM(ASSUME
                       `ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                                    (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                        p = ring_pow c (ring_mul c
                                        (ring_mul c ((A:((C->C)->K)->K->C) r a)
                                         (ring_inv c ((A:((C->C)->K)->K->C) r'
                                                      a))) (ring_inv c
                                                            ((psc:K->C)(ring_mul
                                                                        k a
                                                                        b))))
                        p`)] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_EQ_1] THEN
    REWRITE_TAC[MATCH_MP PRIME_IMP_NZ (ASSUME `prime p`)] THEN STRIP_TAC THEN
    MP_TAC(CONJUNCT1(MP
                     (SPEC `ring_mul c
                            (ring_mul c ((A:((C->C)->K)->K->C) r a)
                             (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                            (ring_inv c ((psc:K->C)(ring_mul k a b)))`
                      (ASSUME `!x. x IN ring_carrier c
        ==> &0 <= (g0:C->real) x /\ (g0 x = &0 <=> x = ring_0 c)`))
      (ASSUME `ring_mul c
               (ring_mul c ((A:((C->C)->K)->K->C) r a)
                (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
               (ring_inv c ((psc:K->C)(ring_mul k a b))) IN
               ring_carrier c`))) THEN
    UNDISCH_TAC `abs((g0:C->real)(ring_mul c
                                  (ring_mul c ((A:((C->C)->K)->K->C) r a)
                                   (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                                  (ring_inv c ((psc:K->C)(ring_mul k a b))))) =
                 &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME
              `(lam:C->C->bool)(ring_pow c ((A:((C->C)->K)->K->C) r a) p) =
            ring_add (quotient_ring R m)
              (lam(ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                               (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p))
                (lam(ring_pow c ((A:((C->C)->K)->K->C) r' a) p))`] THEN
  REWRITE_TAC[ASSUME
              `ring_pow c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                           (ring_inv c ((A:((C->C)->K)->K->C) r' a))) p =
               ring_pow c (ring_mul c
                           (ring_mul c ((A:((C->C)->K)->K->C) r a)
                            (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                           (ring_inv c ((psc:K->C)(ring_mul k a b)))) p`] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC
    `ring_mul c (ring_mul c ((A:((C->C)->K)->K->C) r a)
                (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
      (ring_inv c ((psc:K->C)(ring_mul k a b)))` th)
    (CONJ (ASSUME `ring_mul c
                   (ring_mul c ((A:((C->C)->K)->K->C) r a)
                    (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                   (ring_inv c ((psc:K->C)(ring_mul k a b))) IN e`)
     (ASSUME `(g0:C->real)(ring_mul c
                           (ring_mul c ((A:((C->C)->K)->K->C) r a)
                            (ring_inv c ((A:((C->C)->K)->K->C) r' a)))
                           (ring_inv c ((psc:K->C)(ring_mul k a b)))) =
              &1`))]) o check
    (fun th -> is_forall(concl th) &&
       length(fst(strip_forall(concl th))) = 1 &&
       can (find_term ((=) `lam:C->C->bool`)) (concl th) &&
       can (find_term (fun t -> try fst(dest_const t) = "ring_0"
                                with Failure _ -> false)) (concl th) &&
       not(can (find_term ((=) `b:C`)) (concl th)))) THEN
  MATCH_MP_TAC RING_ADD_LZERO THEN FIRST_ASSUM ACCEPT_TAC]);;

let PADIC_TWISTED_CYCLOTOMIC_LINE_COHOMOLOGY_1 = prove
 (`!p (c:C ring) h g (k:K ring) (M:X group#(K->X->X)) act.
           prime p /\ ~(p = 2) /\ algebraically_closed_field c /\
           algebraic_extension(padic_number_field p,c) h /\
           nonarchimedean_absolute_value c g /\
           (!x. x IN ring_carrier c
                ==> (g x <= &1 <=>
                     integral_element (padic_integer_ring p,c)
                      (h o padic_integer_inclusion p) x)) /\
           field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
           discrete_group_module k (galois_group(padic_number_field p,c) h)
             (krull_topology(padic_number_field p,c) h) M act /\
           FINITE(group_carrier(FST M)) /\ module_dimension k M = 1 /\
           (!t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  x IN group_carrier(FST M)
                  ==> act t x =
                      SND M (ring_of_int k (cyclotomic_character c p t)) x) /\
           (?t x. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                  x IN group_carrier(FST M) /\
                  ~(act t x =
                    SND M (ring_of_int k (cyclotomic_character c p t)) x))
           ==> FINITE(group_carrier(FST(group_continuous_cohomology
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h) M act 1))) /\
               module_dimension k (group_continuous_cohomology
                        (galois_group(padic_number_field p,c) h)
                        (krull_topology(padic_number_field p,c) h) M act 1)
               <= 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_char(c:C ring) = 0 /\
    ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c) h /\
    field_extension(padic_number_field p,c) h /\
    profinite_group (galois_group(padic_number_field p,c) h)
                    (krull_topology(padic_number_field p,c) h)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `field_extension(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`
    ASSUME_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
      ASM_SMT_TAC[field_extension];
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      REWRITE_TAC[galois_extension] THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
      MATCH_MP_TAC PROFINITE_GALOIS_GROUP THEN
      ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_CLOSURE_NORMALIZED_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:C->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `k:K ring`; `M:X group#(K->X->X)`; `act:(C->C)->X->X`]
    PADIC_LINE_MODULE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:X` (X_CHOOSE_THEN `rho:(C->C)->K`
    (X_CHOOSE_THEN `s:C->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `zt:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_pow c zt p = ring_1(c:C ring) /\ ~(zt = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_order c (zt:C) = p` THEN
    ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
     (\t. ring_of_int (k:K ring) (cyclotomic_character c p t))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_RING_OF_INT_HOMOMORPHISM THEN
    EXISTS_TAC `zt:C` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
                 `k:K ring`; `rho:(C->C)->K`;
                 `\t:C->C. ring_of_int (k:K ring)
                  (cyclotomic_character (c:C ring) p t)`]
    GROUP_HOMOMORPHISM_UNIT_GROUP_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> (rho:(C->C)->K) t IN ring_carrier k /\
            ring_of_int k (cyclotomic_character c p t) IN ring_carrier k /\
            ring_inv k (ring_of_int k (cyclotomic_character c p t)) IN
            ring_carrier k /\
            ring_mul k (ring_inv k (ring_of_int k (cyclotomic_character c p t)))
                       (ring_of_int k (cyclotomic_character c p t)) =
            ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ASSUME `group_homomorphism
      (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
      (rho:(C->C)->K)`) THEN
    MP_TAC(ASSUME `group_homomorphism(galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
     (\t. ring_of_int (k:K ring) (cyclotomic_character c p t))`) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `t:C->C` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_OF_INT; RING_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> (ring_mul k ((rho:(C->C)->K) t)
              (ring_inv k (ring_of_int k (cyclotomic_character c p t))) =
             ring_1 k <=>
             rho t = ring_of_int k (cyclotomic_character c p t))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(t:C->C) IN group_carrier
      (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))`) o
      SPEC `t:C->C` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_inv"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
    SPEC_TAC(`ring_inv k (ring_of_int (k:K ring)
               (cyclotomic_character (c:C ring) p (t:C->C)))`,`i:K`) THEN
    SPEC_TAC(`ring_of_int (k:K ring)
              (cyclotomic_character (c:C ring) p (t:C->C))`,
             `x:K`) THEN
    SPEC_TAC(`(rho:(C->C)->K) t`,`u:K`) THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
    EQ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        (!x. x IN s ==> t x = x)
        ==> ring_mul k ((rho:(C->C)->K) t)
             (ring_inv k (ring_of_int k (cyclotomic_character c p t))) =
            ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `u:C->C` th)
      (ASSUME `(u:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)]) o check
      (fun th -> is_forall(concl th) &&
        is_eq(rand(snd(strip_forall(concl th)))) &&
        type_of(lhand(rand(snd(strip_forall(concl th))))) = bool_ty &&
        can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(u:C->C) IN group_carrier
      (galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C))`)
      (ASSUME `!x. x IN s ==> (u:C->C) x = x`)) o SPEC `u:C->C` o check
      (fun th -> is_forall(concl th) &&
        can (find_term ((=) `s:C->bool`)) (concl th) &&
        can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
            (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> ring_mul k ((rho:(C->C)->K) t)
             (ring_inv k (ring_of_int k (cyclotomic_character c p t))) =
            ring_1 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MP (SPEC `u:C->C` th)
      (ASSUME `(u:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)]) o check
      (fun th -> is_forall(concl th) &&
        is_eq(rand(snd(strip_forall(concl th)))) &&
        type_of(lhand(rand(snd(strip_forall(concl th))))) = bool_ty &&
        can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      is_imp(snd(strip_forall(concl th))) &&
      is_eq(rand(snd(strip_forall(concl th)))) &&
      can (find_term ((=) `x0:X`)) (concl th))) THEN
    REWRITE_TAC[RING_OF_INT] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(u:C->C) IN group_carrier
        (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))`) o
        SPEC `u:C->C` o check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "ring_inv"
                                   with Failure _ -> false)) (concl th) &&
          is_conj(rand(snd(strip_forall(concl th)))))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(act:(C->C)->X->X) u x0` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `rho:(C->C)->K`)) (concl th) &&
        can (find_term ((=) `act:(C->C)->X->X`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `g:C->real`)) (concl th) &&
        can (find_term ((=) `act:(C->C)->X->X`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:K ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(ring_0 k = ring_1(k:K ring))` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`{ring_0 k,ring_1 k}:K->bool`; `ring_carrier(k:K ring)`]
      CARD_SUBSET) THEN
    ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p divides p EXP (CARD(ring_carrier(k:K ring)) - 1) - 1) /\
    ~(p EXP (CARD(ring_carrier(k:K ring)) - 1) - 1 = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `p <= p EXP (CARD(ring_carrier(k:K ring)) - 1)`
      ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      REWRITE_TAC[LE_EXP] THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    REWRITE_TAC[DIVIDES_SUB_1; DE_MORGAN_THM] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(p:num) divides p EXP (CARD(ring_carrier(k:K ring)) - 1)`
    MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `(p EXP (CARD(ring_carrier(k:K ring)) - 1) == 1) (mod p)` THEN
    SPEC_TAC(`p EXP (CARD(ring_carrier(k:K ring)) - 1)`,`a:num`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(p:num) divides 1` MP_TAC THENL
     [UNDISCH_TAC `(a == 1) (mod p)` THEN UNDISCH_TAC `(p:num) divides a` THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:K ring`;
                 `\t:C->C. ring_mul k ((rho:(C->C)->K) t)
                     (ring_inv k (ring_of_int k (cyclotomic_character c p t)))`;
                 `s:C->bool`] PADIC_UNRAMIFIED_CHARACTER_LEVEL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(!t. t IN group_carrier(galois_group(padic_number_field p,c)
             (h:((num->int->bool)#(num->int->bool)->bool)->C))
          ==> ring_mul k ((rho:(C->C)->K) t)
               (ring_inv k (ring_of_int k (cyclotomic_character c p t))) =
              ring_1 k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `u:C->C` (X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC) o
      check (is_exists o concl)) THEN
    UNDISCH_TAC
     `~((act:(C->C)->X->X) u y =
        SND (M:X group#(K->X->X))
          (ring_of_int (k:K ring) (cyclotomic_character c p u)) y)` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `SND (M:X group#(K->X->X)) ((rho:(C->C)->K) u) y` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `rho:(C->C)->K`)) (concl th) &&
        can (find_term ((=) `act:(C->C)->X->X`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MP (SPEC `u:C->C` th)
        (ASSUME `(u:C->C) IN group_carrier(galois_group(padic_number_field p,c)
           (h:((num->int->bool)#(num->int->bool)->bool)->C))`))]) o check
        (fun th -> is_forall(concl th) &&
          is_eq(rand(snd(strip_forall(concl th)))) &&
          type_of(lhand(rand(snd(strip_forall(concl th))))) = bool_ty &&
          can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `k:K ring`;
                 `\t:C->C. ring_mul k ((rho:(C->C)->K) t)
                     (ring_inv k (ring_of_int k (cyclotomic_character c p t)))`;
                 `s:C->bool`] PADIC_UNRAMIFIED_CHARACTER_FROBENIUS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fr:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field(padic_number_field p) /\
    finite_extension(padic_number_field p,padic_number_field p) I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `padic_number_field p`; `c:C ring`;
                 `I:((num->int->bool)#(num->int->bool)->bool)->
                    ((num->int->bool)#(num->int->bool)->bool)`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `p EXP (CARD(ring_carrier(k:K ring)) - 1) - 1`]
    PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ring_carrier(subfield_generated c
          (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                 (ring_carrier(padic_number_field p)) UNION
           {x | x IN ring_carrier c /\
                ring_pow c x (p EXP (CARD(ring_carrier(k:K ring)) - 1) - 1) =
                ring_1 c}))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `p EXP (CARD(ring_carrier(k:K ring)) - 1) - 1`; `zt:C`]
    PADIC_ROOTS_OF_UNITY_LEVEL_PRIME_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. x IN e /\ ~(x = ring_0 c) ==> ?v. (g0:C->real)
                x = &p zpow v`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    MATCH_MP_TAC PADIC_LEVEL_NORMALIZED_VALUES THEN
    MAP_EVERY EXISTS_TAC
     [`c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `p EXP (CARD(ring_carrier(k:K ring)) - 1) - 1`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) o check
    (fun th -> is_eq(concl th) &&
       lhs(concl th) = `subfield_generated (c:C ring) e`)) THEN
  ALL_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "finite_galois_subfields"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `e:C->bool`)) (concl th))) THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
    group_carrier(galois_group(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(subfield_generated c e,c) I)
        ==> (rho:(C->C)->K) t = ring_of_int k (cyclotomic_character c p t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(u:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
        group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MP (SPEC `u:C->C` th)
      (ASSUME `(u:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`))]) o check
      (fun th -> is_forall(concl th) &&
        is_eq(rand(snd(strip_forall(concl th)))) &&
        type_of(lhand(rand(snd(strip_forall(concl th))))) = bool_ty &&
        can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `subfield_generated (c:C ring) e`)) (concl th) &&
      can (find_term ((=) `rho:(C->C)->K`)) (concl th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `c:C ring`; `p:num`; `zt:C`]
    FINITE_FIELD_ADDITIVE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psc:K->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ring_of_int k (cyclotomic_character c p (t0:C->C)) = ring_1(k:K ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(t0:C->C) IN group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `group_carrier(galois_group(subfield_generated c e,c) I) SUBSET
        group_carrier(galois_group(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `k:K ring`;
                   `psc:K->C`; `p:num`; `t0:C->C`]
      GALOIS_ADDITIVE_CHARACTER_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `zt:C` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((t0:C->C) zt = zt)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ring_pow c (zt:C) n` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ring_pow c (zt:C) 1` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_POW_1]] THEN
    MP_TAC(ISPECL [`c:C ring`; `zt:C`; `n:num`; `1`] RING_POW_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      DISCH_TAC THEN UNDISCH_TAC `ring_pow c (zt:C) p = ring_1 c` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN
      REWRITE_TAC[MATCH_MP PRIME_IMP_NZ (ASSUME `prime p`)] THEN
      MP_TAC(MATCH_MP FIELD_NONTRIVIAL (ASSUME `field(c:C ring)`)) THEN
      MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `e:C->bool`;
                 `subring_generated (subfield_generated c e)
                    {x | x IN e /\ (g0:C->real) x <= &1}`;
                 `{x | x IN e /\ (g0:C->real) x < &1}`;
                 `k:K ring`; `psc:K->C`; `rho:(C->C)->K`; `fr:C->C`;
                 `t0:C->C`] PADIC_TWISTED_KUMMER_CLASS_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cmap:((C->C)->K)->K->C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `galois_group(padic_number_field p,c)
                    (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
                 `krull_topology(padic_number_field p,c)
                    (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
                 `M:X group#(K->X->X)`; `act:(C->C)->X->X`;
                 `rho:(C->C)->K`; `x0:X`]
    GROUP_MODULE_LINE_COCYCLE_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `coord:((C->C)->X)->(C->C)->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `e:C->bool`]
                   PADIC_GALOIS_SUBFIELD_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `quotient_ring (subring_generated (subfield_generated c e)
                                 {x | x IN e /\ (g0:C->real) x <= &1})
                  ({x | x IN e /\ (g0:C->real) x < &1})`;
                 `ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                  (ring_inv k (ring_of_int k
                               (cyclotomic_character c p (fr:C->C))))`]
         FROBENIUS_TWISTED_ADDITIVE_CARD_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `group_homomorphism
        (galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C),unit_group k)
        (rho:(C->C)->K)`) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `fr:C->C` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[RING_UNIT_IN_CARRIER];
      DISCH_TAC THEN MATCH_MP_TAC RING_INV THEN REWRITE_TAC[RING_OF_INT]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `galois_group(padic_number_field p,(c:C ring)) h`;
                 `krull_topology(padic_number_field p,(c:C ring)) h`;
                 `M:X group#(K->X->X)`; `act:(C->C)->X->X`;
                 `\f:(C->C)->X. (cmap:((C->C)->K)->K->C->bool)
                     ((coord:((C->C)->X)->(C->C)->K) f)`;
                 `{f | f IN EXTENSIONAL (ring_carrier (k:K ring)) /\
         (!x. x IN ring_carrier k ==> f x IN ring_carrier(quotient_ring
                (subring_generated (subfield_generated c e)
                  {x | x IN e /\ (g0:C->real) x <= &1})
                ({x | x IN e /\ (g0:C->real) x < &1}))) /\
         (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                ==> f(ring_add k x y) = ring_add
                  (quotient_ring (subring_generated (subfield_generated c e)
                                  {x | x IN e /\ (g0:C->real) x <= &1})
                   ({x | x IN e /\ (g0:C->real) x < &1})) (f x) (f y)) /\
         (!x. x IN ring_carrier k
              ==> ring_pow (quotient_ring
                            (subring_generated (subfield_generated c e)
                             {x | x IN e /\ (g0:C->real) x <= &1})
                            ({x | x IN e /\ (g0:C->real) x < &1}))
                (f(ring_mul k (ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                               (ring_inv k (ring_of_int k
                                            (cyclotomic_character c p
                                             (fr:C->C))))) x)) (ring_char k) = f
                x)}`] GROUP_CONTINUOUS_COHOMOLOGY_1_CARD_LE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{f:K->C->bool | (!x. x IN ring_carrier k
                                       ==> f x IN ring_carrier(quotient_ring
                (subring_generated (subfield_generated c e)
                  {x | x IN e /\ (g0:C->real) x <= &1})
                ({x | x IN e /\ (g0:C->real) x < &1}))) /\
                                  (!x. ~(x IN ring_carrier k) ==> f
                                   x = ARB)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_EXTENSIONAL] THEN SMT_TAC[]];
      X_GEN_TAC `f:(C->C)->X` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `cmap:((C->C)->K)->K->C->bool`)) (concl th) &&
        length(fst(strip_forall(concl th))) = 1)) THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `coord:((C->C)->X)->(C->C)->K`)) (concl th) &&
        length(fst(strip_forall(concl th))) = 1)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`f:(C->C)->X`; `f':(C->C)->X`] THEN STRIP_TAC THEN
      FIRST_ASSUM((fun th ->
                   REWRITE_TAC[MP (SPECL [`f:(C->C)->X`; `f':(C->C)->X`] th)
        (CONJ (ASSUME `(f:(C->C)->X) IN continuous_crossed_homomorphisms
                  (galois_group(padic_number_field p,(c:C ring)) h)
                    (krull_topology(padic_number_field p,(c:C ring)) h)
                    (M:X group#(K->X->X)) (act:(C->C)->X->X)`)
              (ASSUME `(f':(C->C)->X) IN continuous_crossed_homomorphisms
                  (galois_group(padic_number_field p,(c:C ring)) h)
                    (krull_topology(padic_number_field p,(c:C ring)) h)
                    (M:X group#(K->X->X)) (act:(C->C)->X->X)`))]) o check
        (fun th -> is_forall(concl th) &&
          can (find_term ((=) `coord:((C->C)->X)->(C->C)->K`)) (concl th) &&
          length(fst(strip_forall(concl th))) = 2)) THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `cmap:((C->C)->K)->K->C->bool`)) (concl th) &&
        length(fst(strip_forall(concl th))) = 2)) THEN
      FIRST_ASSUM(MP_TAC o C MP
                  (ASSUME `(f:(C->C)->X) IN continuous_crossed_homomorphisms
                  (galois_group(padic_number_field p,(c:C ring)) h)
                    (krull_topology(padic_number_field p,(c:C ring)) h)
                    (M:X group#(K->X->X)) (act:(C->C)->X->X)`) o
        SPEC `f:(C->C)->X` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `coord:((C->C)->X)->(C->C)->K`)) (concl th) &&
          length(fst(strip_forall(concl th))) = 1)) THEN
      FIRST_ASSUM(MP_TAC o C MP
                  (ASSUME `(f':(C->C)->X) IN continuous_crossed_homomorphisms
                  (galois_group(padic_number_field p,(c:C ring)) h)
                    (krull_topology(padic_number_field p,(c:C ring)) h)
                    (M:X group#(K->X->X)) (act:(C->C)->X->X)`) o
        SPEC `f':(C->C)->X` o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `coord:((C->C)->X)->(C->C)->K`)) (concl th) &&
          length(fst(strip_forall(concl th))) = 1)) THEN
      SMT_TAC[]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`;
     `group_continuous_cohomology
      (galois_group(padic_number_field p,(c:C ring)) h)
      (krull_topology(padic_number_field p,(c:C ring)) h)
        (M:X group#(K->X->X)) (act:(C->C)->X->X) 1`] CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_GROUP_CONTINUOUS_COHOMOLOGY THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `CARD(group_carrier(FST(group_continuous_cohomology
                           (galois_group(padic_number_field p,(c:C ring)) h)
                           (krull_topology(padic_number_field p,(c:C ring)) h)
        (M:X group#(K->X->X)) (act:(C->C)->X->X) 1))) <=
    CARD(ring_carrier(k:K ring)) EXP 1`
  MP_TAC THENL
   [REWRITE_TAC[EXP_1] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD({f | f IN EXTENSIONAL (ring_carrier (k:K ring)) /\
         (!x. x IN ring_carrier k ==> f x IN ring_carrier(quotient_ring
                (subring_generated (subfield_generated c e)
                  {x | x IN e /\ (g0:C->real) x <= &1})
                ({x | x IN e /\ (g0:C->real) x < &1}))) /\
         (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                ==> f(ring_add k x y) = ring_add
                  (quotient_ring (subring_generated (subfield_generated c e)
                                  {x | x IN e /\ (g0:C->real) x <= &1})
                   ({x | x IN e /\ (g0:C->real) x < &1})) (f x) (f y)) /\
         (!x. x IN ring_carrier k
              ==> ring_pow (quotient_ring
                            (subring_generated (subfield_generated c e)
                             {x | x IN e /\ (g0:C->real) x <= &1})
                            ({x | x IN e /\ (g0:C->real) x < &1}))
                (f(ring_mul k (ring_mul (k:K ring) ((rho:(C->C)->K) fr)
                               (ring_inv k (ring_of_int k
                                            (cyclotomic_character c p
                                             (fr:C->C))))) x)) (ring_char k) = f
                x)})` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`module_dimension k
     (group_continuous_cohomology
      (galois_group(padic_number_field p,(c:C ring)) h)
      (krull_topology(padic_number_field p,(c:C ring)) h)
        (M:X group#(K->X->X)) (act:(C->C)->X->X) 1)`,`d:num`) THEN
  SPEC_TAC(`CARD(group_carrier(FST(group_continuous_cohomology
                                   (galois_group(padic_number_field p,
                                                 (c:C ring)) h)
                                   (krull_topology(padic_number_field p,
                                                   (c:C ring)) h)
        (M:X group#(K->X->X)) (act:(C->C)->X->X) 1)))`,`n:num`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `CARD(ring_carrier(k:K ring)) EXP d <=
               CARD(ring_carrier k) EXP 1` THEN
  REWRITE_TAC[LE_EXP] THEN
  UNDISCH_TAC `2 <= CARD(ring_carrier(k:K ring))` THEN ARITH_TAC);;
