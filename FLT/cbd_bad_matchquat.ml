(* ========================================================================= *)
(* cbd_bad_matchquat.ml -- theorem D of the matching functions at the        *)
(* non-split bad places of GL2 (Langlands-Tunnell).                          *)
(*                                                                           *)
(* Setting: a cyclic pair (rk,fk), (rl,fl), j, s of local fields of degree   *)
(* 2 (local_cyclic_pair of cbd_bad_defs.ml), z a unit of rk that is not a    *)
(* norm from rl. The main theorem:                                           *)
(*                                                                           *)
(*   MATCH_QUATERNION   there is r > 0 such that every test function ph on   *)
(*       GL2(rl) that vanishes off the tube twisted_norm_tube (rl,fl) s 2    *)
(*       (j z) r has a test function f on GL2(rk) with are_matching_on.      *)
(*                                                                           *)
(* Route (d0 = [0,1;j z,0], H = twisted_centralizer of d0, a closed subgroup *)
(* that is compact modulo the scalars of rk; r = r0 |2| with r0 < |2|^2 in   *)
(* the value group; W = H meet the unipotent tube of radius r0):             *)
(*  (1) Descent. With a Haar measure eta of H (CBDD_GL_CLOSED_SUBGROUP_HAAR_ *)
(*      EXISTS), a weight al for the compact set of CENTRAL_SLICE_COMPACT    *)
(*      (DESCENT_WEIGHT_EXISTS) and psi(u) = INT al(x) ph(x^-1 u d0 s(x)),   *)
(*      the descent of cbd_bad_descent.ml with the section function 1_dw / c *)
(*      of                                                                   *)
(*      the window dw = {x in H | |det x| = 1 or |j t|} gives, for u in W    *)
(*      with regular norm and every Haar measure nu of the twisted           *)
(*      centralizer tt of u d0: the twisted orbital integral of ph at u d0   *)
(*      is theta(u) / nu(tt meet dw), theta(u) = INT_dw psi(h^-1 u h) d eta  *)
(*      (CBDD_DESCENT_WINDOW; the windows of tt all have the same measure:   *)
(*      CBDD_HAAR_WINDOW).                                                   *)
(*  (2) theta is locally constant (tube lemma) and invariant under           *)
(*      conjugation by H: the descent for the two windows dw and y dw gives  *)
(*      two twisted orbital integrals at the same point, which agree         *)
(*      (CBDD_WINDOW_INTEGRAL_CONJUGATE). Hence theta is constant on the     *)
(*      fibres of (trace, det) of the norm N(u d0) = z u^2 on W (conjugacy   *)
(*      in H by trace and determinant; injectivity of the square),           *)
(*      and by compactness of W it is a function pq of (trace, det)          *)
(*      that is constant on products of closed balls                         *)
(*      (CBDD_LOCALLY_CONSTANT_EXTENSION).                                   *)
(*  (3) f(x) = kap(jm x) / muk(K0) * gl2_euler_poincare_fn rk (z^-1 x), kap  *)
(*      the class function g |-> pq (trace g) (det g) cut off by the tube    *)
(*      (CBDD_GL2_CLASS_FUNCTION). Its orbital integrals: the invariant      *)
(*      multiplier and the central shift (orbscalar.ml), then the two        *)
(*      statements of cbd_bad_eulerpoincare.ml: theta(u) / nu1(window) at    *)
(*      the elliptic c with                                                  *)
(*      the trace and determinant of z u^2, and 0 at the hyperbolic c.       *)
(*  (4) Matching: ARE_MATCHING_ON_REPRESENTATIVES_INTEGRAL with the base     *)
(*      triples (u d0, c0, y0), u in W. The coupled measures give the two    *)
(*      windows the same measure (CBDD_COUPLED_WINDOW). Every elliptic c in  *)
(*      the tube of z is such a norm: the quadratic field embeds and         *)
(*      the square root stays in H (CBDD_QUAT_EMBED_ROOT); the hyperbolic c  *)
(*      are handled by their orbital integrals, which is why the fourth      *)
(*      antecedent of the representatives lemma is needed in integral form.  *)
(*                                                                           *)
(* ARE_MATCHING_ON_REPRESENTATIVES_INTEGRAL is in cbd_bad_orbcalc.ml. The    *)
(* files cbd_bad_descent.ml, cbd_bad_orbcalc.ml and cbd_bad_root.ml are      *)
(* needed for their lemmas CBDOI_* and CBDROOT_* too, cbd_bad_matchreg.ml    *)
(* and cbd_bad_matchcentral.ml for CBDA_RADIUS and CBDB_TEST_FN_TRANSLATE.   *)
(* All names of this file begin with CBDD_.                                  *)
(* ========================================================================= *)

let cbd_bad_matchquat_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_root.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_normclass.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_quat.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_descent.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_orbcalc.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_eulerpoincare.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_slice.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_matchreg.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_matchcentral.ml";;
type_invention_error := true;;

let cbd_bad_matchquat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Facts from a theorem "hyps ==> c1 /\ ... /\ cn": the hypotheses are      *)
(* proved from the assumptions, the abbreviations of the goal are folded     *)
(* into each conjunct separately (so that positions do not move) and the     *)
(* list is passed on.                                                        *)

let CBDD_FOLD_THEN (ttac:thm list -> tactic) : thm_tactic =
  fun th (asl,w) ->
    let abbs = filter (fun a -> is_eq(concl a) && is_var(rand(concl a)))
                      (map snd asl) in
    ttac (map (REWRITE_RULE abbs) (CONJUNCTS th)) (asl,w);;

let CBDD_FACTS_THEN th (ttac:thm list -> tactic) : tactic =
  MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CBDD_FOLD_THEN ttac);;

(* The multiplication of GL2 is the matrix product.                          *)

let CBDD_GL_MUL =
  CONJUNCT2(CONJUNCT2(CONJUNCT2(INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP)));;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Monomorphisms are injective on the carrier.                               *)
(* As theorems, not as assumptions of a goal: an assumption with conclusion  *)
(* x = y is a rewrite rule for every term.                                   *)
(* ------------------------------------------------------------------------- *)

let CBDD_RING_MONOMORPHISM_INJ = prove
 (`!(r:A ring) (r':B ring) (f:A->B) x y.
     ring_monomorphism (r,r') f /\
     x IN ring_carrier r /\ y IN ring_carrier r /\ f x = f y
     ==> x = y`,
  REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]);;

let CBDD_GROUP_MONOMORPHISM_INJ = prove
 (`!(G:A group) (H:B group) (f:A->B) x y.
     group_monomorphism (G,H) f /\
     x IN group_carrier G /\ y IN group_carrier G /\ f x = f y
     ==> x = y`,
  REWRITE_TAC[group_monomorphism] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Test functions: product with a locally constant function.                 *)
(* ------------------------------------------------------------------------- *)

let CBDD_IS_TEST_FN_ON_MUL = prove
 (`!(top:A topology) (k:A->complex) (f:A->complex).
     is_test_fn_on top f /\
     (!g. g IN topspace top
          ==> ?v. open_in top v /\ g IN v /\ !g'. g' IN v ==> k g' = k g)
     ==> is_test_fn_on top (\x. k x * f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_test_fn_on] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "lc")
     (X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC))
   (LABEL_TAC "kc")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
    USE_THEN "lc" (MP_TAC o SPEC `g:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v1:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "kc" (MP_TAC o SPEC `g:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v2:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v1 INTER v2:A->bool` THEN
    ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    EXISTS_TAC `c:A->bool` THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* A function of the positive reals that is invariant under multiplication   *)
(* by q^2 takes on a window {q^k, q^(k+1)} the values at 1 and q.            *)
(* ------------------------------------------------------------------------- *)

let CBDD_ZPOW_SHELLS = prove
 (`!(shl:real->C) q.
     &0 < q /\ (!rho. &0 < rho ==> shl(q pow 2 * rho) = shl rho)
     ==> !k:int. ?e1 e2. (e1 = &1 /\ e2 = q \/ e1 = q /\ e2 = &1) /\
                         shl(q zpow k) = shl e1 /\
                         shl(q zpow (k + &1)) = shl e2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n rho. &0 < rho ==> (shl:real->C)((q pow n) pow 2 * rho) = shl rho`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[real_pow; REAL_POW_ONE; REAL_MUL_LID]; ALL_TAC] THEN
    X_GEN_TAC `rho:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(q pow (SUC n)) pow 2 * rho = q pow 2 * ((q pow n) pow 2 * rho)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_pow; REAL_POW_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (q pow n) pow 2 * rho` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:int rho. &0 < rho ==> (shl:real->C)((q zpow i) pow 2 * rho) = shl rho`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN X_GEN_TAC `rho:real` THEN DISCH_TAC THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `i:int` INT_IMAGE) THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`m:num`; `inv(q pow m) pow 2 * rho`]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_INV_EQ];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(q pow m = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  X_GEN_TAC `k:int` THEN
  MP_TAC(SPECL [`q:real`; `--k:int`] CBDOI_ZPOW_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:int` (X_CHOOSE_THEN `k2:int`
   (X_CHOOSE_THEN `e1:real` (X_CHOOSE_THEN `e2:real`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  SUBGOAL_THEN
   `inv(q zpow --k) = q zpow k /\ q / q zpow --k = q zpow (k + &1)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_LT_IMP_NZ; REAL_ZPOW_NEG;
                 REAL_INV_INV; real_div; REAL_ZPOW_1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MAP_EVERY EXISTS_TAC [`e1:real`; `e2:real`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN (CONJUNCTS_THEN SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* Injectivity of x |-> x rpow c on the nonnegative reals.                   *)
(* ------------------------------------------------------------------------- *)

let CBDD_RPOW_INJ = prove
 (`!x y c. &0 <= x /\ &0 <= y /\ &0 < c /\ x rpow c = y rpow c ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `c:real`; `inv c:real`] RPOW_RPOW) THEN
  MP_TAC(SPECL [`y:real`; `c:real`; `inv c:real`] RPOW_RPOW) THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; RPOW_POW; REAL_POW_1] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniform constancy on a compact set: a locally constant function th on a   *)
(* compact set w that is constant on the fibres {gd = 0} of a continuous     *)
(* ultrametric gauge gd is constant on the sets gd <= e for some e > 0.      *)
(* ------------------------------------------------------------------------- *)

let CBDD_COMPACT_UNIFORM_CONSTANT = prove
 (`!(top:A topology) (w:A->bool) (gd:A->A->real) (th:A->C).
     compact_in top w /\
     (!u. u IN w ==> gd u u = &0) /\
     (!u u' u''. u IN w /\ u' IN w /\ u'' IN w
                 ==> gd u u'' <= max (gd u u') (gd u' u'')) /\
     (!u. u IN w
          ==> continuous_map (subtopology top w,euclideanreal) (gd u)) /\
     (!u. u IN w
          ==> ?v. open_in top v /\ u IN v /\
                  !u'. u' IN v /\ u' IN w ==> th u' = th u) /\
     (!u u'. u IN w /\ u' IN w /\ gd u u' <= &0 ==> th u = th u')
     ==> ?e. &0 < e /\
             !u u'. u IN w /\ u' IN w /\ gd u u' <= e ==> th u = th u'`,
  REPEAT GEN_TAC THEN INTRO_TAC "cw d0 dt dc lc sep" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  SUBGOAL_THEN `topspace(subtopology top (w:A->bool)) = w` ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
    UNDISCH_TAC `(w:A->bool) SUBSET topspace top` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN w
          ==> ?e. &0 < e /\
                  !u'. u' IN w /\ (gd:A->A->real) u u' <= e
                       ==> (th:A->C) u' = th u`
  MP_TAC THENL
   [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    ABBREV_TAC `b = {u':A | u' IN w /\ ~((th:A->C) u' = th u)}` THEN
    SUBGOAL_THEN
     `!x:A. x IN b <=> x IN w /\ ~((th:A->C) x = th u)`
    (LABEL_TAC "inb") THENL
     [EXPAND_TAC "b" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_CASES_TAC `b:A->bool = {}` THENL
     [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
      X_GEN_TAC `u':A` THEN STRIP_TAC THEN
      UNDISCH_TAC `b:A->bool = {}` THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
      DISCH_THEN(MP_TAC o SPEC `u':A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:A->bool) SUBSET w` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `compact_in top (b:A->bool)` ASSUME_TAC THENL
     [SUBGOAL_THEN `compact_in (subtopology top (w:A->bool)) b` MP_TAC THENL
       [MATCH_MP_TAC CLOSED_IN_COMPACT_SPACE THEN
        ASM_SIMP_TAC[COMPACT_SPACE_SUBTOPOLOGY] THEN
        ASM_REWRITE_TAC[closed_in] THEN
        ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
        X_GEN_TAC `x:A` THEN ASM_REWRITE_TAC[IN_DIFF] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        USE_THEN "lc" (MP_TAC o SPEC `x:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `v INTER w:A->bool` THEN
        ASM_REWRITE_TAC[IN_INTER; SUBSET; IN_DIFF] THEN CONJ_TAC THENL
         [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC `v:A->bool` THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        SIMP_TAC[COMPACT_IN_SUBTOPOLOGY]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`top:A topology`; `(gd:A->A->real) u`; `b:A->bool`]
      CONTINUOUS_MAP_ATTAINS_INF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
      EXISTS_TAC `w:A->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < (gd:A->A->real) u x0` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      USE_THEN "sep" (MP_TAC o SPECL [`u:A`; `x0:A`]) THEN
      UNDISCH_TAC `(x0:A) IN b` THEN
      USE_THEN "inb" (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `(gd:A->A->real) u x0 <= &0` THEN
      UNDISCH_TAC `(u:A) IN w` THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `(gd:A->A->real) u x0 / &2` THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    X_GEN_TAC `u':A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(u':A) IN b` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u':A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `ef:A->real` THEN DISCH_THEN(LABEL_TAC "ef") THEN
  ABBREV_TAC
   `vo = \u:A. {x:A | x IN topspace(subtopology top w) /\
                     (gd:A->A->real) u x IN {t | t < ef u}}` THEN
  SUBGOAL_THEN
   `!u x:A. x IN vo u <=> x IN w /\ (gd:A->A->real) u x < ef u`
  (LABEL_TAC "inv") THENL
   [EXPAND_TAC "vo" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (subtopology top (w:A->bool)) w` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL]; ALL_TAC] THEN
  REWRITE_TAC[compact_in] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (vo:A->A->bool) w` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN EXPAND_TAC "vo" THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclideanreal` THEN
      ASM_SIMP_TAC[ETA_AX; GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_LT];
      REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `u:A` THEN DISCH_TAC THEN EXISTS_TAC `u:A` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[CONJ_ASSOC] THEN REWRITE_TAC[FINITE_SUBSET_IMAGE] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ff:(A->bool)->bool`; `k:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  ASM_CASES_TAC `k:A->bool = {}` THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    REPEAT STRIP_TAC THEN
    USE_THEN "cov" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (ef:A->real) k` INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
  ABBREV_TAC `e = inf(IMAGE (ef:A->real) k)` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u0:A` STRIP_ASSUME_TAC) (LABEL_TAC "le")) THEN
  EXISTS_TAC `e:real` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "ef" (MP_TAC o SPEC `u0:A`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(u0:A) IN k` THEN UNDISCH_TAC `(k:A->bool) SUBSET w` THEN
      SET_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u1:A`; `u2:A`] THEN STRIP_TAC THEN
  USE_THEN "cov" (MP_TAC o SPEC `u1:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:A) IN w` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A) IN k` THEN UNDISCH_TAC `(k:A->bool) SUBSET w` THEN
    SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "ef" (MP_TAC o SPEC `u:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eu")) THEN
  USE_THEN "le" (MP_TAC o SPEC `u:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(th:A->C) u1 = th u /\ th u2 = th u`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN USE_THEN "eu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "dt" (MP_TAC o SPECL [`u:A`; `u1:A`; `u2:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The metric of an absolute value, with the distance unfolded.              *)
(* ------------------------------------------------------------------------- *)

let CBDD_ABSOLUTE_VALUE_METRIC = prove
 (`!(k:A ring) (f:A->real).
     field k /\ absolute_value k f
     ==> mspace(absolute_value_metric k f) = ring_carrier k /\
         (!x y. mdist(absolute_value_metric k f) (x,y) = f(ring_sub k x y))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Extension of a locally constant function through two continuous maps      *)
(* into a field with a nonarchimedean absolute value: if th is locally       *)
(* constant on the compact set w and constant on the fibres of (tn,dn),      *)
(* there are a function pq of two field elements and e > 0 with              *)
(* pq (tn u) (dn u) = th u on w and pq constant on the products of two       *)
(* closed balls of radius e.                                                 *)
(* ------------------------------------------------------------------------- *)

let CBDD_LOCALLY_CONSTANT_EXTENSION = prove
 (`!(top:A topology) (k:B ring) (f:B->real) (w:A->bool)
    (tn:A->B) (dn:A->B) (th:A->C).
     field k /\ nonarchimedean_absolute_value k f /\
     compact_in top w /\
     continuous_map
      (subtopology top w,mtopology(absolute_value_metric k f)) tn /\
     continuous_map
      (subtopology top w,mtopology(absolute_value_metric k f)) dn /\
     (!u. u IN w
          ==> ?v. open_in top v /\ u IN v /\
                  !u'. u' IN v /\ u' IN w ==> th u' = th u) /\
     (!u u'. u IN w /\ u' IN w /\ tn u = tn u' /\ dn u = dn u'
             ==> th u = th u')
     ==> ?pq e. &0 < e /\
                (!u. u IN w ==> pq (tn u) (dn u) = th u) /\
                (!a b a' b'.
                    a IN ring_carrier k /\ b IN ring_carrier k /\
                    a' IN ring_carrier k /\ b' IN ring_carrier k /\
                    f(ring_sub k a a') <= e /\ f(ring_sub k b b') <= e
                    ==> pq a b = pq a' b')`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld na cw ct cd lc fib" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `(!x:B. x IN ring_carrier k ==> &0 <= (f:B->real) x) /\
    (!x:B. x IN ring_carrier k /\ f x = &0 ==> x = ring_0 k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "zer")) THENL
   [UNDISCH_TAC `absolute_value (k:B ring) f` THEN
    REWRITE_TAC[absolute_value] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `f:B->real`] CBDD_ABSOLUTE_VALUE_METRIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  SUBGOAL_THEN `topspace(subtopology top (w:A->bool)) = w` ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
    UNDISCH_TAC `(w:A->bool) SUBSET topspace top` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!u:A. u IN w ==> (tn:A->B) u IN ring_carrier k) /\
    (!u:A. u IN w ==> (dn:A->B) u IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ct" (MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE);
      USE_THEN "cd" (MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE)]
    THEN ASM_REWRITE_TAC[TOPSPACE_MTOPOLOGY; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  (* the ultrametric inequality in the form used below *)
  SUBGOAL_THEN
   `!x y z e. x IN ring_carrier k /\ y IN ring_carrier k /\
              z IN ring_carrier k /\
              (f:B->real)(ring_sub k x y) <= e /\ f(ring_sub k y z) <= e
              ==> f(ring_sub k x z) <= e`
  (LABEL_TAC "um") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k (x:B) z = ring_add k (ring_sub k x y) (ring_sub k y z)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(z:B) IN ring_carrier k` THEN
      UNDISCH_TAC `(y:B) IN ring_carrier k` THEN
      UNDISCH_TAC `(x:B) IN ring_carrier k` THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC CBDROOT_NA_ADD THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k
          ==> (f:B->real)(ring_sub k x y) = f(ring_sub k y x)`
  (LABEL_TAC "sym") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub k (x:B) y = ring_neg k (ring_sub k y x)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(y:B) IN ring_carrier k` THEN
      UNDISCH_TAC `(x:B) IN ring_carrier k` THEN CONV_TAC RING_RULE;
      MATCH_MP_TAC ABSOLUTE_VALUE_NEG THEN ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  ABBREV_TAC
   `gd = \u u':A. max ((f:B->real)(ring_sub k (tn u) (tn u')))
                      (f(ring_sub k ((dn:A->B) u) (dn u')))` THEN
  SUBGOAL_THEN
   `!u u':A. (gd:A->A->real) u u' =
             max ((f:B->real)(ring_sub k ((tn:A->B) u) (tn u')))
                 (f(ring_sub k ((dn:A->B) u) (dn u')))`
  (LABEL_TAC "gd") THENL [EXPAND_TAC "gd" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `w:A->bool`; `gd:A->A->real`;
                 `th:A->C`] CBDD_COMPACT_UNIFORM_CONSTANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL] THEN
      SUBGOAL_THEN `(f:B->real)(ring_0 k) = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; REAL_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`u:A`; `u':A`; `u'':A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `a <= max p1 p2 /\ c <= max q1 q2
        ==> max a c <= max (max p1 q1) (max p2 q2)`) THEN
      CONJ_TAC THEN USE_THEN "um" MATCH_MP_TAC THENL
       [EXISTS_TAC `(tn:A->B) u'`; EXISTS_TAC `(dn:A->B) u'`] THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(gd:A->A->real) u =
        \u'. max (mdist (absolute_value_metric k f) ((tn:A->B) u,tn u'))
                 (mdist (absolute_value_metric k f) ((dn:A->B) u,dn u'))`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_MDIST THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_MTOPOLOGY] THEN
      ASM_SIMP_TAC[ETA_AX];
      MAP_EVERY X_GEN_TAC [`u:A`; `u':A`] THEN STRIP_TAC THEN
      USE_THEN "fib" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(f:B->real)(ring_sub k ((tn:A->B) u) (tn u')) = &0 /\
        (f:B->real)(ring_sub k ((dn:A->B) u) (dn u')) = &0`
      MP_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH
         `&0 <= a /\ &0 <= b /\ max a b <= &0 ==> a = &0 /\ b = &0`) THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THEN USE_THEN "pos" MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_sub k ((tn:A->B) u) (tn u') = ring_0 k /\
        ring_sub k ((dn:A->B) u) (dn u') = ring_0 k`
      MP_TAC THENL
       [CONJ_TAC THEN USE_THEN "zer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_SUB_EQ_0]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "uc"))) THEN
  EXISTS_TAC
   `\a b. (th:A->C)(@u:A. u IN w /\
                         (f:B->real)(ring_sub k ((tn:A->B) u) a) <= e /\
                         f(ring_sub k ((dn:A->B) u) b) <= e)` THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    USE_THEN "uc" MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `?u1:A. u1 IN w /\
             (f:B->real)(ring_sub k ((tn:A->B) u1) (tn u)) <= e /\
             f(ring_sub k ((dn:A->B) u1) (dn u)) <= e`
    MP_TAC THENL
     [EXISTS_TAC `u:A` THEN ASM_SIMP_TAC[RING_SUB_REFL] THEN
      SUBGOAL_THEN `(f:B->real)(ring_0 k) = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC
     `u2 = @u1:A. u1 IN w /\
                  (f:B->real)(ring_sub k ((tn:A->B) u1) (tn u)) <= e /\
                  f(ring_sub k ((dn:A->B) u1) (dn u)) <= e` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `a':B`; `b':B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:B->real)(ring_sub k a' a) <= e /\ f(ring_sub k b' b) <= e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "sym" (MP_TAC o SPECL [`a':B`; `a:B`]);
      USE_THEN "sym" (MP_TAC o SPECL [`b':B`; `b:B`])] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC `(u:A) IN w` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(tn:A->B) u IN ring_carrier k /\ (dn:A->B) u IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  BINOP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  USE_THEN "um" MATCH_MP_TAC THENL
   [EXISTS_TAC `a:B`; EXISTS_TAC `a':B`;
    EXISTS_TAC `b:B`; EXISTS_TAC `b':B`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Haar measures of closed subgroups of a group with a countable basis of    *)
(* compact open subgroups; closed subgroups of GL_N of a field with a        *)
(* nonarchimedean absolute value and compact unit ball.                      *)
(* ------------------------------------------------------------------------- *)

let CBDD_HAAR_MEASURE_CLOSED_SUBGROUP = prove
 (`!(G:A group) (top:A topology) (u:num->A->bool) (h:A->bool).
     topological_group G top /\ hausdorff_space top /\
     second_countable top /\
     (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n)) /\
     (!n. u(SUC n) SUBSET u n) /\
     (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v) /\
     h subgroup_of G /\ closed_in top h
     ==> ?m. haar_measure (subgroup_generated G h) (subtopology top h) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated G (h:A->bool)`; `subtopology top (h:A->bool)`;
    `\n:num. (u n:A->bool) INTER h`] HAAR_MEASURE_INDEX_CONTENT) THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP; HAUSDORFF_SPACE_SUBTOPOLOGY;
               SECOND_COUNTABLE_SUBTOPOLOGY] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
                 SUBGROUP_OF_INTER; INTER_SUBSET;
                 COMPACT_IN_SUBTOPOLOGY; COMPACT_INTER_CLOSED_IN] THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `(u:num->A->bool) n` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN SET_TAC[];
    X_GEN_TAC `v:A->bool` THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SET_TAC[]]);;

let CBDD_GL_CLOSED_SUBGROUP_HAAR_EXISTS = prove
 (`!(l:B ring) (f:B->real) (h:B^N^N->bool).
     field l /\ nonarchimedean_absolute_value l f /\
     second_countable (mtopology(absolute_value_metric l f)) /\
     compact_in (mtopology(absolute_value_metric l f))
                (mcball (absolute_value_metric l f) (ring_0 l,&1)) /\
     h subgroup_of general_linear_group l /\
     closed_in (general_linear_topology l
                 (mtopology(absolute_value_metric l f))) h
     ==> ?m. haar_measure (subgroup_generated (general_linear_group l) h)
              (subtopology (general_linear_topology l
                 (mtopology(absolute_value_metric l f))) h) m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`l:B ring`; `f:B->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDD_HAAR_MEASURE_CLOSED_SUBGROUP THEN
  EXISTS_TAC
   `\n. {g:B^N^N | g IN group_carrier(general_linear_group (l:B ring)) /\
              !i j. 1 <= i /\ i <= dimindex(:N) /\
                    1 <= j /\ j <= dimindex(:N)
                    ==> (f:B->real)(ring_sub l (g$i$j)
                                     ((ring_matrix_1 l:B^N^N)$i$j)) <=
                        inv(&2) pow (n + 1)}` THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY];
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_COMPACT_OPEN_SUBGROUP THEN
    EXISTS_TAC `inv(&2) pow (n + 1)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_1_LT THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ARITH_TAC];
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow (SUC n + 1)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ARITH_TAC;
    X_GEN_TAC `v:B^N^N->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `f:B->real`; `v:B^N^N->bool`]
      GENERAL_LINEAR_ABSOLUTE_VALUE_BALL_NEIGHBOURHOOD_BASE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `group_id (general_linear_group l:(B^N^N)group) IN v` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`inv(&2)`; `e:real`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `n:num` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET (v:A->bool) ==> t SUBSET s ==> t SUBSET v`)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B^N^N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow (n + 1)` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&2) pow n` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Windows of a multiplicative gauge dv on a subgroup tt with Haar measure   *)
(* nu: if a in tt has dv a = q^2, the sets {dv = q^k or q^(k+1)} all have    *)
(* the measure of the window {dv = 1 or q} (the abstract form of             *)
(* CBDOI_ELLIPTIC_WINDOW).                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDD_HAAR_WINDOW = prove
 (`!(G:A group) (top:A topology) (tt:A->bool) (nu:A measure_space)
    (dv:A->real) (a:A) (q:real).
     topological_group G top /\ tt subgroup_of G /\
     haar_measure (subgroup_generated G tt) (subtopology top tt) nu /\
     (!x y. x IN tt /\ y IN tt ==> dv(group_mul G x y) = dv x * dv y) /\
     a IN tt /\ dv a = q pow 2 /\ &0 < q /\ ~(q = &1) /\
     (!rho. closed_in top {x | x IN tt /\ dv x = rho}) /\
     compact_in top {x | x IN tt /\ (dv x = &1 \/ dv x = q)}
     ==> !k:int.
           {x | x IN tt /\ (dv x = q zpow k \/ dv x = q zpow (k + &1))}
           IN measure_finite nu /\
           measure_value nu
            {x | x IN tt /\ (dv x = q zpow k \/ dv x = q zpow (k + &1))} =
           measure_value nu {x | x IN tt /\ (dv x = &1 \/ dv x = q)}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "tg sub haar mul a da q0 q1 cl cw" THEN
  CBDOI_FACTS_TAC
   (ISPECL [`G:A group`; `top:A topology`; `tt:A->bool`;
            `nu:A measure_space`] CBDOI_HAAR_SUBGROUP_FACTS) [1; 3; 6] THEN
  SUBGOAL_THEN
   `(!x:A. x IN tt ==> x IN group_carrier G) /\
    (!x:A. x IN tt ==> group_inv G x IN tt) /\
    (!x y:A. x IN tt /\ y IN tt ==> group_mul G x y IN tt)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(tt:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `lv = \r:real. {x:A | x IN tt /\ (dv:A->real) x = r}` THEN
  SUBGOAL_THEN
   `!r (x:A). x IN lv r <=> x IN tt /\ (dv:A->real) x = r`
  (LABEL_TAC "inL") THENL
   [EXPAND_TAC "lv" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. closed_in top ((lv:real->A->bool) r)`
  (LABEL_TAC "lcl") THENL
   [GEN_TAC THEN EXPAND_TAC "lv" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  (* the shift by a *)
  SUBGOAL_THEN
   `!r. (lv:real->A->bool) (q pow 2 * r) = left_coset G a (lv r)`
  (LABEL_TAC "shift") THENL
   [X_GEN_TAC `r:real` THEN
    REWRITE_TAC[EXTENSION; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `group_mul G (group_inv G a) (x:A)` THEN
      SUBGOAL_THEN
       `group_mul G a (group_mul G (group_inv G a) x) = x:A`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `(a:A) IN group_carrier G /\ (x:A) IN group_carrier G`
        MP_TAC THENL [ASM_SIMP_TAC[]; GROUP_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G (group_inv G a) (x:A) IN tt` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "mul" (MP_TAC o SPECL
       [`a:A`; `group_mul G (group_inv G a) (x:A)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < q pow 2` THEN CONV_TAC REAL_FIELD;
      DISCH_THEN(X_CHOOSE_THEN `y:A`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. &0 < r
        ==> (((lv:real->A->bool) (q pow 2 * r) IN measure_finite nu),
             measure_value nu (lv (q pow 2 * r))) =
            ((lv r IN measure_finite nu),measure_value nu (lv r))`
  (LABEL_TAC "shm") THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
    MP_TAC(ISPECL
     [`subgroup_generated G (tt:A->bool)`; `nu:A measure_space`; `a:A`;
      `(lv:real->A->bool) r`] LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 LEFT_COSET_SUBGROUP_GENERATED] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* the two pieces of the window {1, q} *)
  SUBGOAL_THEN
   `!e. e = &1 \/ e = q ==> (lv:real->A->bool) e IN measure_finite nu`
  (LABEL_TAC "pc") THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
      EXISTS_TAC `{x:A | x IN tt /\ ((dv:A->real) x = &1 \/ dv x = q)}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN SIMP_TAC[];
      ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r1 r2. ~(r1 = r2) ==> DISJOINT ((lv:real->A->bool) r1) (lv r2)`
  (LABEL_TAC "dj") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r1 r2. {x:A | x IN tt /\ ((dv:A->real) x = r1 \/ dv x = r2)} =
            lv r1 UNION lv r2`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  X_GEN_TAC `k:int` THEN
  MP_TAC(ISPECL
   [`\r. (((lv:real->A->bool) r IN measure_finite nu),
          measure_value nu (lv r))`; `q:real`] CBDD_ZPOW_SHELLS) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "q0" ACCEPT_TAC; USE_THEN "shm" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:int`) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` (X_CHOOSE_THEN `e2:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "ee")
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "f1") ASSUME_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "f2") ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(e1 = &1 \/ e1 = q) /\ (e2 = &1 \/ e2 = q)`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [USE_THEN "ee" MP_TAC THEN CONV_TAC TAUT; ALL_TAC] THEN
  REMOVE_THEN "f1" (fun f1 -> REMOVE_THEN "f2" (fun f2 ->
    SUBGOAL_THEN
     `(lv:real->A->bool) (q zpow k) IN measure_finite nu /\
      lv (q zpow (k + &1)) IN measure_finite nu /\
      lv (&1) IN measure_finite nu /\ lv q IN measure_finite nu`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[f1; f2] THEN ASM_SIMP_TAC[]; ALL_TAC])) THEN
  SUBGOAL_THEN `~(q zpow k = q zpow (k + &1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_LT_IMP_NZ; REAL_ZPOW_1] THEN
    SUBGOAL_THEN `&0 < q zpow k` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_ZPOW_LT]; ALL_TAC] THEN
    UNDISCH_TAC `~(q = &1)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nu:A measure_space`; `(lv:real->A->bool) (q zpow k)`;
    `(lv:real->A->bool) (q zpow (k + &1))`] MEASURE_VALUE_DISJOINT_UNION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`nu:A measure_space`; `(lv:real->A->bool) (&1)`;
    `(lv:real->A->bool) q`] MEASURE_VALUE_DISJOINT_UNION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "dj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ee" (DISJ_CASES_THEN (CONJUNCTS_THEN SUBST1_TAC)) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The descent with the section function 1_dw / c of a window dw.            *)
(* ------------------------------------------------------------------------- *)

let CBDD_DESCENT_WINDOW = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space) (hh:A->bool)
    (et:A measure_space) (d0:A) (ph:A->complex) (al:A->real) (yy:A->bool)
    (tt:A->bool) (nu:A measure_space) (u0:A) (dw:A->bool) (c:real).
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
     haar_measure G top mu /\
     hh subgroup_of G /\ closed_in top hh /\
     haar_measure (subgroup_generated G hh) (subtopology top hh) et /\
     d0 IN group_carrier G /\ hh SUBSET twisted_centralizer G s d0 /\
     is_test_fn_on top ph /\
     (!x. &0 <= al x) /\ is_test_fn_on top (\x. Cx(al x)) /\
     yy SUBSET group_carrier G /\
     (!h y. h IN hh /\ y IN yy ==> group_mul G h y IN yy) /\
     (!x. x IN yy
          ==> measure_real_integral et
                (\h. al(group_mul G (group_inv G h) x)) = &1) /\
     tt subgroup_of G /\ tt SUBSET hh /\ closed_in top tt /\
     haar_measure (subgroup_generated G tt) (subtopology top tt) nu /\
     u0 IN hh /\
     (!x. x IN group_carrier G /\
          ~(ph(group_mul G (group_inv G x)
                 (group_mul G (group_mul G u0 d0) (s x))) = Cx(&0))
          ==> x IN yy) /\
     dw SUBSET hh /\ compact_in top dw /\
     open_in (subtopology top hh) dw /\ &0 < c /\
     (!x. x IN hh
          ==> {t | t IN tt /\ group_mul G t x IN dw} IN measure_finite nu /\
              measure_value nu {t | t IN tt /\ group_mul G t x IN dw} = c)
     ==> is_twisted_orbital_integral_on G top s (group_mul G u0 d0) mu nu ph
           (Cx(inv c) *
            measure_integral et
             (\h. (if h IN dw then &1 else &0) %
                  measure_integral mu
                   (\x. al x %
                        ph(group_mul G (group_inv G x)
                            (group_mul G
                              (group_mul G
                                (group_mul G (group_inv G h)
                                   (group_mul G u0 h)) d0)
                              (s x))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `s:A->A`; `mu:A measure_space`;
    `hh:A->bool`; `et:A measure_space`; `d0:A`; `ph:A->complex`;
    `al:A->real`; `yy:A->bool`; `tt:A->bool`; `nu:A measure_space`;
    `u0:A`; `\h:A. if h IN dw then inv c else &0`]
   DESCENT_TWISTED_ORBITAL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CBDOI_FACTS_TAC
     (ISPECL [`G:A group`; `top:A topology`; `tt:A->bool`;
              `nu:A measure_space`] CBDOI_HAAR_SUBGROUP_FACTS) [1] THEN
    SUBGOAL_THEN `topspace(subtopology top (hh:A->bool)) = hh`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TOPSPACE_SUBTOPOLOGY_SUBSET THEN
      ASM_SIMP_TAC[CLOSED_IN_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `closed_in (subtopology top (hh:A->bool)) dw`
    ASSUME_TAC THENL
     [REWRITE_TAC[CLOSED_IN_SUBTOPOLOGY] THEN EXISTS_TAC `dw:A->bool` THEN
      ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
      UNDISCH_TAC `(dw:A->bool) SUBSET hh` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(inv c = &0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    REWRITE_TAC[section_fn_on] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_LE_REFL];
      MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
      MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
      ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
      SUBGOAL_THEN `open_in (subtopology top (hh:A->bool)) hh`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        REWRITE_TAC[OPEN_IN_TOPSPACE];
        ALL_TAC] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(x:A) IN dw` THENL
       [EXISTS_TAC `dw:A->bool` THEN ASM_SIMP_TAC[];
        EXISTS_TAC `hh DIFF dw:A->bool` THEN
        ASM_SIMP_TAC[OPEN_IN_DIFF; IN_DIFF]];
      SUBGOAL_THEN
       `{x:A | ~((if x IN dw then inv c else &0) = &0)} = dw`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN; COMPACT_IN_SUBTOPOLOGY]];
      X_GEN_TAC `x:A` THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`nu:A measure_space`;
        `{t:A | t IN tt /\ group_mul G t x IN dw}`;
        `inv c:real`] MEASURE_REAL_INTEGRAL_INDICATOR_CONST) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
       `(!x:A. x IN measure_carrier m ==> f x = g x)
        ==> measure_real_integral m f = measure_real_integral m g`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The window integral of a test function psi on hh along conjugation:       *)
(* locally constant in u, and its left translate.                            *)
(* ------------------------------------------------------------------------- *)

let CBDD_WINDOW_INTEGRAL_LOCALLY_CONSTANT = prove
 (`!(G:A group) (top:A topology) (hh:A->bool) (et:A measure_space)
    (dw:A->bool) (psi:A->complex).
     topological_group G top /\ hh subgroup_of G /\
     dw SUBSET hh /\ compact_in top dw /\
     is_test_fn_on (subtopology top hh) psi
     ==> !u0. u0 IN hh
              ==> ?v. open_in top v /\ u0 IN v /\
                      !u. u IN v /\ u IN hh
                          ==> measure_integral et
                               (\h. (if h IN dw then &1 else &0) %
                                    psi(group_mul G (group_inv G h)
                                         (group_mul G u h))) =
                              measure_integral et
                               (\h. (if h IN dw then &1 else &0) %
                                    psi(group_mul G (group_inv G h)
                                         (group_mul G u0 h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u0:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `topspace(subtopology top (hh:A->bool)) = hh` ASSUME_TAC THENL
   [MATCH_MP_TAC TOPSPACE_SUBTOPOLOGY_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `hh:A->bool`]
    TOPOLOGICAL_GROUP_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subtopology top (hh:A->bool)`; `subtopology top (hh:A->bool)`;
    `subtopology top (hh:A->bool)`; `dw:A->bool`;
    `\h u:A. group_mul G (group_inv G h) (group_mul G u h)`;
    `psi:A->complex`; `u0:A`] CBDOI_TUBE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated G (hh:A->bool)`; `subtopology top (hh:A->bool)`;
        `prod_topology (subtopology top (hh:A->bool))
                       (subtopology top (hh:A->bool))`;
        `\z:A#A. group_inv (subgroup_generated G (hh:A->bool)) (FST z)`;
        `\z:A#A. group_mul (subgroup_generated G (hh:A->bool))
                   (SND z) (FST z)`] CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subgroup_generated G (hh:A->bool)`;
          `subtopology top (hh:A->bool)`;
          `prod_topology (subtopology top (hh:A->bool))
                         (subtopology top (hh:A->bool))`;
          `FST:A#A->A`] CONTINUOUS_MAP_GROUP_INV) THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; CONTINUOUS_MAP_FST];
        MP_TAC(ISPECL
         [`subgroup_generated G (hh:A->bool)`;
          `subtopology top (hh:A->bool)`;
          `prod_topology (subtopology top (hh:A->bool))
                         (subtopology top (hh:A->bool))`;
          `SND:A#A->A`; `FST:A#A->A`] CONTINUOUS_MAP_GROUP_MUL) THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; CONTINUOUS_MAP_FST;
                        CONTINUOUS_MAP_SND]];
      UNDISCH_TAC `is_test_fn_on (subtopology top (hh:A->bool))
                     (psi:A->complex)` THEN
      ASM_REWRITE_TAC[is_test_fn_on] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[OPEN_IN_SUBTOPOLOGY; LEFT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:A->bool`; `v:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[VECTOR_MUL_LZERO] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDD_WINDOW_INTEGRAL_TRANSLATE = prove
 (`!(G:A group) (top:A topology) (hh:A->bool) (et:A measure_space)
    (dw:A->bool) (psi:A->complex) (y:A) (u:A).
     hh subgroup_of G /\
     haar_measure (subgroup_generated G hh) (subtopology top hh) et /\
     y IN hh /\ u IN hh
     ==> measure_integral et
          (\h. (if group_mul G (group_inv G y) h IN dw then &1 else &0) %
               psi(group_mul G (group_inv G h) (group_mul G u h))) =
         measure_integral et
          (\h. (if h IN dw then &1 else &0) %
               psi(group_mul G (group_inv G h)
                    (group_mul G
                      (group_mul G (group_inv G y) (group_mul G u y)) h)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (hh:A->bool)`;
                 `subtopology top (hh:A->bool)`; `et:A measure_space`]
    CBDOI_HAAR_MEASURE_FACTS) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `y:A` (el 5 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN hh ==> x IN group_carrier G) /\
    (!x y:A. x IN hh /\ y IN hh ==> group_mul G x y IN hh)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(hh:A->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\h:A. group_mul G y h`; `hh:A->bool`; `et:A measure_space`;
    `\h:A. (if group_mul G (group_inv G y) h IN dw then &1 else &0) %
           (psi:A->complex)(group_mul G (group_inv G h) (group_mul G u h))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x:A. x IN measure_carrier m ==> (f:A->complex) x = g x)
    ==> measure_integral m f = measure_integral m g`) THEN
  ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `h:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G y) (group_mul G y h) = h:A /\
    group_mul G (group_inv G (group_mul G y h))
                (group_mul G u (group_mul G y h)) =
    group_mul G (group_inv G h)
      (group_mul G (group_mul G (group_inv G y) (group_mul G u y)) h)`
   (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(y:A) IN group_carrier G /\ (u:A) IN group_carrier G /\
    (h:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The window integral is invariant under conjugation of u0 by y in hh when  *)
(* the windows dw and y dw both have the section property and twisted        *)
(* orbital integrals at u0 d0 are unique: the descent for the two windows    *)
(* gives two twisted orbital integrals at the same point.                    *)
(* ------------------------------------------------------------------------- *)

let CBDD_WINDOW_INTEGRAL_CONJUGATE = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space) (hh:A->bool)
    (et:A measure_space) (d0:A) (ph:A->complex) (al:A->real) (yy:A->bool)
    (tt:A->bool) (nu:A measure_space) (u0:A) (dw:A->bool) (c:real) (y:A).
     topological_group G top /\ hausdorff_space top /\
     locally_compact_space top /\ second_countable top /\
     group_homomorphism (G,G) s /\ continuous_map (top,top) s /\
     haar_measure G top mu /\
     hh subgroup_of G /\ closed_in top hh /\
     haar_measure (subgroup_generated G hh) (subtopology top hh) et /\
     d0 IN group_carrier G /\ hh SUBSET twisted_centralizer G s d0 /\
     is_test_fn_on top ph /\
     (!x. &0 <= al x) /\ is_test_fn_on top (\x. Cx(al x)) /\
     yy SUBSET group_carrier G /\
     (!h y. h IN hh /\ y IN yy ==> group_mul G h y IN yy) /\
     (!x. x IN yy
          ==> measure_real_integral et
                (\h. al(group_mul G (group_inv G h) x)) = &1) /\
     tt subgroup_of G /\ tt SUBSET hh /\ closed_in top tt /\
     haar_measure (subgroup_generated G tt) (subtopology top tt) nu /\
     u0 IN hh /\
     (!x. x IN group_carrier G /\
          ~(ph(group_mul G (group_inv G x)
                 (group_mul G (group_mul G u0 d0) (s x))) = Cx(&0))
          ==> x IN yy) /\
     dw SUBSET hh /\ compact_in top dw /\
     open_in (subtopology top hh) dw /\ &0 < c /\ y IN hh /\
     (!x. x IN hh
          ==> {t | t IN tt /\ group_mul G t x IN dw} IN measure_finite nu /\
              measure_value nu {t | t IN tt /\ group_mul G t x IN dw} = c) /\
     (!x. x IN hh
          ==> {t | t IN tt /\
                   group_mul G (group_inv G y) (group_mul G t x) IN dw}
              IN measure_finite nu /\
              measure_value nu
               {t | t IN tt /\
                    group_mul G (group_inv G y) (group_mul G t x) IN dw} =
              c) /\
     (!v1 v2. is_twisted_orbital_integral_on G top s (group_mul G u0 d0)
                mu nu ph v1 /\
              is_twisted_orbital_integral_on G top s (group_mul G u0 d0)
                mu nu ph v2
              ==> v1 = v2)
     ==> measure_integral et
          (\h. (if h IN dw then &1 else &0) %
               measure_integral mu
                (\x. al x %
                     ph(group_mul G (group_inv G x)
                         (group_mul G
                           (group_mul G
                             (group_mul G (group_inv G h)
                               (group_mul G
                                 (group_mul G (group_inv G y)
                                    (group_mul G u0 y)) h)) d0)
                           (s x))))) =
         measure_integral et
          (\h. (if h IN dw then &1 else &0) %
               measure_integral mu
                (\x. al x %
                     ph(group_mul G (group_inv G x)
                         (group_mul G
                           (group_mul G
                             (group_mul G (group_inv G h)
                                (group_mul G u0 h)) d0)
                           (s x)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `psi = \u:A. measure_integral mu
                 (\x:A. al x %
                        (ph:A->complex)(group_mul G (group_inv G x)
                            (group_mul G (group_mul G u d0) (s x))))` THEN
  SUBGOAL_THEN
   `!u:A. measure_integral mu
           (\x:A. al x %
                  (ph:A->complex)(group_mul G (group_inv G x)
                      (group_mul G (group_mul G u d0) (s x)))) =
          (psi:A->complex) u`
  (LABEL_TAC "psi") THENL
   [EXPAND_TAC "psi" THEN REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "psi" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(!x:A. x IN hh ==> x IN group_carrier G) /\
    (!x:A. x IN hh ==> group_inv G x IN hh) /\
    (!x y:A. x IN hh /\ y IN hh ==> group_mul G x y IN hh) /\
    (!x:A. x IN tt ==> x IN hh)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(hh:A->bool) subgroup_of G` THEN
    UNDISCH_TAC `(tt:A->bool) SUBSET hh` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `dy = {h:A | h IN hh /\ group_mul G (group_inv G y) h IN dw}` THEN
  SUBGOAL_THEN
   `!h:A. h IN dy <=> h IN hh /\ group_mul G (group_inv G y) h IN dw`
  (LABEL_TAC "indy") THENL
   [EXPAND_TAC "dy" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(dy:A->bool) SUBSET hh` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in top (dy:A->bool) /\ open_in (subtopology top hh) dy`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `dy = left_coset G (y:A) dw` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN
        EXISTS_TAC `group_mul G (group_inv G y) (h:A)` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `(y:A) IN group_carrier G /\ (h:A) IN group_carrier G`
        MP_TAC THENL [ASM_SIMP_TAC[]; GROUP_TAC];
        DISCH_THEN(X_CHOOSE_THEN `d:A`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        SUBGOAL_THEN `(d:A) IN hh` ASSUME_TAC THENL
         [UNDISCH_TAC `(d:A) IN dw` THEN
          UNDISCH_TAC `(dw:A->bool) SUBSET hh` THEN SET_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G y) (group_mul G y d) = d:A`
         (fun th -> ASM_REWRITE_TAC[th]) THEN
        SUBGOAL_THEN `(y:A) IN group_carrier G /\ (d:A) IN group_carrier G`
        MP_TAC THENL [ASM_SIMP_TAC[]; GROUP_TAC]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDOI_COMPACT_IN_LEFT_COSET THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`subgroup_generated G (hh:A->bool)`; `subtopology top (hh:A->bool)`;
        `y:A`; `dw:A->bool`] OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   LEFT_COSET_SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `s:A->A`; `mu:A measure_space`;
    `hh:A->bool`; `et:A measure_space`; `d0:A`; `ph:A->complex`;
    `al:A->real`; `yy:A->bool`; `tt:A->bool`; `nu:A measure_space`;
    `u0:A`; `dw:A->bool`; `c:real`] CBDD_DESCENT_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `s:A->A`; `mu:A measure_space`;
    `hh:A->bool`; `et:A measure_space`; `d0:A`; `ph:A->complex`;
    `al:A->real`; `yy:A->bool`; `tt:A->bool`; `nu:A measure_space`;
    `u0:A`; `dy:A->bool`; `c:real`] CBDD_DESCENT_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{t:A | t IN tt /\ group_mul G t x IN hh /\
             group_mul G (group_inv G y) (group_mul G t x) IN dw} =
      {t:A | t IN tt /\
             group_mul G (group_inv G y) (group_mul G t x) IN dw}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:A` THEN
      ASM_CASES_TAC `(t:A) IN tt` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`Cx(inv c) *
     measure_integral et
      (\h:A. (if h IN dy then &1 else &0) %
             (psi:A->complex)(group_mul G (group_inv G h)
                                (group_mul G u0 h)))`;
    `Cx(inv c) *
     measure_integral et
      (\h:A. (if h IN dw then &1 else &0) %
             (psi:A->complex)(group_mul G (group_inv G h)
                                (group_mul G u0 h)))`]) THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ; REAL_INV_EQ_0] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `hh:A->bool`; `et:A measure_space`;
    `dw:A->bool`; `psi:A->complex`; `y:A`; `u0:A`]
   CBDD_WINDOW_INTEGRAL_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CBDOI_FACTS_TAC
   (ISPECL [`G:A group`; `top:A topology`; `hh:A->bool`;
            `et:A measure_space`] CBDOI_HAAR_SUBGROUP_FACTS) [1] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x:A. x IN measure_carrier m ==> (f:A->complex) x = g x)
    ==> measure_integral m f = measure_integral m g`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Membership in a shifted unipotent tube through trace and determinant;     *)
(* the shift of an element of GL2 of a field by a scalar; regular elements   *)
(* under the inclusion of the small field.                                   *)
(* ------------------------------------------------------------------------- *)

let CBDD_SHIFTED_TUBE = prove
 (`!(rl:B ring) (fl:B->real) zi (e:real) (g:B^2^2).
     ring_unit rl zi /\ g IN group_carrier(general_linear_group
       rl:(B^2^2)group)
     ==> ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2) g IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
         (ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2) g IN
           gl2_unipotent_tube (rl:B ring,(fl:B->real)) (e) <=>
          (fl:B->real)(ring_sub rl (ring_mul rl zi (ring_matrix_trace (rl:B
            ring) ((g):B^2^2))) (ring_of_num rl 2)) <= e /\
          (fl:B->real)(ring_add rl
              (ring_sub rl (ring_1 rl) (ring_mul rl zi (ring_matrix_trace (rl:B
                ring) ((g):B^2^2))))
              (ring_mul rl (ring_pow rl zi 2) (ring_matrix_det (rl:B ring)
                ((g):B^2^2)))) <= e pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `(ring_matrix_scalar rl (zi):B^2^2) IN
    group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2) (g:B^2^2)
    IN group_carrier(general_linear_group rl:(B^2^2)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`;
     `(ring_matrix_scalar rl (zi):B^2^2)`; `g:B^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CBDROOT_IN_TUBE] THEN
  SUBGOAL_THEN `ring_matrix rl (g:B^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:B^2^2) IN group_carrier(general_linear_group
     rl:(B^2^2)group)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
               RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2]);;

let CBDD_SCALAR_SHIFT = prove
 (`!(rk:A ring) a (c:A^2^2).
     field rk /\ ring_unit rk a /\ c IN group_carrier(general_linear_group
       rk:(A^2^2)group)
     ==> (ring_matrix_scalar rk (a):A^2^2) IN
       group_carrier(general_linear_group rk:(A^2^2)group) /\ group_mul
       (general_linear_group rk:(A^2^2)group) ((ring_matrix_scalar rk
       (a):A^2^2)) (c) IN group_carrier(general_linear_group rk:(A^2^2)group)
       /\
         group_centralizer (general_linear_group rk:(A^2^2)group) {group_mul
           (general_linear_group rk:(A^2^2)group) ((ring_matrix_scalar rk
           (a):A^2^2)) (c)} = group_centralizer (general_linear_group
           rk:(A^2^2)group) {c} /\
         ring_matrix_trace (rk:A ring) ((group_mul (general_linear_group
           rk:(A^2^2)group) ((ring_matrix_scalar rk (a):A^2^2)) (c)):A^2^2) =
           ring_mul rk a (ring_matrix_trace (rk:A ring) ((c):A^2^2)) /\
         ring_matrix_det (rk:A ring) ((group_mul (general_linear_group
           rk:(A^2^2)group) ((ring_matrix_scalar rk (a):A^2^2)) (c)):A^2^2) =
           ring_mul rk (ring_pow rk a 2) (ring_matrix_det (rk:A ring)
           ((c):A^2^2)) /\
         ring_sub (rk:A ring) (ring_pow rk (ring_matrix_trace rk ((group_mul
           (general_linear_group rk:(A^2^2)group) ((ring_matrix_scalar rk
           (a):A^2^2)) (c)):A^2^2)) 2) (ring_mul rk (ring_of_num rk 4)
           (ring_matrix_det rk ((group_mul (general_linear_group
           rk:(A^2^2)group) ((ring_matrix_scalar rk (a):A^2^2)) (c)):A^2^2))) =
           ring_mul rk (ring_pow rk a 2) (ring_sub (rk:A ring) (ring_pow rk
           (ring_matrix_trace rk ((c):A^2^2)) 2) (ring_mul rk (ring_of_num rk
           4) (ring_matrix_det rk ((c):A^2^2)))) /\
         (gl2_regular_semisimple (rk:A ring) (group_mul (general_linear_group
           rk:(A^2^2)group) ((ring_matrix_scalar rk (a):A^2^2)) (c)) <=>
           gl2_regular_semisimple (rk:A ring) (c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `(ring_matrix_scalar rk (a):A^2^2) IN
    group_carrier(general_linear_group rk:(A^2^2)group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix rk (c:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group
     rk:(A^2^2)group)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace (rk:A ring) ((group_mul (general_linear_group
     rk:(A^2^2)group) ((ring_matrix_scalar rk (a):A^2^2)) (c)):A^2^2) =
     ring_mul rk a (ring_matrix_trace (rk:A ring) ((c):A^2^2)) /\
    ring_matrix_det (rk:A ring) ((group_mul (general_linear_group
      rk:(A^2^2)group) ((ring_matrix_scalar rk (a):A^2^2)) (c)):A^2^2) =
      ring_mul rk (ring_pow rk a 2) (ring_matrix_det (rk:A ring) ((c):A^2^2))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[el 3 (CONJUNCTS (INST_TYPE [`:2`,`:N`]
      GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
                 RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; CBDOI_GL2_REGULAR_SCALAR_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDOI_GROUP_CENTRALIZER_CENTRAL_MUL THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CBDOI_GL_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
    MP_TAC(ISPECL [`rk:A ring`; `c:A^2^2`] RING_MATRIX_DET) THEN
    UNDISCH_TAC `(a:A) IN ring_carrier rk` THEN
    SPEC_TAC(`ring_matrix_trace (rk:A ring) ((c):A^2^2)`,`tc:A`) THEN
      SPEC_TAC(`ring_matrix_det (rk:A ring) ((c):A^2^2)`,`dc:A`) THEN
    REPEAT GEN_TAC THEN CONV_TAC RING_RULE]);;

let CBDD_REGULAR_MAP = prove
 (`!(rk:A ring) (rl:B ring) (j:A->B) (c:A^2^2).
     field rk /\ field rl /\ ring_monomorphism (rk,rl) (j:A->B) /\ c IN
       group_carrier(general_linear_group rk:(A^2^2)group)
     ==> (ring_matrix_map j:A^2^2->B^2^2) c IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ ring_matrix_trace
       (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2) c):B^2^2) =
       (j:A->B)(ring_matrix_trace (rk:A ring) ((c):A^2^2)) /\
         ring_matrix_det (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2)
           c):B^2^2) = (j:A->B)(ring_matrix_det (rk:A ring) ((c):A^2^2)) /\
           (gl2_regular_semisimple (rl:B ring) ((ring_matrix_map
           j:A^2^2->B^2^2) c) <=> gl2_regular_semisimple (rk:A ring) (c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_matrix rk (c:A^2^2) /\ ring_unit rk (ring_matrix_det (rk:A
    ring) ((c):A^2^2))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group
     rk:(A^2^2)group)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c:A^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_trace (rk:A ring) ((c):A^2^2) IN ring_carrier rk /\
     ring_matrix_det (rk:A ring) ((c):A^2^2) IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      UNDISCH_TAC `ring_unit rk (ring_matrix_det (rk:A ring) ((c):A^2^2))` THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0]];
    REWRITE_TAC[gl2_regular_semisimple] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub rl (ring_pow rl ((j:A->B)(ring_matrix_trace (rk:A ring)
       ((c):A^2^2))) 2)
                  (ring_mul rl (ring_of_num rl 4) ((j:A->B)(ring_matrix_det
                    (rk:A ring) ((c):A^2^2)))) =
      (j:A->B)(ring_sub (rk:A ring) (ring_pow rk (ring_matrix_trace rk
        ((c):A^2^2)) 2) (ring_mul rk (ring_of_num rk 4) (ring_matrix_det rk
        ((c):A^2^2))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW;
                   RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM;
                   RING_POW; RING_MUL; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub (rk:A ring) (ring_pow rk (ring_matrix_trace rk
      ((c):A^2^2)) 2) (ring_mul rk (ring_of_num rk 4) (ring_matrix_det rk
      ((c):A^2^2))) IN ring_carrier rk` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* An absolute value is continuous for its metric                            *)
(* (CONTINUOUS_MAP_ABSOLUTE_VALUE of ANT/absolute_values.ml is this without  *)
(* the hypothesis                                                            *)
(* "field k"); powers with real and integer exponents commute.               *)
(* ------------------------------------------------------------------------- *)

let CBDD_CONTINUOUS_MAP_ABSOLUTE_VALUE = prove
 (`!(k:A ring) (f:A->real).
     field k /\ absolute_value k f
     ==> continuous_map
          (mtopology(absolute_value_metric k f),euclideanreal) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDD_ABSOLUTE_VALUE_METRIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `\x:A. mdist (absolute_value_metric k f) (x,ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[TOPSPACE_MTOPOLOGY] THEN
    SIMP_TAC[RING_SUB_RZERO];
    MATCH_MP_TAC CONTINUOUS_MAP_MDIST THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    ASM_REWRITE_TAC[TOPSPACE_MTOPOLOGY; RING_0]]);;

let CBDD_RPOW_ZPOW = prove
 (`!x c m:int. &0 < x ==> (x zpow m) rpow c = (x rpow c) zpow m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. (x pow n) rpow c = (x rpow c) pow n` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[real_pow; RPOW_ONE; RPOW_MUL];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
   (SPEC `m:int` INT_IMAGE) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; RPOW_INV]);;

(* ------------------------------------------------------------------------- *)
(* A class function on GL2 of a local field from a function of trace and     *)
(* determinant that is constant on products of closed balls, cut off by a    *)
(* shifted unipotent tube: invariant under conjugation and locally           *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CBDD_GL2_CLASS_FUNCTION = prove
 (`!(rl:B ring) (fl:B->real) zi e (pq:B->B->complex) dl.
     local_field_absolute_value rl fl /\ ring_unit rl zi /\
     &0 < e /\ &0 < dl /\
     (!a b a' b'.
         a IN ring_carrier rl /\ b IN ring_carrier rl /\
         a' IN ring_carrier rl /\ b' IN ring_carrier rl /\
         fl(ring_sub rl a a') <= dl /\ fl(ring_sub rl b b') <= dl
         ==> pq a b = pq a' b')
     ==> (!g y. g IN group_carrier(general_linear_group rl:(B^2^2)group) /\
                y IN group_carrier(general_linear_group rl:(B^2^2)group)
                ==> (if ring_matrix_mul rl (ring_matrix_scalar rl zi)
                          (group_mul (general_linear_group rl)
                             (group_inv (general_linear_group rl) y)
                             (group_mul (general_linear_group rl) g y))
                        IN gl2_unipotent_tube (rl,fl) e
                     then pq (ring_matrix_trace rl
                               (group_mul (general_linear_group rl)
                                 (group_inv (general_linear_group rl) y)
                                 (group_mul (general_linear_group rl) g y)))
                             (ring_matrix_det rl
                               (group_mul (general_linear_group rl)
                                 (group_inv (general_linear_group rl) y)
                                 (group_mul (general_linear_group rl) g y)))
                     else Cx(&0)) =
                    (if ring_matrix_mul rl (ring_matrix_scalar rl zi) g
                        IN gl2_unipotent_tube (rl,fl) e
                     then pq (ring_matrix_trace rl g) (ring_matrix_det rl g)
                     else Cx(&0))) /\
         (!g. g IN group_carrier(general_linear_group rl:(B^2^2)group)
              ==> ?v. open_in (general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) v /\
                      g IN v /\
                      !g'. g' IN v
                           ==> (if ring_matrix_mul rl
                                     (ring_matrix_scalar rl zi) g'
                                   IN gl2_unipotent_tube (rl,fl) e
                                then pq (ring_matrix_trace rl g')
                                        (ring_matrix_det rl g')
                                else Cx(&0)) =
                               (if ring_matrix_mul rl
                                     (ring_matrix_scalar rl zi) g
                                   IN gl2_unipotent_tube (rl,fl) e
                                then pq (ring_matrix_trace rl g)
                                        (ring_matrix_det rl g)
                                else Cx(&0)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "lfa zi e0 d0 pf" THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] CBDD_ABSOLUTE_VALUE_METRIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] CBDROOT_CONTINUOUS_GL2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ctr") (LABEL_TAC "cdet"))) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group rl:(B^2^2)group)
     (general_linear_topology rl (mtopology(absolute_value_metric rl fl)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    UNDISCH_TAC `topological_ring (rl:B ring)
                   (mtopology(absolute_value_metric rl fl))` THEN
    REWRITE_TAC[topological_ring] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar rl zi:B^2^2) IN
    group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC]
  THEN
  (* membership in the shifted tube through trace and determinant *)
  SUBGOAL_THEN
   `!g:B^2^2.
      g IN group_carrier(general_linear_group rl)
      ==> (ring_matrix_mul rl (ring_matrix_scalar rl zi) g
           IN gl2_unipotent_tube (rl,fl) e <=>
           fl(ring_sub rl (ring_mul rl zi (ring_matrix_trace rl g))
                          (ring_of_num rl 2)) <= e /\
           fl(ring_add rl
               (ring_sub rl (ring_1 rl)
                  (ring_mul rl zi (ring_matrix_trace rl g)))
               (ring_mul rl (ring_pow rl zi 2) (ring_matrix_det rl g)))
           <= e pow 2)`
  (LABEL_TAC "tube") THENL
   [X_GEN_TAC `g:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `zi:B`; `e:real`; `g:B^2^2`]
      CBDD_SHIFTED_TUBE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:B^2^2`; `y:B^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rl)
        (group_inv (general_linear_group rl) y)
        (group_mul (general_linear_group rl) (g:B^2^2) y) IN
      group_carrier(general_linear_group rl)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[CBDOI_GL_CONJ_TRACE_DET];
    ALL_TAC] THEN
  X_GEN_TAC `g:B^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace rl (g:B^2^2) IN ring_carrier rl /\
    ring_matrix_det rl (g:B^2^2) IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]; ALL_TAC] THEN
  ABBREV_TAC
   `sv = if ring_matrix_mul rl (ring_matrix_scalar rl zi) (g:B^2^2)
            IN gl2_unipotent_tube (rl,fl) e
         then gl2_unipotent_tube (rl,fl) e
         else group_carrier(general_linear_group rl) DIFF
              gl2_unipotent_tube (rl,fl) e:B^2^2->bool` THEN
  SUBGOAL_THEN
   `open_in (general_linear_topology rl
      (mtopology(absolute_value_metric rl fl))) (sv:B^2^2->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `e:real`]
      GL2_UNIPOTENT_TUBE_CLOPEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `open_in (general_linear_topology rl
        (mtopology(absolute_value_metric rl fl)))
        (group_carrier(general_linear_group rl:(B^2^2)group))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      REWRITE_TAC[OPEN_IN_TOPSPACE];
      ALL_TAC] THEN
    EXPAND_TAC "sv" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[OPEN_IN_DIFF];
    ALL_TAC] THEN
  EXISTS_TAC
   `{g':B^2^2 | g' IN topspace(general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) /\
               group_mul (general_linear_group rl)
                  (ring_matrix_scalar rl zi) g' IN sv} INTER
    ({g':B^2^2 | g' IN topspace(general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) /\
               ring_matrix_trace rl g' IN
               mcball (absolute_value_metric rl fl)
                      (ring_matrix_trace rl (g:B^2^2),dl)} INTER
     {g':B^2^2 | g' IN topspace(general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) /\
               ring_matrix_det rl g' IN
               mcball (absolute_value_metric rl fl)
                      (ring_matrix_det rl (g:B^2^2),dl)})` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `general_linear_topology rl
                   (mtopology(absolute_value_metric rl fl)):(B^2^2)topology`
      THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`general_linear_group rl:(B^2^2)group`;
        `general_linear_topology rl
          (mtopology(absolute_value_metric rl fl)):(B^2^2)topology`;
        `general_linear_topology rl
          (mtopology(absolute_value_metric rl fl)):(B^2^2)topology`;
        `\x:B^2^2. ring_matrix_scalar rl zi:B^2^2`; `\x:B^2^2. x`]
       CONTINUOUS_MAP_GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
      MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `mtopology(absolute_value_metric (rl:B ring) fl)` THEN
      ASM_SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL]];
    ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_MCBALL] THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN
    SUBGOAL_THEN `(fl:B->real)(ring_0 rl) = &0` SUBST1_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[CBDD_GL_MUL] THEN EXPAND_TAC "sv" THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_DIFF] THEN
    MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                   `ring_matrix_scalar rl zi:B^2^2`; `g:B^2^2`]
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[CBDD_GL_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `g':B^2^2` THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_MCBALL] THEN
  REWRITE_TAC[CBDD_GL_MUL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul rl (ring_matrix_scalar rl zi) (g':B^2^2)
    IN gl2_unipotent_tube (rl,fl) e <=>
    ring_matrix_mul rl (ring_matrix_scalar rl zi) (g:B^2^2)
    IN gl2_unipotent_tube (rl,fl) e`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_mul rl (ring_matrix_scalar rl zi) (g':B^2^2) IN sv` THEN
    EXPAND_TAC "sv" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_DIFF] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "pf" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The cyclic pair of degree 2: the slice through BETA z.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Elements of a unipotent tube.                                             *)
(* ------------------------------------------------------------------------- *)

let CBDD_TUBE_FACTS = prove
 (`!(rl:B ring) (fl:B->real) (r:real) (g:B^2^2).
     local_field_absolute_value (rl:B ring) (fl:B->real) /\ r <
       (fl:B->real)(ring_of_num rl 2) pow 2 /\ g IN gl2_unipotent_tube (rl:B
       ring,(fl:B->real)) (r)
     ==> g IN group_carrier(general_linear_group rl:(B^2^2)group) /\
       (fl:B->real)(ring_matrix_det (rl:B ring) ((g):B^2^2)) = &1 /\
       ~(ring_matrix_trace (rl:B ring) ((g):B^2^2) = ring_0 rl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `2`; `r:real`; `g:B^2^2`]
    CBDROOT_TUBE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_matrix_det rl (g:B^2^2) =
      ring_add rl (ring_1 rl)
                  (ring_sub rl (ring_matrix_det rl g) (ring_1 rl))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_matrix_det rl (g:B^2^2) IN ring_carrier rl` THEN
      CONV_TAC RING_RULE;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`rl:B ring`; `fl:B->real`; `ring_1 rl:B`;
      `ring_sub rl (ring_matrix_det rl (g:B^2^2)) (ring_1 rl)`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_1; RING_SUB; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    UNDISCH_TAC
     `(fl:B->real)(ring_sub rl (ring_matrix_trace rl (g:B^2^2))
                              (ring_of_num rl 2)) <= r` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub rl (ring_0 rl) (ring_of_num rl 2):B =
      ring_neg rl (ring_of_num rl 2)`
    SUBST1_TAC THENL [CONV_TAC RING_RULE; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_OF_NUM] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A regular norm is conjugate to a matrix over the small field.             *)
(* ------------------------------------------------------------------------- *)

let CBDD_REGULAR_NORM_RATIONAL = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (d:B^2^2).
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ d IN group_carrier(general_linear_group rl:(B^2^2)group)
       /\ gl2_regular_semisimple (rl:B ring) (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (d))
     ==> ?c0 y0. c0 IN group_carrier(general_linear_group rk:(A^2^2)group) /\
       gl2_regular_semisimple (rk:A ring) (c0) /\ y0 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
                 (ring_matrix_map j:A^2^2->B^2^2) c0 = group_mul
                   (general_linear_group rl:(B^2^2)group) (group_inv
                   (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
                   (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
                   (general_linear_group rl:(B^2^2)group) (ring_matrix_map
                   s:B^2^2->B^2^2) n (d)) (y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`]
    TWISTED_NORM_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `d:B^2^2`]
    TWISTED_NORM_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `c0:A^2^2 = ring_mat2 (ring_0 rk) (ring_neg rk b) (ring_1 rk) a` THEN
  SUBGOAL_THEN
   `ring_matrix rk (c0:A^2^2) /\ ring_matrix_trace (rk:A ring) ((c0):A^2^2) = a
     /\ ring_matrix_det (rk:A ring) ((c0):A^2^2) = b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_TRACE_MAT2;
                 RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_NEG] THEN
    CONJ_TAC THEN
    UNDISCH_TAC `(b:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(a:A) IN ring_carrier rk` THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c0:A^2^2) IN group_carrier(general_linear_group
    rk:(A^2^2)group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map j:A^2^2->B^2^2) (c0:A^2^2) IN
     group_carrier(general_linear_group rl:(B^2^2)group) /\
    ring_matrix_trace (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2)
      (c0:A^2^2)):B^2^2) = ring_matrix_trace (rl:B ring) ((sigma_norm_pow
      (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n
      (d)):B^2^2) /\
    ring_matrix_det (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2)
      (c0:A^2^2)):B^2^2) = ring_matrix_det (rl:B ring) ((sigma_norm_pow
      (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n
      (d)):B^2^2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c0:A^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c0:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      UNDISCH_TAC `(sigma_norm_pow (general_linear_group rl:(B^2^2)group)
        (ring_matrix_map s:B^2^2->B^2^2) n (d)) IN
        group_carrier(general_linear_group rl:(B^2^2)group)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `sigma_norm_pow (general_linear_group
    rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (d)`; `(ring_matrix_map
    j:A^2^2->B^2^2) (c0:A^2^2)`]
    CBDOI_GL2_REGULAR_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:B^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`c0:A^2^2`; `y0:B^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  (* c0 is regular: its discriminant maps to that of the norm *)
  SUBGOAL_THEN
   `(j:A->B) a IN ring_carrier rl /\ (j:A->B) b IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub rl (ring_pow rl ((j:A->B) a) 2)
                (ring_mul rl (ring_of_num rl 4) ((j:A->B) b)) =
    (j:A->B)(ring_sub rk (ring_pow rk a 2) (ring_mul rk (ring_of_num rk 4) b))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW;
                 RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM;
                 RING_POW; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  UNDISCH_TAC `gl2_regular_semisimple (rl:B ring) (sigma_norm_pow
    (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n
    (d))` THEN
  REWRITE_TAC[gl2_regular_semisimple] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_POW; RING_MUL; RING_OF_NUM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0]);;

(* ------------------------------------------------------------------------- *)
(* The twisted centralizer of BETA z: scalars, the absolute value of the     *)
(* determinant.                                                              *)
(* ------------------------------------------------------------------------- *)

let CBDD_QUAT_SCALAR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z a.
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ n = 2 /\ ring_unit rk z /\ ring_unit rk a
     ==> ring_unit rl ((j:A->B) a) /\ (ring_matrix_scalar rl ((j:A->B)
       a):B^2^2) IN group_carrier(general_linear_group rl:(B^2^2)group) /\
       (ring_matrix_scalar rl ((j:A->B) a):B^2^2) IN (twisted_centralizer
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       (ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)) /\
         (fl:B->real)(ring_matrix_det (rl:B ring) (((ring_matrix_scalar rl
           ((j:A->B) a):B^2^2)):B^2^2)) = (fl:B->real)((j:A->B) a) pow 2 /\
         (!x. x IN group_carrier(general_linear_group rl:(B^2^2)group) ==>
           group_mul (general_linear_group rl:(B^2^2)group)
           ((ring_matrix_scalar rl ((j:A->B) a):B^2^2)) (x) = group_mul
           (general_linear_group rl:(B^2^2)group) (x) ((ring_matrix_scalar rl
           ((j:A->B) a):B^2^2)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`]
    QUATERNION_TWISTED_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier rk /\ ~(a = ring_0 rk) /\
                (z:A) IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (a:A)` THEN UNDISCH_TAC `ring_unit rk (z:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:A->B) a IN ring_carrier rl /\ (j:A->B) z IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit rl ((j:A->B) a)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    MAP_EVERY EXISTS_TAC [`(j:A->B) a`; `ring_0 rl:B`] THEN
    ASM_REWRITE_TAC[RING_0; RING_MATRIX_SCALAR_EQ_MAT2] THEN
    SUBGOAL_THEN `(s:B->B)(ring_0 rl) = ring_0 rl` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_automorphism rl (s:B->B)` THEN
      REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms] THEN
      MESON_TAC[RING_HOMOMORPHISM_0];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] CBDOI_GL2_ABS_DET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(j:A->B) a` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDOI_GL_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[]]);;

let CBDD_QUAT_ABS_DET = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z t.
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ n = 2 /\ ring_unit rk z /\ ~((?e. ring_unit (rl:B ring)
       e /\ algebra_norm (rk:A ring,rl) (j:A->B) e = z)) /\
     local_uniformizer rk t
     ==> &0 < (fl:B->real)((j:A->B) t) /\ (fl:B->real)((j:A->B) t) < &1 /\
       ring_unit rk t /\
         (!a. a IN ring_carrier rk /\ (fl:B->real)((j:A->B) a) = &1 ==>
           (fk:A->real) a = &1) /\
         (!a. a IN ring_carrier rk
              ==> ((fl:B->real)((j:A->B) a) = (fl:B->real)((j:A->B) t) <=>
                (fk:A->real) a = (fk:A->real) t) /\
                  ((fl:B->real)((j:A->B) a) = &1 <=> (fk:A->real) a = &1)) /\
         (!x. x IN (twisted_centralizer (general_linear_group rl:(B^2^2)group)
           (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl) (ring_1 rl)
           ((j:A->B) z) (ring_0 rl):B^2^2)) ==> ?m:int.
           (fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) =
           (fl:B->real)((j:A->B) t) zpow m)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ce:real` STRIP_ASSUME_TAC o CONJUNCT1 o
    CONJUNCT2) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "val" o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit rk (t:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOCAL_UNIFORMIZER_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier rk ==> &0 <= (fk:A->real) a` ASSUME_TAC
    THENL
   [UNDISCH_TAC `absolute_value (rk:A ring) (fk:A->real)` THEN
    REWRITE_TAC[absolute_value] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fk:A->real)(ring_1 rk) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN ring_carrier rk /\ b IN ring_carrier rk
            ==> ((fl:B->real)((j:A->B) a) = (fl:B->real)((j:A->B) b) <=>
              (fk:A->real) a = (fk:A->real) b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC CBDD_RPOW_INJ THEN
    EXISTS_TAC `ce:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fl:B->real)((j:A->B) (ring_1 rk)) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_1; RPOW_ONE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT];
    ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `ce:real` RPOW_ONE)] THEN
    MATCH_MP_TAC RPOW_LT2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP th (CONJ (ASSUME `(a:A) IN ring_carrier rk`)
                               (SPEC `rk:A ring` RING_1)))) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP th (CONJ (ASSUME `(a:A) IN ring_carrier rk`)
                               (ASSUME `(t:A) IN ring_carrier rk`))) THEN
      MP_TAC(MATCH_MP th (CONJ (ASSUME `(a:A) IN ring_carrier rk`)
                               (SPEC `rk:A ring` RING_1)))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `x:B^2^2`]
      QUATERNION_TWISTED_CENTRALIZER_ELLIPTIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` (fun th ->
      MAP_EVERY (fun k -> ASSUME_TAC(el k (CONJUNCTS th))) [1; 3]))) THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier rk /\ ~(b = ring_0 rk)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit rk (b:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    EXISTS_TAC `local_valuation rk (b:A)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC CBDD_RPOW_ZPOW THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Trace and determinant of the norm of u BETA z for u in the slice.         *)
(* ------------------------------------------------------------------------- *)

let CBDD_QUAT_SLICE_NORM = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z (r:real) (u:B^2^2).
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ n = 2 /\ ring_unit rk z /\ ~((?e. ring_unit (rl:B ring)
       e /\ algebra_norm (rk:A ring,rl) (j:A->B) e = z)) /\
     &0 < r /\ r < (fl:B->real)(ring_of_num rl n) pow 2 /\ (?c. c IN
       ring_carrier rl /\ (fl:B->real) c = r) /\
     u IN (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl) (ring_1 rl)
       ((j:A->B) z) (ring_0 rl):B^2^2)) /\ u IN gl2_unipotent_tube (rl:B
       ring,(fl:B->real)) (r)
     ==> u IN group_carrier(general_linear_group rl:(B^2^2)group) /\ (ring_mat2
       (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2) IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ group_mul
       (general_linear_group rl:(B^2^2)group) (u) ((ring_mat2 (ring_0 rl)
       (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)) IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
         sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
           s:B^2^2->B^2^2) n (group_mul (general_linear_group rl:(B^2^2)group)
           (u) ((ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0
           rl):B^2^2))) IN group_carrier(general_linear_group rl:(B^2^2)group)
           /\ (fl:B->real)(ring_matrix_det (rl:B ring) ((u):B^2^2)) = &1 /\
         sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
           s:B^2^2->B^2^2) n (group_mul (general_linear_group rl:(B^2^2)group)
           (u) ((ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0
           rl):B^2^2))) =
         ring_matrix_mul rl (ring_matrix_scalar rl ((j:A->B) z):B^2^2)
           (group_mul (general_linear_group rl:(B^2^2)group) (u) (u)) /\
         ?a b. a IN ring_carrier rk /\ ring_unit rk b /\ (fk:A->real) b = &1 /\
               ~(a = ring_0 rk) /\
               ring_matrix_trace (rl:B ring) ((u):B^2^2) = (j:A->B) a /\
                 ring_matrix_det (rl:B ring) ((u):B^2^2) = (j:A->B) b /\
               ring_matrix_trace (rl:B ring) ((sigma_norm_pow
                 (general_linear_group rl:(B^2^2)group) (ring_matrix_map
                 s:B^2^2->B^2^2) n (group_mul (general_linear_group
                 rl:(B^2^2)group) (u) ((ring_mat2 (ring_0 rl) (ring_1 rl)
                 ((j:A->B) z) (ring_0 rl):B^2^2)))):B^2^2) =
               (j:A->B)(ring_mul rk z
                  (ring_sub rk (ring_mul rk a a)
                               (ring_mul rk (ring_of_num rk 2) b))) /\
               ring_matrix_det (rl:B ring) ((sigma_norm_pow
                 (general_linear_group rl:(B^2^2)group) (ring_matrix_map
                 s:B^2^2->B^2^2) n (group_mul (general_linear_group
                 rl:(B^2^2)group) (u) ((ring_mat2 (ring_0 rl) (ring_1 rl)
                 ((j:A->B) z) (ring_0 rl):B^2^2)))):B^2^2) =
               (j:A->B)(ring_pow rk (ring_mul rk z b) 2) /\
               ((?c. ring_unit rk c /\ u = (ring_matrix_scalar rl ((j:A->B)
                 c):B^2^2)) \/
                ~(?e. e IN ring_carrier rk /\
                      ring_pow rk e 2 =
                      ring_sub rk (ring_pow rk a 2)
                                  (ring_mul rk (ring_of_num rk 4) b)))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`]
    QUATERNION_TWISTED_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r:real`; `u:B^2^2`]
    CBDD_TUBE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `r < (fl:B->real)(ring_of_num rl 2) pow
     2` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `group_pow (general_linear_group rl:(B^2^2)group) (u:B^2^2) 2 =
    group_mul (general_linear_group rl:(B^2^2)group) (u) (u)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `(ring_mat2 (ring_0 rl)
                   (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)`; `r:real`;
                 `u:B^2^2`] CENTRAL_SLICE_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `group_mul (general_linear_group rl:(B^2^2)group) (u)
    ((ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)) IN
    group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `group_mul (general_linear_group
                   rl:(B^2^2)group) (u) ((ring_mat2 (ring_0 rl) (ring_1 rl)
                   ((j:A->B) z) (ring_0 rl):B^2^2))`; `group_mul
                   (general_linear_group rl:(B^2^2)group) (u) ((ring_mat2
                   (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2))`]
    TWISTED_NORM_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `u:B^2^2`]
    QUATERNION_TWISTED_CENTRALIZER_ELLIPTIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` (fun th ->
    MAP_EVERY (fun k -> ASSUME_TAC(el k (CONJUNCTS th))) [0; 1; 2; 3] THEN
    LABEL_TAC "alt" (el 4 (CONJUNCTS th))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(b:A) IN ring_carrier rk /\ (z:A) IN ring_carrier rk /\
    ~(z = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (b:A)` THEN UNDISCH_TAC `ring_unit rk (z:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix rl (u:B^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:B^2^2) IN group_carrier(general_linear_group
     rl:(B^2^2)group)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(j:A->B) a IN ring_carrier rl /\ (j:A->B) b IN ring_carrier rl /\
    (j:A->B) z IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `u:B^2^2`; `2`] CBDROOT_POW_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `ring_matrix rl (group_mul (general_linear_group
    rl:(B^2^2)group) (u) (u))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`; `u:B^2^2`;
     `u:B^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* fk b = 1 *)
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`]
      LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ce:real` STRIP_ASSUME_TAC o CONJUNCT1 o
      CONJUNCT2) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
      CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDD_RPOW_INJ THEN EXISTS_TAC `ce:real` THEN
    ASM_REWRITE_TAC[REAL_POS; RPOW_ONE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `absolute_value (rk:A ring) (fk:A->real)` THEN
      REWRITE_TAC[absolute_value] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(fl:B->real)(ring_matrix_det (rl:B ring) ((u):B^2^2)) = &1`
      THEN ASM_REWRITE_TAC[];
    (* a is not 0 *)
    DISCH_TAC THEN UNDISCH_TAC `~(ring_matrix_trace (rl:B ring) ((u):B^2^2) =
      ring_0 rl)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    (* the trace of the norm *)
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_HOMOMORPHISM_SUB;
                 RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM;
                 RING_SUB; RING_MUL; RING_OF_NUM] THEN
    REWRITE_TAC[GSYM(el 3 (CONJUNCTS (INST_TYPE [`:2`,`:N`]
      GENERAL_LINEAR_GROUP)))] THEN
    ASM_REWRITE_TAC[];
    (* the determinant of the norm *)
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_SCALAR;
                 RING_MATRIX_DET_SCALAR; DIMINDEX_2;
                 RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_MUL; RING_MUL] THEN
    REWRITE_TAC[GSYM(el 3 (CONJUNCTS (INST_TYPE [`:2`,`:N`]
      GENERAL_LINEAR_GROUP)))] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(j:A->B) b IN ring_carrier rl` THEN
    UNDISCH_TAC `(j:A->B) z IN ring_carrier rl` THEN
    CONV_TAC RING_RULE]);;

(* ------------------------------------------------------------------------- *)
(* A ring identity for the discriminant; an element of the slice is a        *)
(* scalar of the small field or has regular norm.                            *)
(* ------------------------------------------------------------------------- *)

let CBDD_DISC_IDENTITY = prove
 (`!(r:A ring) z a b.
     z IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r
     ==> ring_sub r
          (ring_pow r
            (ring_mul r z
              (ring_sub r (ring_mul r a a)
                          (ring_mul r (ring_of_num r 2) b))) 2)
          (ring_mul r (ring_of_num r 4) (ring_pow r (ring_mul r z b) 2)) =
         ring_mul r (ring_pow r (ring_mul r z a) 2)
          (ring_sub r (ring_pow r a 2) (ring_mul r (ring_of_num r 4) b))`,
  REPEAT GEN_TAC THEN CONV_TAC RING_RULE);;

let CBDD_QUAT_SLICE_REGULAR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z (r:real) (u:B^2^2).
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ n = 2 /\ ring_unit rk z /\ ~((?e. ring_unit (rl:B ring)
       e /\ algebra_norm (rk:A ring,rl) (j:A->B) e = z)) /\
     &0 < r /\ r < (fl:B->real)(ring_of_num rl n) pow 2 /\ (?c. c IN
       ring_carrier rl /\ (fl:B->real) c = r) /\
     u IN (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl) (ring_1 rl)
       ((j:A->B) z) (ring_0 rl):B^2^2)) /\ u IN gl2_unipotent_tube (rl:B
       ring,(fl:B->real)) (r)
     ==> (?c. ring_unit rk c /\ u = (ring_matrix_scalar rl ((j:A->B) c):B^2^2))
       \/
         gl2_regular_semisimple (rl:B ring) (sigma_norm_pow
           (general_linear_group rl:(B^2^2)group) (ring_matrix_map
           s:B^2^2->B^2^2) n (group_mul (general_linear_group rl:(B^2^2)group)
           (u) ((ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0
           rl):B^2^2))))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `r:real`; `u:B^2^2`]
    CBDD_QUAT_SLICE_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` MP_TAC)) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
    (LABEL_TAC "nsq")) THEN
  DISJ2_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(b:A) IN ring_carrier rk /\ (z:A) IN ring_carrier rk /\
    ~(z = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (b:A)` THEN UNDISCH_TAC `ring_unit rk (z:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[gl2_regular_semisimple] THEN
  SUBGOAL_THEN
   `ring_sub (rk:A ring) (ring_mul rk a a)
                         (ring_mul rk (ring_of_num rk 2) b) IN
    ring_carrier rk /\
    ring_mul rk z b IN ring_carrier rk /\
    ring_mul rk z a IN ring_carrier rk /\
    ring_sub rk (ring_pow rk a 2) (ring_mul rk (ring_of_num rk 4) b) IN
    ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub rl
     (ring_pow rl
       ((j:A->B)(ring_mul rk z
          (ring_sub rk (ring_mul rk a a)
                       (ring_mul rk (ring_of_num rk 2) b)))) 2)
     (ring_mul rl (ring_of_num rl 4) ((j:A->B)(ring_pow rk (ring_mul rk z b)
       2))) =
    (j:A->B)(ring_mul rk (ring_pow rk (ring_mul rk z a) 2)
       (ring_sub rk (ring_pow rk a 2) (ring_mul rk (ring_of_num rk 4) b)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM CBDD_DISC_IDENTITY] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW;
                 RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_RING_OF_NUM;
                 RING_POW; RING_MUL; RING_SUB; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[RING_HOMOMORPHISM_IN_CARRIER]
     `ring_homomorphism (rk,rl) (j:A->B) /\ x IN ring_carrier rk
      ==> (j:A->B) x IN ring_carrier rl`) THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUB; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASM_SIMP_TAC[th; RING_POW; RING_MUL; RING_SUB; RING_OF_NUM]) THEN
  SUBGOAL_THEN `integral_domain (rk:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               RING_POW; RING_MUL; RING_SUB; RING_OF_NUM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
  EXISTS_TAC `ring_0 rk:A` THEN ASM_REWRITE_TAC[RING_0] THEN
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* A base triple (u BETA z, c0, y0): z^-1 c0 is elliptic of unit             *)
(* determinant.                                                              *)
(* ------------------------------------------------------------------------- *)

let CBDD_QUAT_BASE_ELLIPTIC = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z (r:real) (u:B^2^2) (c0:A^2^2) (y0:B^2^2).
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ n = 2 /\ ring_unit rk z /\ ~((?e. ring_unit (rl:B ring)
       e /\ algebra_norm (rk:A ring,rl) (j:A->B) e = z)) /\
     &0 < r /\ r < (fl:B->real)(ring_of_num rl n) pow 2 /\ (?c. c IN
       ring_carrier rl /\ (fl:B->real) c = r) /\
     u IN (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl) (ring_1 rl)
       ((j:A->B) z) (ring_0 rl):B^2^2)) /\ u IN gl2_unipotent_tube (rl:B
       ring,(fl:B->real)) (r) /\
     c0 IN group_carrier(general_linear_group rk:(A^2^2)group) /\
       gl2_regular_semisimple (rk:A ring) (c0) /\ y0 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
     (ring_matrix_map j:A^2^2->B^2^2) c0 = group_mul (general_linear_group
       rl:(B^2^2)group) (group_inv (general_linear_group rl:(B^2^2)group) (y0))
       (group_mul (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (group_mul (general_linear_group rl:(B^2^2)group) (u) ((ring_mat2
       (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)))) (y0))
     ==> (ring_matrix_scalar rk (ring_inv rk z):A^2^2) IN
       group_carrier(general_linear_group rk:(A^2^2)group) /\
         group_mul (general_linear_group rk:(A^2^2)group) ((ring_matrix_scalar
           rk (ring_inv rk z):A^2^2)) (c0) IN
           group_carrier(general_linear_group rk:(A^2^2)group) /\
         ~(?x. x IN ring_carrier rk /\
               ring_pow rk x 2 = ring_sub (rk:A ring) (ring_pow rk
                 (ring_matrix_trace rk ((group_mul (general_linear_group
                 rk:(A^2^2)group) ((ring_matrix_scalar rk (ring_inv rk
                 z):A^2^2)) (c0)):A^2^2)) 2) (ring_mul rk (ring_of_num rk 4)
                 (ring_matrix_det rk ((group_mul (general_linear_group
                 rk:(A^2^2)group) ((ring_matrix_scalar rk (ring_inv rk
                 z):A^2^2)) (c0)):A^2^2)))) /\
         (fk:A->real)(ring_matrix_det (rk:A ring) ((group_mul
           (general_linear_group rk:(A^2^2)group) ((ring_matrix_scalar rk
           (ring_inv rk z):A^2^2)) (c0)):A^2^2)) = &1 /\
         group_centralizer (general_linear_group rk:(A^2^2)group) {group_mul
           (general_linear_group rk:(A^2^2)group) ((ring_matrix_scalar rk
           (ring_inv rk z):A^2^2)) (c0)} = group_centralizer
           (general_linear_group rk:(A^2^2)group) {c0} /\
         gl2_regular_semisimple (rl:B ring) (sigma_norm_pow
           (general_linear_group rl:(B^2^2)group) (ring_matrix_map
           s:B^2^2->B^2^2) n (group_mul (general_linear_group rl:(B^2^2)group)
           (u) ((ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0
           rl):B^2^2))))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `r:real`; `u:B^2^2`]
    CBDD_QUAT_SLICE_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun k -> ASSUME_TAC(el k (CONJUNCTS th))) [0; 1; 2; 3; 4] THEN
    MP_TAC(el 6 (CONJUNCTS th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` MP_TAC)) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "alt") THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `integral_domain (rk:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(b:A) IN ring_carrier rk /\ (z:A) IN ring_carrier rk /\
    ~(z = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (b:A)` THEN UNDISCH_TAC `ring_unit rk (z:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `zi:A = ring_inv rk z` THEN
  SUBGOAL_THEN
   `(zi:A) IN ring_carrier rk /\ ring_unit rk zi /\
    ring_mul rk zi z = ring_1 rk`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zi" THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_INV; RING_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix rk (c0:A^2^2) /\ ring_unit rk (ring_matrix_det
    (rk:A ring) ((c0):A^2^2))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c0:A^2^2) IN group_carrier(general_linear_group
     rk:(A^2^2)group)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_scalar rk (zi):A^2^2) IN
    group_carrier(general_linear_group rk:(A^2^2)group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul (general_linear_group rk:(A^2^2)group)
    ((ring_matrix_scalar rk (zi):A^2^2)) (c0) IN
    group_carrier(general_linear_group rk:(A^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* trace and determinant of c0 *)
  SUBGOAL_THEN
   `ring_matrix_trace (rk:A ring) ((c0):A^2^2) =
    ring_mul rk z (ring_sub rk (ring_mul rk a a)
                               (ring_mul rk (ring_of_num rk 2) b)) /\
    ring_matrix_det (rk:A ring) ((c0):A^2^2) = ring_pow rk (ring_mul rk z b) 2`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `y0:B^2^2`; `sigma_norm_pow
     (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) 2
     (group_mul (general_linear_group rl:(B^2^2)group) (u) ((ring_mat2 (ring_0
     rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)))`]
      CBDOI_GL_CONJ_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c0:A^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c0:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    STRIP_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`]
      CBDD_RING_MONOMORPHISM_INJ) THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET; RING_MUL;
                 RING_SUB; RING_POW; RING_OF_NUM];
    ALL_TAC] THEN
  (* the discriminant of c0 and of z^-1 c0 *)
  ABBREV_TAC
   `ds:A = ring_sub rk (ring_pow rk a 2)
                       (ring_mul rk (ring_of_num rk 4) b)` THEN
  SUBGOAL_THEN `(ds:A) IN ring_carrier rk` ASSUME_TAC THENL
   [EXPAND_TAC "ds" THEN ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL;
                                       RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ds:A = ring_0 rk)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `gl2_regular_semisimple (rk:A ring) (c0)` THEN
    REWRITE_TAC[gl2_regular_semisimple] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CBDD_DISC_IDENTITY; FIELD_UNIT] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?c:A. ring_unit rk c /\ (u:B^2^2) = (ring_matrix_scalar rl
    ((j:A->B) c):B^2^2))`
  (LABEL_TAC "nosc") THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN `(j:A->B) c IN ring_carrier rl` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `~(ds:A = ring_0 rk)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `a:A = ring_mul rk (ring_of_num rk 2) c /\ b:A = ring_pow rk c 2`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`]
      CBDD_RING_MONOMORPHISM_INJ) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM;
                   RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW;
                   RING_HOMOMORPHISM_RING_OF_NUM] THENL
       [UNDISCH_TAC `ring_matrix_trace (rl:B ring) ((u):B^2^2) = (j:A->B) a`
         THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_TRACE_MAT2] THEN
        UNDISCH_TAC `(j:A->B) c IN ring_carrier rl` THEN
        CONV_TAC RING_RULE;
        UNDISCH_TAC `ring_matrix_det (rl:B ring) ((u):B^2^2) = (j:A->B) b` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2]];
      EXPAND_TAC "ds" THEN
      UNDISCH_TAC `b:A = ring_pow rk c 2` THEN
      UNDISCH_TAC `a:A = ring_mul rk (ring_of_num rk 2) c` THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      UNDISCH_TAC `(c:A) IN ring_carrier rk` THEN CONV_TAC RING_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(?e:A. e IN ring_carrier rk /\ ring_pow rk e 2 = ds)`
  (LABEL_TAC "nsq") THENL
   [USE_THEN "alt" MP_TAC THEN USE_THEN "nosc" MP_TAC THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace (rk:A ring) ((group_mul (general_linear_group
     rk:(A^2^2)group) ((ring_matrix_scalar rk (zi):A^2^2)) (c0)):A^2^2) =
    ring_sub rk (ring_mul rk a a) (ring_mul rk (ring_of_num rk 2) b) /\
    ring_matrix_det (rk:A ring) ((group_mul (general_linear_group
      rk:(A^2^2)group) ((ring_matrix_scalar rk (zi):A^2^2)) (c0)):A^2^2) =
      ring_pow rk b 2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[el 3 (CONJUNCTS (INST_TYPE [`:2`,`:N`]
      GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
                 RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2] THEN
    CONJ_TAC THEN
    UNDISCH_TAC `ring_mul rk zi z:A = ring_1 rk` THEN
    UNDISCH_TAC `(zi:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(z:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(b:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(a:A) IN ring_carrier rk` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* z^-1 c0 is elliptic *)
    SUBGOAL_THEN
     `ring_sub rk
       (ring_pow rk
         (ring_sub rk (ring_mul rk a a)
                      (ring_mul rk (ring_of_num rk 2) b)) 2)
       (ring_mul rk (ring_of_num rk 4) (ring_pow rk b 2)):A =
      ring_mul rk (ring_pow rk a 2) ds`
    SUBST1_TAC THENL
     [EXPAND_TAC "ds" THEN
      UNDISCH_TAC `(b:A) IN ring_carrier rk` THEN
      UNDISCH_TAC `(a:A) IN ring_carrier rk` THEN CONV_TAC RING_RULE;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_mul rk (ring_inv rk a) x:A` THEN
    SUBGOAL_THEN
     `ring_inv rk (a:A) IN ring_carrier rk /\
      ring_mul rk (ring_inv rk a) a = ring_1 rk`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC `ring_pow rk x 2:A = ring_mul rk (ring_pow rk a 2) ds` THEN
    UNDISCH_TAC `ring_mul rk (ring_inv rk a) a:A = ring_1 rk` THEN
    UNDISCH_TAC `ring_inv rk (a:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(ds:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(x:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(a:A) IN ring_carrier rk` THEN
    CONV_TAC RING_RULE;
    (* its determinant has absolute value 1 *)
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    (* the centralizer *)
    MATCH_MP_TAC CBDOI_GROUP_CENTRALIZER_CENTRAL_MUL THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CBDOI_GL_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
    (* the norm is regular *)
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `r:real`; `u:B^2^2`]
      CBDD_QUAT_SLICE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every elliptic c of GL2(rk) in the tube of z has the trace and            *)
(* determinant of the norm of u BETA z for some u in the slice: the          *)
(* embedding of the quadratic field and the square root, which stays in      *)
(* the twisted centralizer because it is unique.                             *)
(* ------------------------------------------------------------------------- *)

let CBDD_QUAT_EMBED_ROOT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z (r:real) (c:A^2^2).
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ n = 2 /\ ring_unit rk z /\ ~((?e. ring_unit (rl:B ring)
       e /\ algebra_norm (rk:A ring,rl) (j:A->B) e = z)) /\
     &0 < r /\ r < (fl:B->real)(ring_of_num rl n) pow 2 /\ (?c. c IN
       ring_carrier rl /\ (fl:B->real) c = r) /\
     c IN group_carrier(general_linear_group rk:(A^2^2)group) /\
     ~(?x. x IN ring_carrier rk /\ ring_pow rk x 2 = ring_sub (rk:A ring)
       (ring_pow rk (ring_matrix_trace rk ((c):A^2^2)) 2) (ring_mul rk
       (ring_of_num rk 4) (ring_matrix_det rk ((c):A^2^2)))) /\
     ring_matrix_mul rl (ring_matrix_scalar rl (ring_inv rl ((j:A->B)
       z)):B^2^2) ((ring_matrix_map j:A^2^2->B^2^2) c) IN gl2_unipotent_tube
       (rl:B ring,(fl:B->real)) (r * (fl:B->real)(ring_of_num rl n))
     ==> ?u. u IN (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl) (ring_1 rl)
       ((j:A->B) z) (ring_0 rl):B^2^2)) /\ u IN gl2_unipotent_tube (rl:B
       ring,(fl:B->real)) (r) /\
             ring_matrix_trace (rl:B ring) ((sigma_norm_pow
               (general_linear_group rl:(B^2^2)group) (ring_matrix_map
               s:B^2^2->B^2^2) n (group_mul (general_linear_group
               rl:(B^2^2)group) (u) ((ring_mat2 (ring_0 rl) (ring_1 rl)
               ((j:A->B) z) (ring_0 rl):B^2^2)))):B^2^2) = ring_matrix_trace
               (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2) c):B^2^2) /\
             ring_matrix_det (rl:B ring) ((sigma_norm_pow (general_linear_group
               rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
               (general_linear_group rl:(B^2^2)group) (u) ((ring_mat2 (ring_0
               rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)))):B^2^2) =
               ring_matrix_det (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2)
               c):B^2^2)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_GL2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "smh") (K ALL_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`]
    QUATERNION_TWISTED_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `(z:A) IN ring_carrier rk /\ ~(z = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (z:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `zi:A = ring_inv rk z` THEN
  SUBGOAL_THEN
   `(zi:A) IN ring_carrier rk /\ ring_unit rk zi /\
    ring_mul rk zi z = ring_1 rk /\ ring_inv rl ((j:A->B) z) = (j:A->B) zi`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zi" THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_INV; RING_MUL_LINV;
                 RING_HOMOMORPHISM_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix rk (c:A^2^2) /\ ring_unit rk (ring_matrix_det (rk:A
    ring) ((c):A^2^2))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group
     rk:(A^2^2)group)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `c1:A^2^2 = group_mul (general_linear_group rk:(A^2^2)group)
    ((ring_matrix_scalar rk (zi):A^2^2)) (c)` THEN
  SUBGOAL_THEN `(ring_matrix_scalar rk (zi):A^2^2) IN
    group_carrier(general_linear_group rk:(A^2^2)group)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN `(c1:A^2^2) IN group_carrier(general_linear_group
    rk:(A^2^2)group)` ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace (rk:A ring) ((c1):A^2^2) = ring_mul rk zi
     (ring_matrix_trace (rk:A ring) ((c):A^2^2)) /\
    ring_matrix_det (rk:A ring) ((c1):A^2^2) = ring_mul rk (ring_pow rk zi 2)
      (ring_matrix_det (rk:A ring) ((c):A^2^2))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN
    REWRITE_TAC[el 3 (CONJUNCTS (INST_TYPE [`:2`,`:N`]
      GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
                 RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace (rk:A ring) ((c):A^2^2) IN ring_carrier rk /\
     ring_matrix_det (rk:A ring) ((c):A^2^2) IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]; ALL_TAC] THEN
  (* the embedding *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `c1:A^2^2`]
    QUATERNION_TWISTED_CENTRALIZER_EMBED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(?x. x IN ring_carrier rk /\ ring_pow rk x 2 = ring_sub (rk:A ring)
       (ring_pow rk (ring_matrix_trace rk ((c):A^2^2)) 2) (ring_mul rk
       (ring_of_num rk 4) (ring_matrix_det rk ((c):A^2^2))))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_mul rk z x:A` THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) = `ring_pow:A ring->A->num->A`)) THEN
    UNDISCH_TAC `ring_mul rk zi z:A = ring_1 rk` THEN
    UNDISCH_TAC `ring_matrix_det (rk:A ring) ((c):A^2^2) IN ring_carrier rk`
      THEN
    UNDISCH_TAC `ring_matrix_trace (rk:A ring) ((c):A^2^2) IN ring_carrier rk`
      THEN
    UNDISCH_TAC `(zi:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(z:A) IN ring_carrier rk` THEN
    UNDISCH_TAC `(x:A) IN ring_carrier rk` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B^2^2) IN group_carrier(general_linear_group
    rl:(B^2^2)group)` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B^2^2) IN (twisted_centralizer (general_linear_group
     rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl)
     (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2))` THEN
    REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* y lies in the tube of radius r LAM *)
  SUBGOAL_THEN `(y:B^2^2) IN gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r *
    (fl:B->real)(ring_of_num rl 2))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_mul rl (ring_matrix_scalar rl (ring_inv rl ((j:A->B)
       z)):B^2^2) ((ring_matrix_map j:A^2^2->B^2^2) c) IN gl2_unipotent_tube
       (rl:B ring,(fl:B->real)) (r * (fl:B->real)(ring_of_num rl 2))`
    THEN ASM_REWRITE_TAC[CBDROOT_IN_TUBE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN
    SUBGOAL_THEN
     `ring_matrix rl ((ring_matrix_map j:A^2^2->B^2^2) c) /\ ring_matrix_trace
       (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2) c):B^2^2) =
       (j:A->B)(ring_matrix_trace (rk:A ring) ((c):A^2^2)) /\
      ring_matrix_det (rl:B ring) (((ring_matrix_map j:A^2^2->B^2^2) c):B^2^2)
        = (j:A->B)(ring_matrix_det (rk:A ring) ((c):A^2^2)) /\ (j:A->B) zi IN
        ring_carrier rl`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
        EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MATCH_MP_TAC RING_MATRIX_TRACE_MAP THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
                 RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2;
                 RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW];
    ALL_TAC] THEN
  (* the square root *)
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `2`; `r:real`]
    GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXISTS_TAC `c':B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rt:B^2^2->B^2^2`
   (MP_TAC o MATCH_MP CBDROOT_HOMEOMORPHIC_MAPS_ROOT)) THEN
  DISCH_THEN(MP_TAC o SPEC `y:B^2^2` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u:B^2^2 = rt(y:B^2^2)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B^2^2) IN group_carrier(general_linear_group
    rl:(B^2^2)group) /\ (ring_matrix_map s:B^2^2->B^2^2) u IN
    group_carrier(general_linear_group rl:(B^2^2)group)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `(u:B^2^2) IN gl2_unipotent_tube (rl:B ring,(fl:B->real))
       (r)` THEN
      REWRITE_TAC[CBDROOT_IN_TUBE] THEN SIMP_TAC[];
      USE_THEN "smh" MP_TAC THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_map s:B^2^2->B^2^2) y = group_mul
    (general_linear_group rl:(B^2^2)group) ((ring_matrix_map s:B^2^2->B^2^2) u)
    ((ring_matrix_map s:B^2^2->B^2^2) u) /\ group_mul (general_linear_group
    rl:(B^2^2)group) (u) (u) = y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_pow (general_linear_group rl:(B^2^2)group) (u:B^2^2) 2 =
     y` THEN
    ASM_SIMP_TAC[GROUP_POW_2] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[] THEN
    USE_THEN "smh" MP_TAC THEN REWRITE_TAC[group_homomorphism] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* v = BETA z s(u) (BETA z)^-1 is another square root of y in the tube *)
  ABBREV_TAC `v:B^2^2 = group_mul (general_linear_group rl:(B^2^2)group)
    ((ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2))
    (group_mul (general_linear_group rl:(B^2^2)group) ((ring_matrix_map
    s:B^2^2->B^2^2) u) (group_inv (general_linear_group rl:(B^2^2)group)
    ((ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2))))`
    THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r:real`]
    GL2_UNIPOTENT_TUBE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cj")
    (CONJUNCTS_THEN2 (LABEL_TAC "au") (K ALL_TAC))) THEN
  SUBGOAL_THEN `(ring_matrix_map s:B^2^2->B^2^2) u IN gl2_unipotent_tube (rl:B
    ring,(fl:B->real)) (r)` ASSUME_TAC THENL
   [USE_THEN "au" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:B^2^2) IN gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r)`
    ASSUME_TAC THENL
   [USE_THEN "cj" (MP_TAC o SPECL [`(ring_matrix_map s:B^2^2->B^2^2) u`;
     `group_inv (general_linear_group rl:(B^2^2)group) ((ring_mat2 (ring_0 rl)
     (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`; `(ring_mat2
      (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2)`] GROUP_INV_INV)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B^2^2) = u` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `2`; `r:real`;
                   `v:B^2^2`; `u:B^2^2`]
      GL2_POWER_INJECTIVE_UNIPOTENT_TUBE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `(v:B^2^2) IN group_carrier(general_linear_group
      rl:(B^2^2)group)` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_POW_2] THEN
    UNDISCH_TAC `(y:B^2^2) IN (twisted_centralizer (general_linear_group
      rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl)
      (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2))` THEN
    REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "v" THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B^2^2) IN (twisted_centralizer (general_linear_group
    rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) (ring_mat2 (ring_0 rl)
    (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2))` ASSUME_TAC THENL
   [REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(v:B^2^2) = u` THEN EXPAND_TAC "v" THEN GROUP_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `u:B^2^2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `r:real`; `u:B^2^2`]
    CBDD_QUAT_SLICE_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `c':B` THEN ASM_REWRITE_TAC[]; ALL_TAC]
     THEN
  DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix rl (y:B^2^2) /\ (j:A->B) z IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(y:B^2^2) IN group_carrier(general_linear_group
       rl:(B^2^2)group)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c:A^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c:A^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
               RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2] THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    ASM_SIMP_TAC[GSYM th1; GSYM th2; RING_MUL; RING_POW])) THEN
  CONJ_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `ring_mul rk zi z:A = ring_1 rk` THEN
  UNDISCH_TAC `ring_matrix_det (rk:A ring) ((c):A^2^2) IN ring_carrier rk` THEN
  UNDISCH_TAC `ring_matrix_trace (rk:A ring) ((c):A^2^2) IN ring_carrier rk`
    THEN
  UNDISCH_TAC `(zi:A) IN ring_carrier rk` THEN
  UNDISCH_TAC `(z:A) IN ring_carrier rk` THEN
  CONV_TAC RING_RULE);;

(* ------------------------------------------------------------------------- *)
(* Coupled measures give the windows of the twisted centralizer of d and of  *)
(* the centralizer of c0 the same measure (jm c0 = y0^-1 N(d) y0): the       *)
(* conjugation by y0 maps the first onto the image of the second, and        *)
(* preserves the determinant.                                                *)
(* ------------------------------------------------------------------------- *)

let CBDD_COUPLED_WINDOW = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (d:B^2^2) (c0:A^2^2) (y0:B^2^2)
    (nu1:(A^2^2)measure_space) (nu2:(B^2^2)measure_space) t (r:real).
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ (n = 2 \/ n = 3) /\ d IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ c0 IN
       group_carrier(general_linear_group rk:(A^2^2)group) /\
       gl2_regular_semisimple (rk:A ring) (c0) /\
     y0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
       (ring_matrix_map j:A^2^2->B^2^2) c0 = group_mul (general_linear_group
       rl:(B^2^2)group) (group_inv (general_linear_group rl:(B^2^2)group) (y0))
       (group_mul (general_linear_group rl:(B^2^2)group) (sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n (d)) (y0)) /\
     haar_measure (subgroup_generated (general_linear_group rk:(A^2^2)group)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c0}))
       (subtopology (general_linear_topology rk
       (mtopology(absolute_value_metric rk (fk:A->real))):(A^2^2)topology)
       (group_centralizer (general_linear_group rk:(A^2^2)group) {c0})) nu1 /\
       haar_measure (subgroup_generated (general_linear_group rl:(B^2^2)group)
       (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d))) (subtopology
       (general_linear_topology rl (mtopology(absolute_value_metric rl
       (fl:B->real))):(B^2^2)topology) (twisted_centralizer
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       (d))) nu2 /\
     twisted_coupled (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       j:A^2^2->B^2^2) y0 nu1 nu2 /\
     &0 < r /\ r < (fl:B->real)(ring_of_num rl n) pow 2 /\ (?c. c IN
       ring_carrier rl /\ (fl:B->real) c = r) /\
     (!a. a IN ring_carrier rk
          ==> ((fl:B->real)((j:A->B) a) = (fl:B->real)((j:A->B) t) <=>
            (fk:A->real) a = (fk:A->real) t) /\
              ((fl:B->real)((j:A->B) a) = &1 <=> (fk:A->real) a = &1))
     ==> measure_value nu2 {x | x IN twisted_centralizer (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) (d) /\
       ((fl:B->real)(ring_matrix_det rl ((x):B^2^2)) = &1 \/
       (fl:B->real)(ring_matrix_det rl ((x):B^2^2)) = (fl:B->real)((j:A->B)
       t))} =
         measure_value nu1 {x | x IN group_centralizer (general_linear_group
           rk:(A^2^2)group) {c0} /\ ((fk:A->real)(ring_matrix_det rk
           ((x):A^2^2)) = &1 \/ (fk:A->real)(ring_matrix_det rk ((x):A^2^2)) =
           (fk:A->real) t)}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "lcp deg d c0 reg y0 e0 hk hl cpl r0 r1 r2 abs" THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `n:num`] LOCAL_CYCLIC_PAIR_GL2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "smh" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "jmm" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "tcs" (el 7 (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(ring_matrix_map s:B^2^2->B^2^2) y0 IN
    group_carrier(general_linear_group rl:(B^2^2)group)` ASSUME_TAC THENL
   [USE_THEN "smh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `d1:B^2^2 = group_mul (general_linear_group rl:(B^2^2)group)
    (group_inv (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
    (general_linear_group rl:(B^2^2)group) (d) ((ring_matrix_map
    s:B^2^2->B^2^2) (y0)))` THEN
  SUBGOAL_THEN `(d1:B^2^2) IN group_carrier(general_linear_group
    rl:(B^2^2)group)` ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `n:num`; `d:B^2^2`; `y0:B^2^2`]
    TWISTED_NORM_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  (* the twisted centralizer of d1 is the image of the centralizer of c0 *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `n:num`; `d1:B^2^2`; `c0:A^2^2`;
                 `r:real`] REGULAR_SLICE_SEPARATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tc1" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`; `(ring_matrix_map
    s:B^2^2->B^2^2)`; `d:B^2^2`; `y0:B^2^2`]
    CBDOI_TWISTED_CENTRALIZER_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tcc" o CONJUNCT1) THEN
  USE_THEN "tcs" (MP_TAC o SPEC `d:B^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`(general_linear_group rl:(B^2^2)group)`;
    `(general_linear_topology rl (mtopology(absolute_value_metric rl
    (fl:B->real))):(B^2^2)topology)`; `twisted_centralizer
    (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
    (d)`; `nu2:(B^2^2)measure_space`]
    CBDOI_HAAR_SUBGROUP_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(general_linear_group rk:(A^2^2)group)`;
    `(general_linear_topology rk (mtopology(absolute_value_metric rk
    (fk:A->real))):(A^2^2)topology)`; `group_centralizer (general_linear_group
    rk:(A^2^2)group) {c0}`; `nu1:(A^2^2)measure_space`]
    CBDOI_HAAR_SUBGROUP_CARRIER) THEN
  ASM_REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x:B^2^2. x IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
     (ring_matrix_map s:B^2^2->B^2^2) (d) ==> x IN
     group_carrier(general_linear_group rl:(B^2^2)group)) /\
    (!x:A^2^2. x IN group_centralizer (general_linear_group rk:(A^2^2)group)
      {c0} ==> x IN group_carrier(general_linear_group rk:(A^2^2)group)) /\
    (!x:A^2^2. x IN group_carrier(general_linear_group rk:(A^2^2)group) ==>
      (ring_matrix_map j:A^2^2->B^2^2) x IN group_carrier(general_linear_group
      rl:(B^2^2)group))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "jmm" MP_TAC THEN
      REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* evaluate the two pushforward measures on the image of the window *)
  ABBREV_TAC `wk = {x:A^2^2 | x IN group_centralizer (general_linear_group
    rk:(A^2^2)group) {c0} /\ ((fk:A->real)(ring_matrix_det rk ((x):A^2^2)) = &1
    \/ (fk:A->real)(ring_matrix_det rk ((x):A^2^2)) = (fk:A->real) t)}` THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN wk <=> x IN group_centralizer (general_linear_group
     rk:(A^2^2)group) {c0} /\ ((fk:A->real)(ring_matrix_det rk ((x):A^2^2)) =
     &1 \/ (fk:A->real)(ring_matrix_det rk ((x):A^2^2)) = (fk:A->real) t)`
  (LABEL_TAC "inw") THENL
   [EXPAND_TAC "wk" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  USE_THEN "cpl" (MP_TAC o AP_TERM
   `\m:(B^2^2)measure_space.
       measure_value m (IMAGE (ring_matrix_map j:A^2^2->B^2^2)
         (wk:A^2^2->bool))` o
   REWRITE_RULE[twisted_coupled]) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\t:B^2^2. group_mul (general_linear_group rl:(B^2^2)group) (group_inv
     (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
     (general_linear_group rl:(B^2^2)group) (t) (y0))`;
     `group_carrier(general_linear_group rl:(B^2^2)group)`;
     `nu2:(B^2^2)measure_space`]
   PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 3 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`(ring_matrix_map j:A^2^2->B^2^2)`;
    `group_carrier(general_linear_group rl:(B^2^2)group)`;
    `nu1:(A^2^2)measure_space`]
   PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 3 o CONJUNCTS) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `IMAGE (ring_matrix_map j:A^2^2->B^2^2) (wk:A^2^2->bool) SUBSET
    group_carrier(general_linear_group rl:(B^2^2)group)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `s1 = s1' /\ s2 = s2'
    ==> measure_value (nu2:(B^2^2)measure_space) s1 =
        measure_value (nu1:(A^2^2)measure_space) s2
        ==> measure_value nu2 s1' = measure_value nu1 s2'`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:B^2^2` THEN
    ASM_CASES_TAC `(x:B^2^2) IN twisted_centralizer (general_linear_group
      rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) (d)` THEN
      ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B^2^2) IN group_carrier(general_linear_group
      rl:(B^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    (* the conjugate of x is the image of some x1 in the centralizer *)
    SUBGOAL_THEN `?x1:A^2^2. x1 IN group_centralizer (general_linear_group
      rk:(A^2^2)group) {c0} /\ group_mul (general_linear_group rl:(B^2^2)group)
      (group_inv (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
      (general_linear_group rl:(B^2^2)group) (x) (y0)) = (ring_matrix_map
      j:A^2^2->B^2^2) x1`
    (X_CHOOSE_THEN `x1:A^2^2` STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN `group_mul (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group) (y0)) (group_mul
       (general_linear_group rl:(B^2^2)group) (x) (y0)) IN IMAGE
       (ring_matrix_map j:A^2^2->B^2^2) (group_centralizer
       (general_linear_group rk:(A^2^2)group) {c0})` MP_TAC THENL
       [USE_THEN "tcc" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:B^2^2` THEN
        ASM_REWRITE_TAC[group_conjugation] THEN
        ASM_SIMP_TAC[GROUP_INV_INV];
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x1:A^2^2) IN group_carrier(general_linear_group
      rk:(A^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det (rl:B ring) ((x):B^2^2) =
      (j:A->B)(ring_matrix_det (rk:A ring) ((x1):A^2^2))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rl:B ring`; `y0:B^2^2`; `x:B^2^2`]
        CBDOI_GL_CONJ_TRACE_DET) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x1:A^2^2) IN group_carrier(general_linear_group
        rk:(A^2^2)group)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x2:A^2^2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x1:A^2^2 = x2` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(ISPECL [`(general_linear_group rk:(A^2^2)group)`;
        `(general_linear_group rl:(B^2^2)group)`; `(ring_matrix_map
        j:A^2^2->B^2^2)`]
        CBDD_GROUP_MONOMORPHISM_INJ) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `x1:A^2^2` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A^2^2` THEN
    ASM_CASES_TAC `(x:A^2^2) IN group_centralizer (general_linear_group
      rk:(A^2^2)group) {c0}` THEN ASM_REWRITE_TAC[] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x2:A^2^2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `x:A^2^2 = x2` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC(ISPECL [`(general_linear_group rk:(A^2^2)group)`;
        `(general_linear_group rl:(B^2^2)group)`; `(ring_matrix_map
        j:A^2^2->B^2^2)`]
        CBDD_GROUP_MONOMORPHISM_INJ) THEN ASM_SIMP_TAC[];
      DISCH_TAC THEN EXISTS_TAC `x:A^2^2` THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Theorem D.                                                                *)
(* ========================================================================= *)

let MATCH_QUATERNION = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
     local_cyclic_pair (rk:A ring,(fk:A->real)) (rl:B ring,(fl:B->real))
       (j:A->B) s n /\ n = 2
     ==> ?r. &0 < r /\
             !z (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
                (ph:B^2^2->complex).
                ring_unit rk z /\ ~((?e. ring_unit (rl:B ring) e /\
                  algebra_norm (rk:A ring,rl) (j:A->B) e = z)) /\
                haar_measure (general_linear_group rl:(B^2^2)group)
                  (general_linear_topology rl (mtopology(absolute_value_metric
                  rl (fl:B->real))):(B^2^2)topology) mul /\ haar_measure
                  (general_linear_group rk:(A^2^2)group)
                  (general_linear_topology rk (mtopology(absolute_value_metric
                  rk (fk:A->real))):(A^2^2)topology) muk /\ is_test_fn_on
                  (general_linear_topology rl (mtopology(absolute_value_metric
                  rl (fl:B->real))):(B^2^2)topology) (ph) /\
                (!g. g IN group_carrier(general_linear_group rl:(B^2^2)group)
                  /\ ~(g IN twisted_norm_tube (rl:B ring,(fl:B->real)) s n
                  ((j:A->B) z) (r)) ==> ph g = Cx(&0))
                ==> ?f. is_test_fn_on (general_linear_topology rk
                  (mtopology(absolute_value_metric rk
                  (fk:A->real))):(A^2^2)topology) (f) /\ are_matching_on rk
                  (mtopology(absolute_value_metric (rk:A ring) (fk:A->real)))
                  rl (mtopology(absolute_value_metric (rl:B ring)
                  (fl:B->real))) (j:A->B) s n mul muk (ph) (f)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[] THEN DISCH_TAC
 THEN
  (* the fields, the radius *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CBDD_FACTS_THEN
   (ISPECL [`rl:B ring`; `fl:B->real`] CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE)
   (fun ths -> MAP_EVERY (fun k -> ASSUME_TAC(el k ths)) [2; 3]) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `2`] CBDA_RADIUS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rad")))) THEN
  SUBGOAL_THEN `&0 < (fl:B->real)(ring_of_num rl 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `rl:B ring` THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    UNDISCH_TAC `ring_char (rl:B ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `r0 * (fl:B->real)(ring_of_num rl 2)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`z:A`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
    `ph:B^2^2->complex`] THEN
  INTRO_TAC "zu nn haarl haark testl supp"
 THEN
  (* the groups *)
  CBDD_FACTS_THEN (ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`;
    `fl:B->real`; `j:A->B`; `s:B->B`; `2`] LOCAL_CYCLIC_PAIR_GL2) (fun ths ->
    LABEL_TAC "smh" (el 0 ths) THEN
    LABEL_TAC "smc" (el 2 ths) THEN
    LABEL_TAC "jmm" (el 3 ths) THEN
    LABEL_TAC "jme" (el 4 ths) THEN
    LABEL_TAC "tcs" (el 7 ths)) THEN
  CBDD_FACTS_THEN
   (ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) (fun ths ->
    MAP_EVERY (fun k -> ASSUME_TAC(el k ths)) [0; 1; 2; 3] THEN
    LABEL_TAC "small" (el 7 ths)) THEN
  CBDD_FACTS_THEN
   (ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) (fun ths ->
    MAP_EVERY (fun k -> ASSUME_TAC(el k ths)) [0; 1; 4; 5; 6]) THEN
  CBDOI_FACTS_TAC
   (ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY)
   [3; 5; 8] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`]
    QUATERNION_TWISTED_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))
 THEN
  (* abbreviations *)
  ABBREV_TAC `gl = (general_linear_group rl:(B^2^2)group)` THEN
  ABBREV_TAC `gk = (general_linear_group rk:(A^2^2)group)` THEN
  ABBREV_TAC `tl = (general_linear_topology rl (mtopology(absolute_value_metric
    rl (fl:B->real))):(B^2^2)topology)` THEN
  ABBREV_TAC `tk = (general_linear_topology rk (mtopology(absolute_value_metric
    rk (fk:A->real))):(A^2^2)topology)` THEN
  ABBREV_TAC `sm = (ring_matrix_map s:B^2^2->B^2^2)` THEN
  ABBREV_TAC `jm = (ring_matrix_map j:A^2^2->B^2^2)` THEN
  ABBREV_TAC `d0 = (ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0
    rl):B^2^2)`
  THEN ABBREV_TAC `hh = twisted_centralizer (gl:(B^2^2)group) (sm:B^2^2->B^2^2)
    (d0:B^2^2)`
 THEN
  (* hh is a closed subgroup; its Haar measure *)
  USE_THEN "tcs" (MP_TAC o SPEC `d0:B^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `topspace (tl:(B^2^2)topology) = group_carrier(gl:(B^2^2)group) /\ topspace
     (tk:(A^2^2)topology) = group_carrier(gk:(A^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1
      (GEN_REWRITE_RULE I [topological_group] th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B^2^2. x IN hh ==> x IN group_carrier(gl:(B^2^2)group)) /\
    (!x:B^2^2. x IN hh ==> group_inv (gl:(B^2^2)group) (x) IN hh) /\
    (!x y:B^2^2. x IN hh /\ y IN hh ==> group_mul (gl:(B^2^2)group) (x) (y) IN
      hh) /\
    group_id (gl:(B^2^2)group) IN hh /\
    (!x:B^2^2. x IN group_carrier(gl:(B^2^2)group) ==> (sm:B^2^2->B^2^2) x IN
      group_carrier(gl:(B^2^2)group))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(hh:B^2^2->bool) subgroup_of (gl:(B^2^2)group)` THEN
    USE_THEN "smh" MP_TAC THEN
    REWRITE_TAC[subgroup_of; SUBSET; group_homomorphism; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `hh:B^2^2->bool`]
    CBDD_GL_CLOSED_SUBGROUP_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `et:(B^2^2)measure_space`)
 THEN
  (* the support of ph, compactness modulo hh, the weight *)
  USE_THEN "testl" (MP_TAC o CONJUNCT2 o REWRITE_RULE[is_test_fn_on]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cph:B^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sph"))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `d0:B^2^2`; `r0:real`;
                 `cph:B^2^2->bool`] CENTRAL_SLICE_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wc:B^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wcp"))) THEN
  MP_TAC(ISPECL [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `hh:B^2^2->bool`;
                 `et:(B^2^2)measure_space`; `wc:B^2^2->bool`]
    DESCENT_WEIGHT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:B^2^2->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "alw")))) THEN
  ABBREV_TAC
   `yy = {x:B^2^2 | ?h y. h IN hh /\ y IN wc /\ x = group_mul (gl:(B^2^2)group)
     (h) (y)}` THEN
  SUBGOAL_THEN
   `(yy:B^2^2->bool) SUBSET group_carrier(gl:(B^2^2)group) /\
    (!h y:B^2^2. h IN hh /\ y IN yy ==> group_mul (gl:(B^2^2)group) (h) (y) IN
      yy) /\
    (!x:B^2^2. x IN yy
         ==> measure_real_integral et (\h. al(group_mul (gl:(B^2^2)group)
           (group_inv (gl:(B^2^2)group) (h)) (x))) = &1)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!y:B^2^2. y IN wc ==> y IN group_carrier(gl:(B^2^2)group)`
     ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE o
        check (fun th -> rand(concl th) = `wc:B^2^2->bool`)) THEN
      ASM_REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    EXPAND_TAC "yy" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      MAP_EVERY X_GEN_TAC [`h:B^2^2`; `y:B^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h1:B^2^2` (X_CHOOSE_THEN `y1:B^2^2`
         STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`group_mul (gl:(B^2^2)group) (h) (h1)`; `y1:B^2^2`]
        THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:B^2^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `h1:B^2^2` (X_CHOOSE_THEN `y1:B^2^2`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "alw" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]
 THEN
  (* the uniformizer, the window, the absolute value of the determinant *)
  MP_TAC(ISPEC `rk:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `local_field_absolute_value (rk:A ring) (fk:A->real)` THEN
     REWRITE_TAC[local_field_absolute_value] THEN
    SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `t:A`)] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `t:A`] CBDD_QUAT_ABS_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CBDD_FOLD_THEN (fun ths ->
    MAP_EVERY (fun k -> ASSUME_TAC(el k ths)) [0; 1; 2] THEN
    LABEL_TAC "ab1" (el 3 ths) THEN LABEL_TAC "abs" (el 4 ths) THEN
    LABEL_TAC "dvz" (el 5 ths))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `t:A`]
    QUATERNION_TWISTED_CENTRALIZER_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = (fl:B->real)((j:A->B) t)` THEN
  ABBREV_TAC `dw = {x:B^2^2 | x IN hh /\ ((fl:B->real)(ring_matrix_det (rl:B
    ring) ((x):B^2^2)) = &1 \/
                                          (fl:B->real)(ring_matrix_det (rl:B
                                            ring) ((x):B^2^2)) = q)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `(!x:B^2^2. x IN dw
               ==> x IN hh /\ ((fl:B->real)(ring_matrix_det (rl:B ring)
                 ((x):B^2^2)) = &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
                 ((x):B^2^2)) = q)) /\
    (!x:B^2^2. x IN hh /\ ((fl:B->real)(ring_matrix_det (rl:B ring)
      ((x):B^2^2)) = &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
      ((x):B^2^2)) = q)
               ==> x IN dw) /\
    (dw:B^2^2->bool) SUBSET hh`
  (CONJUNCTS_THEN2 (LABEL_TAC "dwE")
    (CONJUNCTS_THEN2 (LABEL_TAC "dwI") ASSUME_TAC)) THENL
   [EXPAND_TAC "dw" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CBDD_FACTS_THEN (ISPECL [`rl:B ring`; `fl:B->real`] CBDOI_GL2_ABS_DET)
   (fun ths -> LABEL_TAC "dm" (el 0 ths) THEN LABEL_TAC "dp" (el 1 ths)) THEN
  CBDD_FACTS_THEN
   (ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
            `j:A->B`; `s:B->B`; `2`; `z:A`; `t:A`] CBDD_QUAT_SCALAR)
   (fun ths -> MAP_EVERY (fun k -> ASSUME_TAC(el k ths)) [0; 1; 2; 3] THEN
               LABEL_TAC "tcen" (el 4 ths))
 THEN
  (* the fibre integral psi and the window integral theta *)
  ABBREV_TAC
   `psi = \u:B^2^2. measure_integral mul
            (\x:B^2^2. al x % (ph:B^2^2->complex)(group_mul (gl:(B^2^2)group)
              (group_inv (gl:(B^2^2)group) (x)) (group_mul (gl:(B^2^2)group)
              (group_mul (gl:(B^2^2)group) (u) (d0)) ((sm:B^2^2->B^2^2)
              (x)))))` THEN
  SUBGOAL_THEN
   `!u:B^2^2. measure_integral mul
               (\x:B^2^2. al x % (ph:B^2^2->complex)(group_mul
                 (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group) (x)) (group_mul
                 (gl:(B^2^2)group) (group_mul (gl:(B^2^2)group) (u) (d0))
                 ((sm:B^2^2->B^2^2) (x))))) =
              psi u`
  (LABEL_TAC "psi") THENL
   [EXPAND_TAC "psi" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gl:(B^2^2)group`; `tl:(B^2^2)topology`;
                 `sm:B^2^2->B^2^2`; `mul:(B^2^2)measure_space`;
                 `hh:B^2^2->bool`; `d0:B^2^2`; `ph:B^2^2->complex`;
                 `al:B^2^2->real`] DESCENT_TEST_FN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `theta = \u:B^2^2. measure_integral et
              (\h:B^2^2. (if h IN dw then &1 else &0) %
                         (psi:B^2^2->complex)(group_mul (gl:(B^2^2)group)
                           (group_inv (gl:(B^2^2)group) (h)) (group_mul
                           (gl:(B^2^2)group) (u) (h))))` THEN
  SUBGOAL_THEN
   `!u:B^2^2. measure_integral et
               (\h:B^2^2. (if h IN dw then &1 else &0) %
                          (psi:B^2^2->complex)(group_mul (gl:(B^2^2)group)
                            (group_inv (gl:(B^2^2)group) (h)) (group_mul
                            (gl:(B^2^2)group) (u) (h)))) =
              theta u`
  (LABEL_TAC "theta") THENL
   [EXPAND_TAC "theta" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `hh:B^2^2->bool`;
                 `et:(B^2^2)measure_space`; `dw:B^2^2->bool`;
                 `psi:B^2^2->complex`]
    CBDD_WINDOW_INTEGRAL_LOCALLY_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "thlc")
 THEN
  (* the level sets of the absolute value of the determinant are closed *)
  SUBGOAL_THEN
   `!rho. closed_in (tl:(B^2^2)topology) {x:B^2^2 | x IN
     group_carrier(gl:(B^2^2)group) /\ (fl:B->real)(ring_matrix_det (rl:B ring)
     ((x):B^2^2)) = rho}`
  (LABEL_TAC "shell") THENL
   [X_GEN_TAC `rho:real` THEN
    SUBGOAL_THEN
     `{x:B^2^2 | x IN group_carrier(gl:(B^2^2)group) /\
       (fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) = rho} =
      {x | x IN topspace (tl:(B^2^2)topology) /\ (\g:B^2^2.
        (fl:B->real)(ring_matrix_det (rl:B ring) ((g):B^2^2))) x IN {rho}}`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_SING] THEN
    MP_TAC(ISPECL
     [`(tl:(B^2^2)topology)`; `(mtopology(absolute_value_metric (rl:B ring)
       (fl:B->real)))`; `euclideanreal`; `\g:B^2^2. ring_matrix_det (rl:B ring)
       ((g):B^2^2)`; `fl:B->real`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[o_DEF; CBDD_CONTINUOUS_MAP_ABSOLUTE_VALUE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] CBDROOT_CONTINUOUS_GL2) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B^2^2. x IN group_carrier(gl:(B^2^2)group) ==>
     (fl:B->real)(ring_matrix_det (rl:B ring) ((group_inv (gl:(B^2^2)group)
     (x)):B^2^2)) = inv((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2))))
     /\
    (fl:B->real)(ring_matrix_det (rl:B ring) ((group_id
      (gl:(B^2^2)group)):B^2^2)) = &1`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "dm" (MP_TAC o SPECL [`group_id (gl:(B^2^2)group)`; `group_id
       (gl:(B^2^2)group)`]) THEN
      USE_THEN "dp" (MP_TAC o SPEC `group_id (gl:(B^2^2)group)`) THEN
      SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN CONV_TAC REAL_FIELD;
      DISCH_TAC THEN X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
      USE_THEN "dm" (MP_TAC o SPECL [`group_inv (gl:(B^2^2)group) (x)`;
        `x:B^2^2`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(gl:(B^2^2)group)`; `x:B^2^2`] GROUP_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "dp" (MP_TAC o SPEC `x:B^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC]
 THEN
  (* KEY: the twisted orbital integral at u d0, and the invariance of theta *)
  SUBGOAL_THEN
   `!(u:B^2^2) (nu:(B^2^2)measure_space).
        u IN hh /\ u IN gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r0) /\
          gl2_regular_semisimple (rl:B ring) (sigma_norm_pow (gl:(B^2^2)group)
          (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))) /\
        haar_measure (subgroup_generated (gl:(B^2^2)group) (twisted_centralizer
          (gl:(B^2^2)group) (sm:B^2^2->B^2^2) (group_mul (gl:(B^2^2)group) (u)
          (d0)))) (subtopology (tl:(B^2^2)topology) (twisted_centralizer
          (gl:(B^2^2)group) (sm:B^2^2->B^2^2) (group_mul (gl:(B^2^2)group) (u)
          (d0)))) nu
        ==> &0 < measure_value nu
                  {x | x IN twisted_centralizer (gl:(B^2^2)group)
                    (sm:B^2^2->B^2^2) (group_mul (gl:(B^2^2)group) (u) (d0)) /\
                       ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) =
                         &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
                         ((x):B^2^2)) = q)} /\
            is_twisted_orbital_integral_on (gl:(B^2^2)group)
              (tl:(B^2^2)topology) (sm:B^2^2->B^2^2) (group_mul
              (gl:(B^2^2)group) (u) (d0)) mul nu (ph) (Cx(inv(measure_value nu
                  {x | x IN twisted_centralizer (gl:(B^2^2)group)
                    (sm:B^2^2->B^2^2) (group_mul (gl:(B^2^2)group) (u) (d0)) /\
                       ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) =
                         &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
                         ((x):B^2^2)) = q)})) *
                (theta:B^2^2->complex) u) /\
            (!y. y IN hh
                 ==> (theta:B^2^2->complex)(group_mul (gl:(B^2^2)group)
                   (group_inv (gl:(B^2^2)group) (y)) (group_mul
                   (gl:(B^2^2)group) (u) (y))) =
                     theta u)`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:B^2^2) IN group_carrier(gl:(B^2^2)group) /\ group_mul
      (gl:(B^2^2)group) (u) (d0) IN group_carrier(gl:(B^2^2)group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "tcs" (MP_TAC o SPEC `group_mul (gl:(B^2^2)group) (u) (d0)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    ABBREV_TAC `tt = twisted_centralizer (gl:(B^2^2)group) (sm:B^2^2->B^2^2)
      (group_mul (gl:(B^2^2)group) (u) (d0))` THEN
    SUBGOAL_THEN
     `(!x:B^2^2. x IN tt ==> x IN hh /\ group_mul (gl:(B^2^2)group) (x) (u) =
       group_mul (gl:(B^2^2)group) (u) (x)) /\
      (!x:B^2^2. x IN hh /\ group_mul (gl:(B^2^2)group) (x) (u) = group_mul
        (gl:(B^2^2)group) (u) (x) ==> x IN tt)`
    (CONJUNCTS_THEN2 (LABEL_TAC "ttE") (LABEL_TAC "ttI")) THENL
     [MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                     `j:A->B`; `s:B->B`; `2`; `z:A`; `d0:B^2^2`; `r0:real`;
                     `u:B^2^2`] CENTRAL_SLICE_CENTRALIZER) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(tt:B^2^2->bool) SUBSET hh /\ (!x:B^2^2. x IN tt ==> x IN hh) /\
      (!x:B^2^2. x IN tt ==> x IN group_carrier(gl:(B^2^2)group)) /\ group_id
        (gl:(B^2^2)group) IN tt`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ p /\ q /\ r`) THEN
      CONJ_TAC THENL
       [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
         `!x:B^2^2. x IN tt ==> x IN hh /\ group_mul (gl:(B^2^2)group) (x) (u)
           = group_mul (gl:(B^2^2)group) (u) (x)`)) THEN
        SIMP_TAC[];
        DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(tt:B^2^2->bool) subgroup_of (gl:(B^2^2)group)` THEN
        REWRITE_TAC[subgroup_of] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{x:B^2^2 | x IN tt /\
                 ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) = &1 \/
                   (fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) = q)}
                   =
      tt INTER dw`
    (LABEL_TAC "wdw") THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B^2^2` THEN
      ASM_CASES_TAC `(x:B^2^2) IN tt` THEN ASM_REWRITE_TAC[] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "dwI" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
         `!x:B^2^2. x IN dw
                    ==> x IN hh /\
                        ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2))
                          = &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
                          ((x):B^2^2)) = q)`))
        THEN SIMP_TAC[]];
      ALL_TAC] THEN
    (* the windows of tt *)
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `tt:B^2^2->bool`;
      `nu:(B^2^2)measure_space`; `\x:B^2^2. (fl:B->real)(ring_matrix_det (rl:B
        ring) ((x):B^2^2))`;
      `(ring_matrix_scalar rl ((j:A->B) t):B^2^2)`; `q:real`] CBDD_HAAR_WINDOW)
        THEN
    REMOVE_THEN "wdw" (fun wdw ->
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN USE_THEN "dm" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[];
          USE_THEN "ttI" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          ASM_REAL_ARITH_TAC;
          X_GEN_TAC `rho:real` THEN
          SUBGOAL_THEN
           `{x:B^2^2 | x IN tt /\ (fl:B->real)(ring_matrix_det (rl:B ring)
             ((x):B^2^2)) = rho} =
            tt INTER {x | x IN group_carrier(gl:(B^2^2)group) /\
              (fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) = rho}`
          SUBST1_TAC THENL
           [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
            X_GEN_TAC `x:B^2^2` THEN
            ASM_CASES_TAC `(x:B^2^2) IN tt` THEN ASM_SIMP_TAC[];
            MATCH_MP_TAC CLOSED_IN_INTER THEN ASM_REWRITE_TAC[]];
          REWRITE_TAC[wdw] THEN
          MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[]];
        DISCH_THEN(LABEL_TAC "win")] THEN
      LABEL_TAC "wdw" wdw) THEN
    ABBREV_TAC
     `cn = measure_value nu
            {x:B^2^2 | x IN tt /\
                       ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) =
                         &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
                         ((x):B^2^2)) = q)}` THEN
    (* the section property of the window, for every g in hh *)
    SUBGOAL_THEN
     `!g:B^2^2. g IN hh
        ==> {x:B^2^2 | x IN tt /\ group_mul (gl:(B^2^2)group) (x) (g) IN dw} IN
          measure_finite nu /\
            measure_value nu {x:B^2^2 | x IN tt /\ group_mul (gl:(B^2^2)group)
              (x) (g) IN dw} = cn`
    (LABEL_TAC "sec") THENL
     [X_GEN_TAC `g:B^2^2` THEN DISCH_TAC THEN
      USE_THEN "dvz" (MP_TAC o SPEC `g:B^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
      USE_THEN "win" (MP_TAC o SPEC `--m:int`) THEN
      MATCH_MP_TAC EQ_IMP THEN
      SUBGOAL_THEN
       `{x:B^2^2 | x IN tt /\ group_mul (gl:(B^2^2)group) (x) (g) IN dw} =
        {x | x IN tt /\ ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2))
          = q zpow (--m) \/
                         (fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2))
                           = q zpow (--m + &1))}`
       (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B^2^2` THEN
      ASM_CASES_TAC `(x:B^2^2) IN tt` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:B^2^2) IN hh /\ group_mul (gl:(B^2^2)group) (x) (g) IN
        hh` STRIP_ASSUME_TAC
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (gl:(B^2^2)group) (x) (g) IN dw <=>
        (fl:B->real)(ring_matrix_det (rl:B ring) ((group_mul (gl:(B^2^2)group)
          (x) (g)):B^2^2)) = &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
          ((group_mul (gl:(B^2^2)group) (x) (g)):B^2^2)) = q`
      SUBST1_TAC THENL
       [EXPAND_TAC "dw" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "dm" (MP_TAC o SPECL [`x:B^2^2`; `g:B^2^2`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < q zpow m` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_ZPOW_LT]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_LT_IMP_NZ; REAL_ZPOW_NEG;
                   REAL_ZPOW_1] THEN
      UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    (* its measure is positive *)
    SUBGOAL_THEN `&0 < cn` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`subgroup_generated (gl:(B^2^2)group) (tt:B^2^2->bool)`;
        `subtopology (tl:(B^2^2)topology) (tt:B^2^2->bool)`;
          `nu:(B^2^2)measure_space`;
        `tt INTER dw:B^2^2->bool`] HAAR_MEASURE_OPEN_POS) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_SUBSET THEN
          EXISTS_TAC `hh:B^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `hh INTER dw = dw:B^2^2->bool` SUBST1_TAC THENL
           [UNDISCH_TAC `(dw:B^2^2->bool) SUBSET hh` THEN SET_TAC[];
            ASM_REWRITE_TAC[]];
          REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
          EXISTS_TAC `group_id (gl:(B^2^2)group)` THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "dwI" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        USE_THEN "wdw" (SUBST1_TAC o SYM) THEN
        USE_THEN "win" (MP_TAC o SPEC `&0:int`) THEN
        REWRITE_TAC[REAL_ZPOW_0; INT_ADD_LID; REAL_ZPOW_1] THEN
        ASM_REWRITE_TAC[measure_null] THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`nu:(B^2^2)measure_space`;
          `{x:B^2^2 | x IN tt /\
                      ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) =
                        &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
                        ((x):B^2^2)) = q)}`]
          MEASURE_VALUE_POS) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REMOVE_THEN "wdw" (K ALL_TAC) THEN
    (* the hypothesis on the support *)
    SUBGOAL_THEN
     `!x:B^2^2. x IN group_carrier(gl:(B^2^2)group) /\
       ~((ph:B^2^2->complex)(group_mul (gl:(B^2^2)group) (group_inv
       (gl:(B^2^2)group) (x)) (group_mul (gl:(B^2^2)group) (group_mul
       (gl:(B^2^2)group) (u) (d0)) ((sm:B^2^2->B^2^2) (x)))) =
                              Cx(&0))
                ==> x IN yy`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B^2^2` THEN STRIP_TAC THEN
      EXPAND_TAC "yy" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "wcp" MATCH_MP_TAC THEN EXISTS_TAC `u:B^2^2` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "sph" (MP_TAC o SPEC `group_mul (gl:(B^2^2)group) (group_inv
        (gl:(B^2^2)group) (x)) (group_mul (gl:(B^2^2)group) (group_mul
        (gl:(B^2^2)group) (u) (d0)) ((sm:B^2^2->B^2^2) (x)))`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `sm:B^2^2->B^2^2`;
        `mul:(B^2^2)measure_space`; `hh:B^2^2->bool`;
        `et:(B^2^2)measure_space`; `d0:B^2^2`; `ph:B^2^2->complex`;
        `al:B^2^2->real`; `yy:B^2^2->bool`; `tt:B^2^2->bool`;
        `nu:(B^2^2)measure_space`; `u:B^2^2`; `dw:B^2^2->bool`; `cn:real`]
        CBDD_DESCENT_WINDOW) THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    X_GEN_TAC `y:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `sm:B^2^2->B^2^2`;
      `mul:(B^2^2)measure_space`; `hh:B^2^2->bool`;
      `et:(B^2^2)measure_space`; `d0:B^2^2`; `ph:B^2^2->complex`;
      `al:B^2^2->real`; `yy:B^2^2->bool`; `tt:B^2^2->bool`;
      `nu:(B^2^2)measure_space`; `u:B^2^2`; `dw:B^2^2->bool`; `cn:real`;
      `y:B^2^2`] CBDD_WINDOW_INTEGRAL_CONJUGATE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `{t:B^2^2 | t IN tt /\ group_mul (gl:(B^2^2)group) (group_inv
         (gl:(B^2^2)group) (y)) (group_mul (gl:(B^2^2)group) (t) (x)) IN dw} =
        {t | t IN tt /\ group_mul (gl:(B^2^2)group) (t) (group_mul
          (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group) (y)) (x)) IN dw}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t':B^2^2` THEN
        ASM_CASES_TAC `(t':B^2^2) IN tt` THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(t':B^2^2) IN hh /\ group_inv (gl:(B^2^2)group) (y) IN hh /\
          group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group) (y))
            (group_mul (gl:(B^2^2)group) (t') (x)) IN hh /\ group_mul
            (gl:(B^2^2)group) (t') (group_mul (gl:(B^2^2)group) (group_inv
            (gl:(B^2^2)group) (y)) (x)) IN hh`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        EXPAND_TAC "dw" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(fl:B->real)(ring_matrix_det (rl:B ring) ((group_mul
           (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group) (y)) (group_mul
           (gl:(B^2^2)group) (t') (x))):B^2^2)) =
          (fl:B->real)(ring_matrix_det (rl:B ring) ((group_mul
            (gl:(B^2^2)group) (t') (group_mul (gl:(B^2^2)group) (group_inv
            (gl:(B^2^2)group) (y)) (x))):B^2^2))`
         (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN REAL_ARITH_TAC;
        USE_THEN "sec" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`v1:complex`; `v2:complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                     `j:A->B`; `s:B->B`; `2`; `mul:(B^2^2)measure_space`;
                     `nu:(B^2^2)measure_space`; `group_mul (gl:(B^2^2)group)
                       (u) (d0)`;
                     `ph:B^2^2->complex`; `v1:complex`; `v2:complex`]
        TWISTED_ORBITAL_INTEGRAL_UNIQUE_PAIR) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]
 THEN
  (* the invariance of theta without a measure *)
  SUBGOAL_THEN
   `!u y:B^2^2. u IN hh /\ u IN gl2_unipotent_tube (rl:B ring,(fl:B->real))
     (r0) /\ y IN hh
                ==> (theta:B^2^2->complex)(group_mul (gl:(B^2^2)group)
                  (group_inv (gl:(B^2^2)group) (y)) (group_mul
                  (gl:(B^2^2)group) (u) (y))) = theta u`
  (LABEL_TAC "t1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `r0:real`; `u:B^2^2`]
      CBDD_QUAT_SLICE_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                     `j:A->B`; `s:B->B`; `2`; `z:A`; `c:A`]
        CBDD_QUAT_SCALAR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPEC `y:B^2^2` (el 4 (CONJUNCTS th)))) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(y:B^2^2) IN group_carrier(gl:(B^2^2)group) /\
        (ring_matrix_scalar rl ((j:A->B) c):B^2^2) IN
        group_carrier(gl:(B^2^2)group)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      AP_TERM_TAC THEN GROUP_TAC;
      MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `twisted_centralizer
        (gl:(B^2^2)group) (sm:B^2^2->B^2^2) (group_mul (gl:(B^2^2)group) (u)
        (d0))`]
        CBDD_GL_CLOSED_SUBGROUP_HAAR_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [USE_THEN "tcs" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `nu:(B^2^2)measure_space`) THEN
      USE_THEN "key" (MP_TAC o SPECL
       [`u:B^2^2`; `nu:(B^2^2)measure_space`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B^2^2` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC]
 THEN
  (* the slice sl = hh meet OM(r0): compact *)
  ABBREV_TAC `sl = {u:B^2^2 | u IN hh /\ u IN gl2_unipotent_tube (rl:B
    ring,(fl:B->real)) (r0)}` THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r0:real`]
    GL2_UNIPOTENT_TUBE_CLOPEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r0:real`] CBDD_TUBE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tube") THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r0:real`]
    GL2_UNIPOTENT_TUBE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tcj" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(!u:B^2^2. u IN sl ==> u IN hh /\ u IN gl2_unipotent_tube (rl:B
     ring,(fl:B->real)) (r0) /\ u IN group_carrier(gl:(B^2^2)group)) /\
    (!u:B^2^2. u IN hh /\ u IN gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r0)
      ==> u IN sl)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wwE") (LABEL_TAC "wwI")) THENL
   [EXPAND_TAC "sl" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact_in (tl:(B^2^2)topology) (sl:B^2^2->bool)` ASSUME_TAC
    THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `dw:B^2^2->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `u:B^2^2` THEN
      USE_THEN "wwE" (fun th ->
        DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
      USE_THEN "dwI" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tube" (MP_TAC o SPEC `u:B^2^2`) THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `sl = hh INTER gl2_unipotent_tube (rl:B ring,(fl:B->real))
        (r0)` SUBST1_TAC THENL
       [EXPAND_TAC "sl" THEN SET_TAC[];
        MATCH_MP_TAC CLOSED_IN_INTER THEN ASM_REWRITE_TAC[]]];
    ALL_TAC]
 THEN
  (* trace and determinant of the norm are continuous on the slice *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
    `j:A->B`; `s:B->B`; `2`] TWISTED_NORM_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] CBDROOT_CONTINUOUS_GL2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ctr") (LABEL_TAC "cdet"))) THEN
  SUBGOAL_THEN
   `continuous_map ((tl:(B^2^2)topology),(tl:(B^2^2)topology)) (\u:B^2^2.
     sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (group_mul
     (gl:(B^2^2)group) (u) (d0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`tl:(B^2^2)topology`; `tl:(B^2^2)topology`; `tl:(B^2^2)topology`;
      `\u:B^2^2. group_mul (gl:(B^2^2)group) (u) (d0)`; `\d:B^2^2.
        sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (d)`]
     CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`gl:(B^2^2)group`; `tl:(B^2^2)topology`; `tl:(B^2^2)topology`;
      `\u:B^2^2. u`; `\u:B^2^2. d0:B^2^2`] CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology (tl:(B^2^2)topology)
     sl,(mtopology(absolute_value_metric (rl:B ring) (fl:B->real))))
      (\u:B^2^2. ring_matrix_trace (rl:B ring) ((sigma_norm_pow
        (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u)
        (d0))):B^2^2)) /\
    continuous_map (subtopology (tl:(B^2^2)topology)
      sl,(mtopology(absolute_value_metric (rl:B ring) (fl:B->real))))
      (\u:B^2^2. ring_matrix_det (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
        (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THENL
     [MP_TAC(ISPECL
       [`tl:(B^2^2)topology`; `tl:(B^2^2)topology`;
         `(mtopology(absolute_value_metric (rl:B ring) (fl:B->real)))`;
        `\u:B^2^2. sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2
          (group_mul (gl:(B^2^2)group) (u) (d0))`; `\g:B^2^2. ring_matrix_trace
          (rl:B ring) ((g):B^2^2)`]
       CONTINUOUS_MAP_COMPOSE);
      MP_TAC(ISPECL
       [`tl:(B^2^2)topology`; `tl:(B^2^2)topology`;
         `(mtopology(absolute_value_metric (rl:B ring) (fl:B->real)))`;
        `\u:B^2^2. sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2
          (group_mul (gl:(B^2^2)group) (u) (d0))`; `\g:B^2^2. ring_matrix_det
          (rl:B ring) ((g):B^2^2)`]
       CONTINUOUS_MAP_COMPOSE)] THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC]
 THEN
  (* theta is constant on the fibres of (trace, det) of the norm *)
  SUBGOAL_THEN
   `!u u':B^2^2.
       u IN sl /\ u' IN sl /\
       ring_matrix_trace (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
         (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2) =
         ring_matrix_trace (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
         (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u') (d0))):B^2^2) /\
       ring_matrix_det (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
         (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2) =
         ring_matrix_det (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
         (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u') (d0))):B^2^2)
       ==> (theta:B^2^2->complex) u = theta u'`
  (LABEL_TAC "fib") THENL
   [MAP_EVERY X_GEN_TAC [`u:B^2^2`; `u':B^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "wwE" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u:B^2^2) IN sl`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u':B^2^2) IN sl`))) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `r0:real`; `u':B^2^2`]
      CBDD_QUAT_SLICE_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `r0:real`; `u:B^2^2`]
      CBDD_QUAT_SLICE_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `z:A`]
      CBDD_QUAT_SCALAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `(j:A->B) z IN ring_carrier rl /\ ~((j:A->B) z = ring_0 rl) /\
      group_mul (gl:(B^2^2)group) (u) (u) IN hh /\ group_mul (gl:(B^2^2)group)
        (u') (u') IN hh /\
      ring_matrix rl (group_mul (gl:(B^2^2)group) (u) (u)) /\ ring_matrix rl
        (group_mul (gl:(B^2^2)group) (u') (u'))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `ring_unit rl ((j:A->B) z)` THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`gl:(B^2^2)group`; `u:B^2^2`; `u:B^2^2`]
          GROUP_MUL);
        MP_TAC(ISPECL [`gl:(B^2^2)group`; `u':B^2^2`; `u':B^2^2`]
          GROUP_MUL)] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "gl" THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN o
      check (fun th -> concl th = `field (rl:B ring)`)) THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
                 RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2;
                 INTEGRAL_DOMAIN_MUL_LCANCEL_EQ; INTEGRAL_DOMAIN_POW_EQ_0;
                 RING_POW; RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `group_mul (gl:(B^2^2)group)
                     (u) (u)`; `group_mul (gl:(B^2^2)group) (u') (u')`]
      QUATERNION_TWISTED_CENTRALIZER_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(v:B^2^2) IN group_carrier(gl:(B^2^2)group) /\ group_inv
      (gl:(B^2^2)group) (v) IN hh /\ group_inv (gl:(B^2^2)group) (v) IN
      group_carrier(gl:(B^2^2)group)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    (* u' = v u v^-1: both are square roots of the same element *)
    SUBGOAL_THEN `u':B^2^2 = group_mul (gl:(B^2^2)group) (v) (group_mul
      (gl:(B^2^2)group) (u) (group_inv (gl:(B^2^2)group) (v)))` SUBST1_TAC
      THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `2`; `r0:real`;
                     `group_mul (gl:(B^2^2)group) (v) (group_mul
                       (gl:(B^2^2)group) (u) (group_inv (gl:(B^2^2)group)
                       (v)))`; `u':B^2^2`]
        GL2_POWER_INJECTIVE_UNIPOTENT_TUBE) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "tcj" (MP_TAC o SPECL [`u:B^2^2`; `group_inv (gl:(B^2^2)group)
         (v)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`(gl:(B^2^2)group)`; `v:B^2^2`] GROUP_INV_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_POW_2; GROUP_MUL; GROUP_INV] THEN GROUP_TAC];
      USE_THEN "t1" (MP_TAC o SPECL [`u:B^2^2`; `group_inv (gl:(B^2^2)group)
        (v)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(gl:(B^2^2)group)`; `v:B^2^2`] GROUP_INV_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
    ALL_TAC]
 THEN
  (* the extension to a function of trace and determinant *)
  MP_TAC(ISPECL
   [`tl:(B^2^2)topology`; `rl:B ring`; `fl:B->real`; `sl:B^2^2->bool`;
    `\u:B^2^2. ring_matrix_trace (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
      (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2)`;
      `\u:B^2^2. ring_matrix_det (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
      (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2)`;
    `theta:B^2^2->complex`] CBDD_LOCALLY_CONSTANT_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `u0:B^2^2` THEN DISCH_TAC THEN
    USE_THEN "wwE" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u0:B^2^2) IN sl`))) THEN
    USE_THEN "thlc" (MP_TAC o SPEC `u0:B^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B^2^2->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u1:B^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "wwE" (MP_TAC o SPEC `u1:B^2^2`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`pq:B->B->complex`; `dl:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pf1") (LABEL_TAC "pf2")))
 THEN
  (* the class function kap on GL2(rl) and its pull-back kk to GL2(rk) *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `z:A`] CBDD_QUAT_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJ (el 0 (CONJUNCTS th)) (el 1 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `zi:B = ring_inv rl ((j:A->B) z)` THEN
  SUBGOAL_THEN
   `ring_unit rl (zi:B) /\ zi IN ring_carrier rl /\
    (j:A->B) z IN ring_carrier rl /\
    ring_mul rl zi ((j:A->B) z) = ring_1 rl`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zi" THEN
    ASM_SIMP_TAC[RING_UNIT_INV; RING_INV; RING_MUL_LINV;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r0 * (fl:B->real)(ring_of_num rl 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `kap = \g:B^2^2. if ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2) g
     IN gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r0 *
     (fl:B->real)(ring_of_num rl 2))
                    then (pq:B->B->complex) (ring_matrix_trace (rl:B ring)
                      ((g):B^2^2)) (ring_matrix_det (rl:B ring) ((g):B^2^2))
                    else Cx(&0)` THEN
  SUBGOAL_THEN
   `(!g y:B^2^2. g IN group_carrier(gl:(B^2^2)group) /\ y IN
     group_carrier(gl:(B^2^2)group)
                 ==> (kap:B^2^2->complex)(group_mul (gl:(B^2^2)group)
                   (group_inv (gl:(B^2^2)group) (y)) (group_mul
                   (gl:(B^2^2)group) (g) (y))) = kap g) /\
    (!g:B^2^2. g IN group_carrier(gl:(B^2^2)group)
               ==> ?v. open_in (tl:(B^2^2)topology) v /\ g IN v /\
                       !g'. g' IN v ==> (kap:B^2^2->complex) g' = kap g)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ka1") (LABEL_TAC "ka2")) THENL
   [EXPAND_TAC "kap" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `zi:B`; `r0 *
      (fl:B->real)(ring_of_num rl 2)`;
                   `pq:B->B->complex`; `dl:real`]
      CBDD_GL2_CLASS_FUNCTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(u:B^2^2) (g:B^2^2).
        u IN sl /\ g IN group_carrier(gl:(B^2^2)group) /\
        ring_matrix_trace (rl:B ring) ((g):B^2^2) = ring_matrix_trace (rl:B
          ring) ((sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2
          (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2) /\
        ring_matrix_det (rl:B ring) ((g):B^2^2) = ring_matrix_det (rl:B ring)
          ((sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (group_mul
          (gl:(B^2^2)group) (u) (d0))):B^2^2)
        ==> (kap:B^2^2->complex) g = theta u) /\
    (!g:B^2^2. g IN group_carrier(gl:(B^2^2)group) /\ ~((kap:B^2^2->complex) g
      = Cx(&0))
               ==> ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2) g IN
                 gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r0 *
                 (fl:B->real)(ring_of_num rl 2)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ka3") (LABEL_TAC "ka4")) THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      GEN_TAC THEN EXPAND_TAC "kap" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]] THEN
    MAP_EVERY X_GEN_TAC [`u:B^2^2`; `g:B^2^2`] THEN STRIP_TAC THEN
    USE_THEN "wwE" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u:B^2^2) IN sl`))) THEN
    EXPAND_TAC "kap" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2)
      (g:B^2^2) IN gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r0 *
      (fl:B->real)(ring_of_num rl 2))`
     (fun th -> REWRITE_TAC[th]) THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[] THEN
      USE_THEN "pf1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    (* the square of u lies in the tube of radius r0 LAM *)
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `2`; `r0:real`]
      GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    REWRITE_TAC[homeomorphic_maps; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `rt:B^2^2->B^2^2` THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
      CONJUNCT1) THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    DISCH_THEN(MP_TAC o SPEC `u:B^2^2`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_POW_2] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `r0:real`; `u:B^2^2`]
      CBDD_QUAT_SLICE_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    SUBGOAL_THEN
     `ring_matrix rl (group_mul (gl:(B^2^2)group) (u) (u)) /\ group_mul
       (gl:(B^2^2)group) (u) (u) IN group_carrier(gl:(B^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      EXPAND_TAC "gl" THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `zi:B`; `r0 *
      (fl:B->real)(ring_of_num rl 2)`;
                   `g:B^2^2`] CBDD_SHIFTED_TUBE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    REWRITE_TAC[CBDROOT_IN_TUBE] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_MUL;
                 RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR; DIMINDEX_2] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `group_mul (gl:(B^2^2)group) (u) (u)`]
      RING_MATRIX_TRACE_IN_CARRIER) THEN
    MP_TAC(ISPECL [`rl:B ring`; `group_mul (gl:(B^2^2)group) (u) (u)`]
      RING_MATRIX_DET) THEN
    UNDISCH_TAC `ring_mul rl zi ((j:A->B) z) = ring_1 rl` THEN
    UNDISCH_TAC `(j:A->B) z IN ring_carrier rl` THEN
    UNDISCH_TAC `(zi:B) IN ring_carrier rl` THEN
    SPEC_TAC(`ring_matrix_trace (rl:B ring) ((group_mul (gl:(B^2^2)group) (u)
      (u)):B^2^2)`,`tu:B`) THEN
    SPEC_TAC(`ring_matrix_det (rl:B ring) ((group_mul (gl:(B^2^2)group) (u)
      (u)):B^2^2)`,`du:B`) THEN
    SPEC_TAC(`(j:A->B) z`,`jz:B`) THEN REPEAT GEN_TAC THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ABBREV_TAC
   `k0 = group_carrier(general_linear_group(local_integers rk):(A^2^2)group)`
  THEN
  SUBGOAL_THEN
   `(!x:A^2^2. x IN group_carrier(gk:(A^2^2)group) ==> (jm:A^2^2->B^2^2) x IN
     group_carrier(gl:(B^2^2)group)) /\
    (!x y:A^2^2. x IN group_carrier(gk:(A^2^2)group) /\ y IN
      group_carrier(gk:(A^2^2)group) ==> (jm:A^2^2->B^2^2)(group_mul
      (gk:(A^2^2)group) (x) (y)) = group_mul (gl:(B^2^2)group)
      ((jm:A^2^2->B^2^2) x) ((jm:A^2^2->B^2^2) y)) /\
    (!x:A^2^2. x IN group_carrier(gk:(A^2^2)group) ==>
      (jm:A^2^2->B^2^2)(group_inv (gk:(A^2^2)group) (x)) = group_inv
      (gl:(B^2^2)group) ((jm:A^2^2->B^2^2) x)) /\
    continuous_map ((tk:(A^2^2)topology),(tl:(B^2^2)topology))
      (jm:A^2^2->B^2^2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "jme" (ASSUME_TAC o MATCH_MP EMBEDDING_IMP_CONTINUOUS_MAP) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "jmm" MP_TAC THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `kk = \x:A^2^2. Cx(inv(measure_value muk (k0:A^2^2->bool))) *
                   (kap:B^2^2->complex)((jm:A^2^2->B^2^2) x)` THEN
  SUBGOAL_THEN
   `(!c g:A^2^2. c IN group_carrier(gk:(A^2^2)group) /\ g IN
     group_carrier(gk:(A^2^2)group)
                 ==> (kk:A^2^2->complex)(group_mul (gk:(A^2^2)group) (group_inv
                   (gk:(A^2^2)group) (g)) (group_mul (gk:(A^2^2)group) (c)
                   (g))) = kk c) /\
    (!g:A^2^2. g IN group_carrier(gk:(A^2^2)group)
               ==> ?v. open_in (tk:(A^2^2)topology) v /\ g IN v /\
                       !g'. g' IN v ==> (kk:A^2^2->complex) g' = kk g) /\
    (!(u:B^2^2) (c:A^2^2).
        u IN sl /\ c IN group_carrier(gk:(A^2^2)group) /\
        ring_matrix_trace (rl:B ring) (((jm:A^2^2->B^2^2) c):B^2^2) =
          ring_matrix_trace (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
          (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2) /\
        ring_matrix_det (rl:B ring) (((jm:A^2^2->B^2^2) c):B^2^2) =
          ring_matrix_det (rl:B ring) ((sigma_norm_pow (gl:(B^2^2)group)
          (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))):B^2^2)
        ==> (kk:A^2^2->complex) c =
            Cx(inv(measure_value muk (k0:A^2^2->bool))) * theta u) /\
    (!c:A^2^2. c IN group_carrier(gk:(A^2^2)group) /\ ~((kk:A^2^2->complex) c =
      Cx(&0))
               ==> ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2)
                 ((jm:A^2^2->B^2^2) c) IN gl2_unipotent_tube (rl:B
                 ring,(fl:B->real)) (r0 * (fl:B->real)(ring_of_num rl 2)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "kkc") (CONJUNCTS_THEN2 (LABEL_TAC "kkl")
    (CONJUNCTS_THEN2 (LABEL_TAC "kk3") (LABEL_TAC "kk4")))) THENL
   [EXPAND_TAC "kk" THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
      USE_THEN "ka2" (MP_TAC o SPEC `(jm:A^2^2->B^2^2) (g:A^2^2)`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:B^2^2->bool` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `open_in (tk:(A^2^2)topology) {x:A^2^2 | x IN topspace
         (tk:(A^2^2)topology) /\ (jm:A^2^2->B^2^2) x IN v}`
      MP_TAC THENL
       [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `tl:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC `{x:A^2^2 | x IN group_carrier(gk:(A^2^2)group) /\
        (jm:A^2^2->B^2^2) x IN v}` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `g':A^2^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ka3" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `c:A^2^2` THEN STRIP_TAC THEN
      USE_THEN "ka4" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `~(Cx(inv(measure_value muk (k0:A^2^2->bool))) *
          (kap:B^2^2->complex)((jm:A^2^2->B^2^2) c) = Cx(&0))` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC]
 THEN
  (* the Euler-Poincare function shifted by z, the measure of k0 *)
  SUBGOAL_THEN `(ring_matrix_scalar rk (ring_inv rk z):A^2^2) IN
    group_carrier(gk:(A^2^2)group)` ASSUME_TAC THENL
   [EXPAND_TAC "gk" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  ABBREV_TAC `zs:A^2^2 = (ring_matrix_scalar rk (ring_inv rk z):A^2^2)` THEN
  SUBGOAL_THEN
   `!x:A^2^2. x IN group_carrier(gk:(A^2^2)group) ==> group_mul
     (gk:(A^2^2)group) (zs) (x) = group_mul (gk:(A^2^2)group) (x) (zs)`
  (LABEL_TAC "zsc") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "zs" THEN EXPAND_TAC "gk" THEN
    MATCH_MP_TAC CBDOI_GL_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  ABBREV_TAC
   `fz = \x:A^2^2. gl2_euler_poincare_fn rk (group_mul (gk:(A^2^2)group) (zs)
     (x))` THEN
  SUBGOAL_THEN `is_test_fn_on (tk:(A^2^2)topology) (fz)` ASSUME_TAC THENL
   [EXPAND_TAC "fz" THEN
    MATCH_MP_TAC CBDB_TEST_FN_TRANSLATE THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] GL2_EULER_POINCARE_TEST_FN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gk:(A^2^2)group`; `tk:(A^2^2)topology`;
                 `muk:(A^2^2)measure_space`] CBDOI_HAAR_MEASURE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    MP_TAC(SPEC `k0:A^2^2->bool` (el 8 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(measure_value muk (k0:A^2^2->bool) = &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`gk:(A^2^2)group`; `tk:(A^2^2)topology`;
                   `muk:(A^2^2)measure_space`; `k0:A^2^2->bool`]
      HAAR_MEASURE_OPEN_POS) THEN
    ASM_REWRITE_TAC[measure_null] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id (gk:(A^2^2)group)` THEN
    UNDISCH_TAC `(k0:A^2^2->bool) subgroup_of (gk:(A^2^2)group)` THEN
    REWRITE_TAC[subgroup_of] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (muk:(A^2^2)measure_space) SUBSET
    group_carrier(gk:(A^2^2)group)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC]
 THEN
  (* the matching function *)
  EXISTS_TAC `\x:A^2^2. (kk:A^2^2->complex) x * (fz:A^2^2->complex) x` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDD_IS_TEST_FN_ON_MUL THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `2`; `mul:(B^2^2)measure_space`; `muk:(A^2^2)measure_space`;
    `ph:B^2^2->complex`;
    `\x:A^2^2. (kk:A^2^2->complex) x * (fz:A^2^2->complex) x`;
    `\(d1:B^2^2) (c0:A^2^2) (y0:B^2^2).
        ?u:B^2^2. u IN sl /\ d1 = group_mul (gl:(B^2^2)group) (u) (d0) /\ c0 IN
          group_carrier(gk:(A^2^2)group) /\ gl2_regular_semisimple (rk:A ring)
          (c0) /\
                  y0 IN group_carrier(gl:(B^2^2)group) /\ (jm:A^2^2->B^2^2) c0
                    = group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group)
                    (y0)) (group_mul (gl:(B^2^2)group) (sigma_norm_pow
                    (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (d1)) (y0))`]
   ARE_MATCHING_ON_REPRESENTATIVES_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  (* every element of the tube with regular norm is sigma-conjugate to a
     base point *)
  SUBGOAL_THEN
   `!(d:B^2^2) (x:B^2^2).
       d IN group_carrier(gl:(B^2^2)group) /\ gl2_regular_semisimple (rl:B
         ring) (sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (d)) /\ x
         IN group_carrier(gl:(B^2^2)group) /\
       group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group) (x)) (group_mul
         (gl:(B^2^2)group) (d) ((sm:B^2^2->B^2^2) (x))) IN twisted_norm_tube
         (rl:B ring,(fl:B->real)) s 2 ((j:A->B) z) (r0 *
         (fl:B->real)(ring_of_num rl 2))
       ==> ?d1 c0 y0.
             (?u:B^2^2. u IN sl /\ d1 = group_mul (gl:(B^2^2)group) (u) (d0) /\
               c0 IN group_carrier(gk:(A^2^2)group) /\
                        gl2_regular_semisimple (rk:A ring) (c0) /\ y0 IN
                          group_carrier(gl:(B^2^2)group) /\
                        (jm:A^2^2->B^2^2) c0 = group_mul (gl:(B^2^2)group)
                          (group_inv (gl:(B^2^2)group) (y0)) (group_mul
                          (gl:(B^2^2)group) (sigma_norm_pow (gl:(B^2^2)group)
                          (sm:B^2^2->B^2^2) 2 (d1)) (y0))) /\
             is_sigma_conj rl s d1 d`
  (LABEL_TAC "base") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `d0:B^2^2`; `r0:real`;
                   `group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group)
                     (x)) (group_mul (gl:(B^2^2)group) (d) ((sm:B^2^2->B^2^2)
                     (x)))`] CENTRAL_SLICE_SATURATION) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:B^2^2` (X_CHOOSE_THEN `u:B^2^2`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(u:B^2^2) IN sl /\ u IN group_carrier(gl:(B^2^2)group) /\ group_mul
       (gl:(B^2^2)group) (u) (d0) IN group_carrier(gl:(B^2^2)group) /\
       group_inv (gl:(B^2^2)group) (x) IN group_carrier(gl:(B^2^2)group) /\
      group_mul (gl:(B^2^2)group) (x1) (group_inv (gl:(B^2^2)group) (x)) IN
        group_carrier(gl:(B^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      USE_THEN "wwI" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* d is the twisted conjugate of u d0 by x1 x^-1 *)
    SUBGOAL_THEN `group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group)
      (group_mul (gl:(B^2^2)group) (x1) (group_inv (gl:(B^2^2)group) (x))))
      (group_mul (gl:(B^2^2)group) (group_mul (gl:(B^2^2)group) (u) (d0))
      ((sm:B^2^2->B^2^2) (group_mul (gl:(B^2^2)group) (x1) (group_inv
      (gl:(B^2^2)group) (x))))) = d`
    (LABEL_TAC "dx") THENL
     [USE_THEN "smh" MP_TAC THEN REWRITE_TAC[group_homomorphism] THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[CONJUNCT2 th; GROUP_INV]) THEN
      SUBGOAL_THEN
       `d:B^2^2 = group_mul (gl:(B^2^2)group) (x) (group_mul (gl:(B^2^2)group)
         (group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group) (x))
         (group_mul (gl:(B^2^2)group) (d) ((sm:B^2^2->B^2^2) (x)))) (group_inv
         (gl:(B^2^2)group) ((sm:B^2^2->B^2^2) x)))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `(d:B^2^2) IN group_carrier(gl:(B^2^2)group) /\ x IN
           group_carrier(gl:(B^2^2)group) /\ (sm:B^2^2->B^2^2) x IN
           group_carrier(gl:(B^2^2)group)`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SPEC_TAC(`(sm:B^2^2->B^2^2) x`,`sx:B^2^2`) THEN GEN_TAC THEN
        GROUP_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `x IN group_carrier(gl:(B^2^2)group) /\ x1 IN
         group_carrier(gl:(B^2^2)group) /\ group_mul (gl:(B^2^2)group) (u) (d0)
         IN group_carrier(gl:(B^2^2)group) /\
        (sm:B^2^2->B^2^2) x IN group_carrier(gl:(B^2^2)group) /\
          (sm:B^2^2->B^2^2) x1 IN group_carrier(gl:(B^2^2)group)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY SPEC_TAC
       [`(sm:B^2^2->B^2^2) x1`,`sx1:B^2^2`; `(sm:B^2^2->B^2^2) x`,`sx:B^2^2`;
         `group_mul (gl:(B^2^2)group) (u) (d0)`,`e:B^2^2`] THEN
      REPEAT GEN_TAC THEN GROUP_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `group_mul (gl:(B^2^2)group) (u)
                     (d0)`; `group_mul (gl:(B^2^2)group) (x1) (group_inv
                     (gl:(B^2^2)group) (x))`]
      TWISTED_NORM_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN `gl2_regular_semisimple (rl:B ring) (sigma_norm_pow
      (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u)
      (d0)))` ASSUME_TAC THENL
     [UNDISCH_TAC `gl2_regular_semisimple (rl:B ring) (sigma_norm_pow
       (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (d))` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[gl2_regular_semisimple] THEN
      MP_TAC(ISPECL [`rl:B ring`; `group_mul (gl:(B^2^2)group) (x1) (group_inv
        (gl:(B^2^2)group) (x))`; `sigma_norm_pow (gl:(B^2^2)group)
        (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))`]
        CBDOI_GL_CONJ_TRACE_DET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `group_mul (gl:(B^2^2)group) (u)
                     (d0)`]
      CBDD_REGULAR_NORM_RATIONAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A^2^2` (X_CHOOSE_THEN `y0:B^2^2`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`group_mul (gl:(B^2^2)group) (u) (d0)`; `c0:A^2^2`;
      `y0:B^2^2`] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `u:B^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rl:B ring`; `s:B->B`; `group_mul (gl:(B^2^2)group) (u)
      (d0)`; `d:B^2^2`]
      CBDOI_IS_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `group_mul (gl:(B^2^2)group) (x1) (group_inv (gl:(B^2^2)group)
      (x))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(d:B^2^2) (x:B^2^2).
       d IN group_carrier(gl:(B^2^2)group) /\ gl2_regular_semisimple (rl:B
         ring) (sigma_norm_pow (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (d)) /\ x
         IN group_carrier(gl:(B^2^2)group) /\
       ~(?d1 c0 y0.
             (?u:B^2^2. u IN sl /\ d1 = group_mul (gl:(B^2^2)group) (u) (d0) /\
               c0 IN group_carrier(gk:(A^2^2)group) /\
                        gl2_regular_semisimple (rk:A ring) (c0) /\ y0 IN
                          group_carrier(gl:(B^2^2)group) /\
                        (jm:A^2^2->B^2^2) c0 = group_mul (gl:(B^2^2)group)
                          (group_inv (gl:(B^2^2)group) (y0)) (group_mul
                          (gl:(B^2^2)group) (sigma_norm_pow (gl:(B^2^2)group)
                          (sm:B^2^2->B^2^2) 2 (d1)) (y0))) /\
             is_sigma_conj rl s d1 d)
       ==> ~(group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group) (x))
         (group_mul (gl:(B^2^2)group) (d) ((sm:B^2^2->B^2^2) (x))) IN
         twisted_norm_tube (rl:B ring,(fl:B->real)) s 2 ((j:A->B) z) (r0 *
         (fl:B->real)(ring_of_num rl 2)))`
  (LABEL_TAC "nobase") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    USE_THEN "base" MATCH_MP_TAC THEN EXISTS_TAC `x:B^2^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]
 THEN
  (* r1: the base triples are triples *)
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d1:B^2^2`; `c0:A^2^2`; `y0:B^2^2`] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B^2^2` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "wwE" (MP_TAC o SPEC `u:B^2^2`) THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC]
 THEN
  (* r2: matching at the base triples *)
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d1:B^2^2`; `c0:A^2^2`; `y0:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u:B^2^2` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
    UNDISCH_THEN `(d1:B^2^2) = group_mul (gl:(B^2^2)group) (u) (d0)`
      SUBST_ALL_TAC THEN
    USE_THEN "wwE" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u:B^2^2) IN sl`))) THEN
    SUBGOAL_THEN `group_mul (gl:(B^2^2)group) (u) (d0) IN
      group_carrier(gl:(B^2^2)group)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `z:A`; `r0:real`; `u:B^2^2`;
                   `c0:A^2^2`; `y0:B^2^2`] CBDD_QUAT_BASE_ELLIPTIC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CBDD_FOLD_THEN (fun ths ->
      LABEL_TAC "e1" (el 1 ths) THEN LABEL_TAC "e2" (el 2 ths) THEN
      LABEL_TAC "e3" (el 3 ths) THEN LABEL_TAC "e4" (el 4 ths) THEN
      LABEL_TAC "e5" (el 5 ths))) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `group_mul (gl:(B^2^2)group) (u)
                     (d0)`; `group_mul (gl:(B^2^2)group) (u) (d0)`]
      TWISTED_NORM_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    (* the twisted side *)
    USE_THEN "key" (MP_TAC o SPECL
     [`u:B^2^2`; `nu2:(B^2^2)measure_space`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `cq = measure_value nu2
            {x:B^2^2 | x IN twisted_centralizer (gl:(B^2^2)group)
              (sm:B^2^2->B^2^2) (group_mul (gl:(B^2^2)group) (u) (d0)) /\
                       ((fl:B->real)(ring_matrix_det (rl:B ring) ((x):B^2^2)) =
                         &1 \/ (fl:B->real)(ring_matrix_det (rl:B ring)
                         ((x):B^2^2)) = q)}` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `mul:(B^2^2)measure_space`;
                   `nu2:(B^2^2)measure_space`; `group_mul (gl:(B^2^2)group) (u)
                     (d0)`;
                   `ph:B^2^2->complex`; `v':complex`;
                   `Cx(inv cq) * (theta:B^2^2->complex) u`]
      TWISTED_ORBITAL_INTEGRAL_UNIQUE_PAIR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    (* the coupling of the measures *)
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `group_mul (gl:(B^2^2)group) (u)
                     (d0)`; `c0:A^2^2`;
                   `y0:B^2^2`; `nu1:(A^2^2)measure_space`;
                   `nu2:(B^2^2)measure_space`; `t:A`; `r0:real`]
      CBDD_COUPLED_WINDOW) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    (* the orbital integral side *)
    MP_TAC(ISPECL
     [`gk:(A^2^2)group`; `tk:(A^2^2)topology`; `\x:A^2^2. x`; `c0:A^2^2`;
      `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `kk:A^2^2->complex`; `fz:A^2^2->complex`; `v:complex`]
      TWISTED_ORBITAL_INTEGRAL_INVARIANT_MULTIPLIER) THEN
    REWRITE_TAC[GSYM IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "kk3" (MP_TAC o SPECL [`u:B^2^2`; `c0:A^2^2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rl:B ring`; `y0:B^2^2`; `sigma_norm_pow (gl:(B^2^2)group)
        (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))`]
        CBDOI_GL_CONJ_TRACE_DET) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `(theta:B^2^2->complex) u = Cx(&0)` THENL
     [ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_INV_EQ_0] THEN
    MP_TAC(ISPECL
     [`gk:(A^2^2)group`; `tk:(A^2^2)topology`; `\x:A^2^2. x`; `zs:A^2^2`;
      `c0:A^2^2`; `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
      `gl2_euler_poincare_fn (rk:A ring)`;
      `v / (Cx(inv(measure_value muk (k0:A^2^2->bool))) *
            (theta:B^2^2->complex) u)`]
      IS_TWISTED_ORBITAL_INTEGRAL_ON_CENTRAL_MUL) THEN
    REWRITE_TAC[GSYM IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `group_mul (gk:(A^2^2)group) (zs) (c0)`;
        `t:A`;
      `v / (Cx(inv(measure_value muk (k0:A^2^2->bool))) *
            (theta:B^2^2->complex) u)`]
      GL2_EULER_POINCARE_ELLIPTIC) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; CX_MUL; CX_INV] THEN DISCH_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!th m v w. ~(th = Cx(&0)) /\ ~(m = Cx(&0)) /\
                 v / (inv m * th) = m * w
                 ==> w * th = v`) THEN
    EXISTS_TAC `Cx(measure_value muk (k0:A^2^2->bool))` THEN
    ASM_REWRITE_TAC[CX_INJ];
    ALL_TAC]
 THEN
  (* r3: off the classes of the base points both sides vanish *)
  CONJ_TAC THENL
   [X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
      USE_THEN "supp" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
      USE_THEN "nobase" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:A^2^2`; `g:A^2^2`; `y:B^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(kk:A^2^2->complex)(group_mul (gk:(A^2^2)group) (group_inv
      (gk:(A^2^2)group) (g)) (group_mul (gk:(A^2^2)group) (c) (g))) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    USE_THEN "kk4" (MP_TAC o SPEC `c:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `2`; `d:B^2^2`; `d:B^2^2`]
      TWISTED_NORM_SIGMA_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "nobase" (MP_TAC o SPECL [`d:B^2^2`; `group_id
      (gl:(B^2^2)group)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group)
      (group_id (gl:(B^2^2)group))) (group_mul (gl:(B^2^2)group) (d)
      ((sm:B^2^2->B^2^2) (group_id (gl:(B^2^2)group)))) = d` SUBST1_TAC THENL
     [USE_THEN "smh" MP_TAC THEN REWRITE_TAC[group_homomorphism] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
      ALL_TAC] THEN
    REWRITE_TAC[twisted_norm_tube; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_matrix_mul rl (ring_matrix_scalar rl (zi):B^2^2) ((jm:A^2^2->B^2^2)
       (c:A^2^2)) IN gl2_unipotent_tube (rl:B ring,(fl:B->real)) (r0 *
       (fl:B->real)(ring_of_num rl 2))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `zi:B`; `r0 *
      (fl:B->real)(ring_of_num rl 2)`; `sigma_norm_pow (gl:(B^2^2)group)
      (sm:B^2^2->B^2^2) 2 (d)`]
      CBDD_SHIFTED_TUBE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `zi:B`; `r0 *
      (fl:B->real)(ring_of_num rl 2)`;
                   `group_mul (gl:(B^2^2)group) (group_inv (gl:(B^2^2)group)
                     (y)) (group_mul (gl:(B^2^2)group) (sigma_norm_pow
                     (gl:(B^2^2)group) (sm:B^2^2->B^2^2) 2 (d)) (y))`]
                     CBDD_SHIFTED_TUBE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`rl:B ring`; `y:B^2^2`; `sigma_norm_pow (gl:(B^2^2)group)
      (sm:B^2^2->B^2^2) 2 (d)`]
      CBDOI_GL_CONJ_TRACE_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CBDD_FOLD_THEN (fun ths -> REWRITE_TAC ths));
    ALL_TAC]
 THEN
  (* r4: the orbital integrals at the regular non-norms vanish *)
  MAP_EVERY X_GEN_TAC
   [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gk:(A^2^2)group`; `tk:(A^2^2)topology`; `\x:A^2^2. x`; `c:A^2^2`;
    `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
    `kk:A^2^2->complex`; `fz:A^2^2->complex`; `v:complex`]
    TWISTED_ORBITAL_INTEGRAL_INVARIANT_MULTIPLIER) THEN
  REWRITE_TAC[GSYM IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `(kk:A^2^2->complex) c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "kk4" (MP_TAC o SPEC `c:A^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `ring_inv rk (z:A)`; `c:A^2^2`]
    CBDD_SCALAR_SHIFT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_INV]; ALL_TAC] THEN
  DISCH_THEN(CBDD_FOLD_THEN (fun ths ->
    LABEL_TAC "s1" (el 1 ths) THEN LABEL_TAC "s2" (el 2 ths) THEN
    LABEL_TAC "s5" (el 5 ths) THEN LABEL_TAC "s6" (el 6 ths))) THEN
  MP_TAC(ISPECL
   [`gk:(A^2^2)group`; `tk:(A^2^2)topology`; `\x:A^2^2. x`; `zs:A^2^2`;
    `c:A^2^2`; `muk:(A^2^2)measure_space`; `nu1:(A^2^2)measure_space`;
    `gl2_euler_poincare_fn (rk:A ring)`;
    `v / (kk:A^2^2->complex) c`]
    IS_TWISTED_ORBITAL_INTEGRAL_ON_CENTRAL_MUL) THEN
  REWRITE_TAC[GSYM IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `?x:A. x IN ring_carrier rk /\ ring_pow rk x 2 = ring_sub (rk:A ring)
     (ring_pow rk (ring_matrix_trace rk ((c):A^2^2)) 2) (ring_mul rk
     (ring_of_num rk 4) (ring_matrix_det rk ((c):A^2^2)))` THENL
   [(* hyperbolic: the Euler-Poincare function has orbital integral 0 *)
    FIRST_X_ASSUM(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `muk:(A^2^2)measure_space`;
      `nu1:(A^2^2)measure_space`; `group_mul (gk:(A^2^2)group) (zs) (c)`; `v /
        (kk:A^2^2->complex) c`]
      GL2_EULER_POINCARE_HYPERBOLIC) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXISTS_TAC `ring_mul rk (ring_inv rk z) (x0:A)` THEN
      SUBGOAL_THEN `ring_inv rk (z:A) IN ring_carrier rk` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `ring_pow rk (x0:A) 2`)) THEN
      UNDISCH_TAC `ring_inv rk (z:A) IN ring_carrier rk` THEN
      UNDISCH_TAC `(x0:A) IN ring_carrier rk` THEN
      SPEC_TAC(`ring_inv rk (z:A)`,`iz:A`) THEN GEN_TAC THEN
      CONV_TAC RING_RULE;
      UNDISCH_TAC `~((kk:A^2^2->complex) c = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  (* elliptic: c is the norm of a point of the slice, a contradiction *)
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `r0:real`; `c:A^2^2`]
    CBDD_QUAT_EMBED_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B^2^2` STRIP_ASSUME_TAC) THEN
  CBDD_FACTS_THEN
   (ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`; `c:A^2^2`] CBDD_REGULAR_MAP)
   (fun ths -> ASSUME_TAC(el 0 ths) THEN MP_TAC(el 3 ths)) THEN
  REWRITE_TAC[gl2_regular_semisimple] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_matrix_trace (rl:B ring)
      (((jm:A^2^2->B^2^2) (c:A^2^2)):B^2^2)`)) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_matrix_det (rl:B ring)
      (((jm:A^2^2->B^2^2) (c:A^2^2)):B^2^2)`)) THEN
  REWRITE_TAC[GSYM gl2_regular_semisimple] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:B^2^2) IN group_carrier(gl:(B^2^2)group) /\ group_mul
    (gl:(B^2^2)group) (u) (d0) IN group_carrier(gl:(B^2^2)group)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `group_mul (gl:(B^2^2)group) (u)
                   (d0)`; `group_mul (gl:(B^2^2)group) (u) (d0)`]
    TWISTED_NORM_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rl:B ring`; `sigma_norm_pow (gl:(B^2^2)group)
    (sm:B^2^2->B^2^2) 2 (group_mul (gl:(B^2^2)group) (u) (d0))`;
    `(jm:A^2^2->B^2^2) (c:A^2^2)`]
    CBDOI_GL2_REGULAR_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_exists(rand(concl th)) &&
    type_of(fst(dest_exists(rand(concl th)))) = `:B^2^2`)) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MAP_EVERY EXISTS_TAC [`group_mul (gl:(B^2^2)group) (u) (d0)`; `g:B^2^2`] THEN
    ASM_REWRITE_TAC[]);;

the_interface := cbd_bad_matchquat_saved_interface;;
type_invention_error := cbd_bad_matchquat_saved_tie;;
