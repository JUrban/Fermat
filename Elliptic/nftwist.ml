(* ========================================================================= *)
(* Quadratic twists of elliptic curves over a number field k and the rank    *)
(* formula                                                                   *)
(*                                                                           *)
(*     rank E(k(sqrt d)) = rank E(k) + rank E^d(k)                           *)
(*                                                                           *)
(* for d in k not a square (NF_EC_QUADRATIC_TWIST_RANK), so that the rank    *)
(* does not grow in k(sqrt d) iff the twist E^d(k) is finite                 *)
(* (NF_EC_QUADRATIC_RANK_STABLE). k(sqrt d) is quadratic_ring k (0,d), a     *)
(* number field (NF_QUADRATIC_NUMBER_FIELD); conjugation acts on E(k(sqrt    *)
(* d)), its fixed points are E(k) (EC_QUADRATIC_PLUS), the points it         *)
(* negates are the image of the twist (EC_QUADRATIC_MINUS,                   *)
(* EC_TWIST_MAP_MONOMORPHISM), and 2P = (P + sigma P) + (P - sigma P)        *)
(* together with generic rank arithmetic for subgroups of finitely           *)
(* generated abelian groups (GROUP_RANK_SUBGROUP_LE,                         *)
(* GROUP_RANK_SUBGROUP_TORSION, GROUP_RANK_SETMUL, GROUP_RANK_EQ_0_FINITE)   *)
(* gives the formula. ec_twist k d a is the twist of a general model,        *)
(* (0, d b2, 0, 8 d^2 b4, 16 d^3 b6), with discriminant 2^12 d^6 Delta       *)
(* (EC_TWIST_DISC, EC_TWIST_MODEL, EC_TWIST_SHORT, EC_TWIST_SQUARE).         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfminimal.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nftwist_iface = !the_interface;;
let ellport_nftwist_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The quadratic twist by d of a model: with b2, b4, b6 of the model, the    *)
(* curve Y^2 = X^3 + d b2 X^2 + 8 d^2 b4 X + 16 d^3 b6. For d = 1 it is a    *)
(* model of the curve itself when 2 is invertible (X = 4x,                   *)
(* Y = 8y + 4 a1 x + 4 a3); for a model with a1 = a3 = 0 it is isomorphic to *)
(* y^2 = x^3 + d a2 x^2 + d^2 a4 x + d^3 a6.                                 *)

let ec_twist = new_definition
 `ec_twist (k:A ring) d (a1,a2,a3,a4,a6) =
        (ring_0 k,
         ring_mul k d (ec_b2(k,a1,a2,a3,a4,a6)),
         ring_0 k,
         ring_mul k (ring_of_num k 8)
           (ring_mul k (ring_pow k d 2) (ec_b4(k,a1,a2,a3,a4,a6))),
         ring_mul k (ring_of_num k 16)
           (ring_mul k (ring_pow k d 3) (ec_b6(k,a1,a2,a3,a4,a6))))`;;

(* For a model y^2 = x^3 + a2 x^2 + a4 x + a6 over k, the points of its      *)
(* twist d y^2 = x^3 + a2 x^2 + a4 x + a6, written as                        *)
(* y^2 = x^3 + d a2 x^2 + d^2 a4 x + d^3 a6, map into the curve over         *)
(* k(sqrt d) by (x,y) |-> (x / d, (y / d^2) sqrt d).                         *)

let ec_twist_map = define
 `(ec_twist_map (k:A ring) d NONE = NONE) /\
  (ec_twist_map k d (SOME(x,y)) =
        SOME((ring_div k x d,ring_0 k),
             (ring_0 k,ring_div k y (ring_pow k d 2))))`;;

(* ------------------------------------------------------------------------- *)
(* Ranks of subgroups of finitely generated abelian groups.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Independent families of a subgroup and its rank.                          *)
(* ------------------------------------------------------------------------- *)

let QRK_LINCOMB_SUBGROUP_GENERATED = prove
 (`!G h:A->bool. group_lincomb (subgroup_generated G h) = group_lincomb G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:num->A`; `c:num->int`] THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_lincomb; CONJUNCT2 SUBGROUP_GENERATED;
                  GROUP_ZPOW_SUBGROUP_GENERATED]);;

let QRK_INDEPENDENT_SUBGROUP_GENERATED = prove
 (`!G h (P:num->A) r.
        h subgroup_of G
        ==> (group_independent (subgroup_generated G h) P r <=>
             (!i. i < r ==> P i IN h) /\ group_independent G P r)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_independent; QRK_LINCOMB_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN SMT_TAC[]);;

let QRK_LINCOMB_IN_SUBGROUP = prove
 (`!G h (P:num->A) c r.
        h subgroup_of G /\ (!i. i < r ==> P i IN h)
        ==> group_lincomb G P c r IN h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `P:num->A`;
                 `c:num->int`; `r:num`] GROUP_LINCOMB) THEN
  ASM_SIMP_TAC[QRK_LINCOMB_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let QRK_RANK_BOUNDED = prove
 (`!G:A group n.
        (!P r. group_independent G P r ==> r <= n)
        ==> (?P. group_independent G P (group_rank G)) /\
            (!P r. group_independent G P r ==> r <= group_rank G)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?r. (?P. group_independent G (P:num->A) r) /\
        !q. (?P. group_independent G (P:num->A) q) ==> q <= r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_MAX] THEN
    CONJ_TAC THENL [MESON_TAC[GROUP_INDEPENDENT_0]; EXISTS_TAC `n:num`] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_rank (G:A group) = r` SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_RANK_UNIQUE THEN
    ASM_MESON_TAC[ARITH_RULE `~((r:num) + 1 <= r)`];
    ASM_MESON_TAC[]]);;

let QRK_RANK_FINITELY_GENERATED = prove
 (`!G:A group.
        abelian_group G /\ finitely_generated_group G
        ==> (?P. group_independent G P (group_rank G)) /\
            (!P r. group_independent G P r ==> r <= group_rank G)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FINITELY_GENERATED_GROUP_RANK) THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[GROUP_INDEPENDENT_MONO;
                ARITH_RULE `(a:num) < r ==> a + 1 <= r`]);;

let QRK_RANK_SUBGROUP = prove
 (`!G h:A->bool.
        abelian_group G /\ finitely_generated_group G /\ h subgroup_of G
        ==> (?P. (!i. i < group_rank(subgroup_generated G h) ==> P i IN h) /\
                 group_independent G P (group_rank(subgroup_generated G h))) /\
            (!P r. (!i. i < r ==> P i IN h) /\ group_independent G P r
                   ==> r <= group_rank(subgroup_generated G h)) /\
            group_rank(subgroup_generated G h) <= group_rank G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` QRK_RANK_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "G")) THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `group_rank(G:A group)`]
    QRK_RANK_BOUNDED) THEN
  ASM_SIMP_TAC[QRK_INDEPENDENT_SUBGROUP_GENERATED] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

let GROUP_RANK_SUBGROUP_LE = prove
 (`!G h:A->bool.
        abelian_group G /\ finitely_generated_group G /\ h subgroup_of G
        ==> group_rank(subgroup_generated G h) <= group_rank G`,
  MESON_TAC[QRK_RANK_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero powers of an independent family are independent.                  *)
(* ------------------------------------------------------------------------- *)

let QRK_LINCOMB_ZPOW_FAMILY = prove
 (`!G (P:num->A) z c r.
        (!i. i < r ==> P i IN group_carrier G)
        ==> group_lincomb G (\i. group_zpow G (P i) (z i)) c r =
            group_lincomb G P (\i. z i * c i) r`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THEN DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ZPOW_MUL THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let QRK_INDEPENDENT_ZPOW = prove
 (`!G (P:num->A) z r.
        group_independent G P r /\ (!i. i < r ==> ~(z i = &0))
        ==> group_independent G (\i. group_zpow G (P i) (z i)) r`,
  REWRITE_TAC[group_independent] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW; QRK_LINCOMB_ZPOW_FAMILY] THEN
  X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. (z:num->int) i * c i`) THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN ASM_MESON_TAC[]);;

let GROUP_RANK_SUBGROUP_TORSION = prove
 (`!G h:A->bool.
        abelian_group G /\ finitely_generated_group G /\ h subgroup_of G /\
        (!x. x IN group_carrier G
             ==> ?n. ~(n = 0) /\ group_pow G x n IN h)
        ==> group_rank(subgroup_generated G h) = group_rank G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:A->num`) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`] QRK_RANK_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "b") ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
  MP_TAC(ISPEC `G:A group` QRK_RANK_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `P:num->A` o CONJUNCT1) THEN
  USE_THEN "b" MATCH_MP_TAC THEN
  EXISTS_TAC `\i. group_zpow G ((P:num->A) i) (&(n(P i)))` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_independent])
  THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_POW];
    MATCH_MP_TAC QRK_INDEPENDENT_ZPOW THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Integer combinations: other families, splitting, negation, bounds.        *)
(* ------------------------------------------------------------------------- *)

let QRK_LINCOMB_EQ_FAMILY = prove
 (`!G (P:num->A) Q c r.
        (!i. i < r ==> P i = Q i)
        ==> group_lincomb G P c r = group_lincomb G Q c r`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THEN DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`];
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC]);;

let QRK_LINCOMB_SPLIT = prove
 (`!G (R:num->A) c r s.
        (!i. i < r + s ==> R i IN group_carrier G)
        ==> group_lincomb G R c (r + s) =
            group_mul G (group_lincomb G R c r)
                        (group_lincomb G (\j. R(r + j)) (\j. c(r + j)) s)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; group_lincomb] THENL
   [DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    ASM_SIMP_TAC[GROUP_LINCOMB];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(i:num) < r + s ==> i < SUC(r + s)`];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
  REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC GROUP_LINCOMB) THEN
  TRY(MATCH_MP_TAC GROUP_ZPOW) THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let QRK_LINCOMB_NEG = prove
 (`!G (P:num->A) c r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_lincomb G P (\i. --(c i)) r =
            group_inv G (group_lincomb G P c r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `P:num->A`; `c:num->int`; `--(&1):int`;
                 `r:num`] GROUP_LINCOMB_ZPOW) THEN
  ASM_SIMP_TAC[INT_MUL_LNEG; INT_MUL_LID; GROUP_ZPOW_POW; GROUP_POW_1;
               GROUP_LINCOMB]);;

let QRK_FINITE_SUBGROUP_TORSION = prove
 (`!G (h:A->bool) x.
        h subgroup_of G /\ FINITE h /\ x IN h
        ==> ?n. ~(n = 0) /\ group_pow G x n = group_id G`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `CARD(h:A->bool)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `x:A`]
      GROUP_POW_GROUP_ORDER) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED;
                 CONJUNCT2 SUBGROUP_GENERATED]]);;

let QRK_INDEPENDENT_BOUND = prove
 (`!G (g:num->A) s (P:num->A) r.
        abelian_group G /\ (!k. k < s ==> g k IN group_carrier G) /\
        (!i. i < r ==> ?c. P i = group_lincomb G g c s) /\
        group_independent G P r
        ==> r <= s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_independent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ind"))))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num->num->int`) THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:num`; `{i:num | i < r}`; `m:num->num->int`]
    INT_LINEAR_DEPENDENCE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  USE_THEN "ind" (MP_TAC o SPEC `c:num->int`) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MP_TAC(ISPECL [`G:A group`; `g:num->A`; `s:num`; `P:num->A`;
                 `m:num->num->int`; `c:num->int`; `r:num`]
    RANKEX_LINCOMB_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `group_lincomb G (g:num->A) (\k. &0) s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_LINCOMB_EQ THEN ASM_SIMP_TAC[];
    REWRITE_TAC[RANKEX_LINCOMB_0]]);;

(* ------------------------------------------------------------------------- *)
(* The rank of h1 h2 when h1 INTER h2 is finite.                             *)
(* ------------------------------------------------------------------------- *)

let QRK_MAXIMAL = prove
 (`!G (h:A->bool) (P:num->A) r a.
        abelian_group G /\ h subgroup_of G /\
        (!i. i < r ==> P i IN h) /\ group_independent G P r /\
        (!Q k. (!i. i < k ==> Q i IN h) /\ group_independent G Q k
               ==> k <= r) /\
        a IN h
        ==> ?z c. ~(z = &0) /\ group_zpow G a z = group_lincomb G P c r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_independent]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. group_lincomb G (\i. if i < r then (P:num->A) i else a) c r =
        group_lincomb G P c r`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC QRK_LINCOMB_EQ_FAMILY THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`\i. if i < r then (P:num->A) i else a`; `r + 1`]) THEN
  REWRITE_TAC[ARITH_RULE `~(r + 1 <= r)`] THEN
  REWRITE_TAC[GSYM ADD1; group_independent; group_lincomb] THEN
  ASM_REWRITE_TAC[LT_REFL] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (~c ==> d) ==> ~(a /\ b /\ c) ==> d`) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `(c:num->int) r = &0` THENL
   [UNDISCH_TAC
     `group_mul G (group_lincomb G (P:num->A) c r)
                  (group_zpow G a (c r)) = group_id G` THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_LINCOMB] THEN
    DISCH_TAC THEN UNDISCH_TAC `group_independent G (P:num->A) r` THEN
    REWRITE_TAC[group_independent] THEN
    DISCH_THEN(MP_TAC o SPEC `c:num->int` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `j < SUC r` THEN
    REWRITE_TAC[LT] THEN ASM_MESON_TAC[];
    EXISTS_TAC `(c:num->int) r` THEN EXISTS_TAC `\i. --((c:num->int) i)` THEN
    ASM_SIMP_TAC[QRK_LINCOMB_NEG] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[GROUP_LINV_EQ; GROUP_LINCOMB; GROUP_ZPOW]]);;

let QRK_SETMUL_COMBINATION = prove
 (`!G h1 h2 (P:num->A) Q r s x.
        abelian_group G /\ h1 subgroup_of G /\ h2 subgroup_of G /\
        (!i. i < r ==> P i IN group_carrier G) /\
        (!j. j < s ==> Q j IN group_carrier G) /\
        (!a. a IN h1
             ==> ?z c. ~(z = &0) /\
                       group_zpow G a z = group_lincomb G P c r) /\
        (!b. b IN h2
             ==> ?z c. ~(z = &0) /\
                       group_zpow G b z = group_lincomb G Q c s) /\
        x IN group_setmul G h1 h2
        ==> ?z c. ~(z = &0) /\
                  group_zpow G x z =
                  group_lincomb G (\i. if i < r then P i else Q(i - r)) c
                                  (r + s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "h1")
   (CONJUNCTS_THEN2 (LABEL_TAC "h2") MP_TAC))))))) THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  REMOVE_THEN "h1" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int` (X_CHOOSE_THEN `alpha:num->int`
    STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "h2" (MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` (X_CHOOSE_THEN `beta:num->int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `z * w:int` THEN
  EXISTS_TAC `\i. if i < r then w * (alpha:num->int) i
                  else z * (beta:num->int)(i - r)` THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN
  SUBGOAL_THEN
   `!i. i < r + s ==> (if i < r then (P:num->A) i else Q(i - r)) IN
                      group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[QRK_LINCOMB_SPLIT] THEN
  REWRITE_TAC[ARITH_RULE `!m n:num. ~(m + n < m)`; ADD_SUB2; ETA_AX] THEN
  SUBGOAL_THEN
   `group_lincomb G (\i. if i < r then (P:num->A) i else Q(i - r))
      (\i. if i < r then w * (alpha:num->int) i else z * beta (i - r)) r =
    group_lincomb G P (\i. w * alpha i) r`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_lincomb G (P:num->A)
       (\i. if i < r then w * (alpha:num->int) i else z * beta (i - r)) r`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC QRK_LINCOMB_EQ_FAMILY THEN SIMP_TAC[];
      MATCH_MP_TAC GROUP_LINCOMB_EQ THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW] THEN BINOP_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_LINCOMB_ZPOW];
    SUBGOAL_THEN `z * w:int = w * z` SUBST1_TAC THENL
     [INT_ARITH_TAC; ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_LINCOMB_ZPOW]]]);;

let QRK_SETMUL_INDEPENDENT = prove
 (`!G h1 h2 (P:num->A) Q r s.
        abelian_group G /\ h1 subgroup_of G /\ h2 subgroup_of G /\
        FINITE(h1 INTER h2) /\
        (!i. i < r ==> P i IN h1) /\ group_independent G P r /\
        (!j. j < s ==> Q j IN h2) /\ group_independent G Q s
        ==> group_independent G (\i. if i < r then P i else Q(i - r)) (r + s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. i < r ==> (P:num->A) i IN group_carrier G) /\
    (!j. j < s ==> (Q:num->A) j IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_independent]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < r + s ==> (if i < r then (P:num->A) i else Q(i - r)) IN
                      group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[group_independent] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:num->int` THEN ASM_SIMP_TAC[QRK_LINCOMB_SPLIT] THEN
  REWRITE_TAC[ARITH_RULE `!m n:num. ~(m + n < m)`; ADD_SUB2; ETA_AX] THEN
  SUBGOAL_THEN
   `group_lincomb G (\i. if i < r then (P:num->A) i else Q(i - r)) c r =
    group_lincomb G P c r`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QRK_LINCOMB_EQ_FAMILY THEN SIMP_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_lincomb G (P:num->A) c r IN h1 /\
    group_lincomb G (Q:num->A) (\j. c(r + j)) s IN h2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QRK_LINCOMB_IN_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h1 INTER h2:A->bool`;
                 `group_lincomb G (P:num->A) c r`]
    QRK_FINITE_SUBGROUP_TORSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; IN_INTER] THEN
    SUBGOAL_THEN
     `group_lincomb G (P:num->A) c r =
      group_inv G (group_lincomb G (Q:num->A) (\j. c(r + j)) s)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_LINCOMB];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:A group`; `P:num->A`; `r:num`; `c:num->int`; `n:num`]
    GROUP_INDEPENDENT_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_lincomb G (P:num->A) c r = group_id G` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `group_lincomb G (P:num->A) (\i. &0) r` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_LINCOMB_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[RANKEX_LINCOMB_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < s ==> (c:num->int)(r + j) = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `group_independent G (Q:num->A) s` THEN
    REWRITE_TAC[group_independent] THEN
    DISCH_THEN(MP_TAC o SPEC `\j. (c:num->int)(r + j)` o CONJUNCT2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `group_mul G (group_lincomb G (P:num->A) c r)
                  (group_lincomb G Q (\j. c(r + j)) s) = group_id G` THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_LINCOMB];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `(i:num) < r` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(i:num) - r`) THEN
  SUBGOAL_THEN `(r:num) + (i - r) = i /\ (i:num) - r < s`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;

let GROUP_RANK_SETMUL = prove
 (`!G h1 h2:A->bool.
        abelian_group G /\ finitely_generated_group G /\
        h1 subgroup_of G /\ h2 subgroup_of G /\ FINITE(h1 INTER h2)
        ==> group_rank(subgroup_generated G (group_setmul G h1 h2)) =
            group_rank(subgroup_generated G h1) +
            group_rank(subgroup_generated G h2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_setmul G h1 h2 subgroup_of (G:A group)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[SUBGROUP_SETMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h1:A->bool`] QRK_RANK_SUBGROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `h2:A->bool`] QRK_RANK_SUBGROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `group_setmul G h1 h2:A->bool`]
    QRK_RANK_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = group_rank(subgroup_generated G (group_setmul G h1 h2:A->bool))` THEN
  ABBREV_TAC `r = group_rank(subgroup_generated G (h1:A->bool))` THEN
  ABBREV_TAC `s = group_rank(subgroup_generated G (h2:A->bool))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `U:num->A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "t") (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Q:num->A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "s") (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `P:num->A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "r") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `(!i. i < r ==> (P:num->A) i IN group_carrier G) /\
    (!j. j < s ==> (Q:num->A) j IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_independent]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < r + s
        ==> (if i < r then (P:num->A) i else Q(i - r)) IN
            group_setmul G h1 h2 /\
            (if i < r then P i else Q(i - r)) IN group_carrier G`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`(P:num->A) i`; `group_id G:A`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_RID];
      SUBGOAL_THEN `(i:num) - r < s` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
      REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `(Q:num->A)(i - r)`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "t" MATCH_MP_TAC THEN
    EXISTS_TAC `\i. if i < r then (P:num->A) i else Q(i - r)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC QRK_SETMUL_INDEPENDENT THEN
    MAP_EVERY EXISTS_TAC [`h1:A->bool`; `h2:A->bool`] THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!l. l < t
        ==> ?z c. ~(z = &0) /\
                  group_zpow G ((U:num->A) l) z =
                  group_lincomb G
                   (\i. if i < r then (P:num->A) i else Q(i - r)) c (r + s)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QRK_SETMUL_COMBINATION THEN
    MAP_EVERY EXISTS_TAC [`h1:A->bool`; `h2:A->bool`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QRK_MAXIMAL THENL
     [EXISTS_TAC `h1:A->bool`; EXISTS_TAC `h2:A->bool`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`z:num->int`; `m:num->num->int`] THEN DISCH_TAC THEN
  MATCH_MP_TAC QRK_INDEPENDENT_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`G:A group`; `\i. if i < r then (P:num->A) i else Q(i - r)`;
    `\l. group_zpow G ((U:num->A) l) (z l)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(m:num->num->int) l` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC QRK_INDEPENDENT_ZPOW THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Rank 0 means finite.                                                      *)
(* ------------------------------------------------------------------------- *)

let QRK_LINCOMB_1 = prove
 (`!G (P:num->A) c.
        P 0 IN group_carrier G
        ==> group_lincomb G P c 1 = group_zpow G (P 0) (c 0)`,
  REWRITE_TAC[ONE; group_lincomb] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW]);;

let QRK_RANK_0_TORSION = prove
 (`!G:A group.
        abelian_group G /\ finitely_generated_group G /\ group_rank G = 0
        ==> !x. x IN group_carrier G
                ==> ?n. ~(n = 0) /\ group_pow G x n = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` QRK_RANK_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`\i:num. (x:A)`; `1`] o CONJUNCT2) THEN
  REWRITE_TAC[ARITH_RULE `~(1 <= 0)`; group_independent] THEN
  ASM_SIMP_TAC[QRK_LINCOMB_1; ARITH_RULE `i < 1 <=> i = 0`;
               FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_ELEMENT_ORDER_EQ_0) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `(c:num->int) 0`] GROUP_ZPOW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `group_element_order G (x:A) = 0` THEN
  ASM_REWRITE_TAC[INT_DIVIDES_ZERO] THEN MESON_TAC[]);;

let QRK_FINITE_LINCOMBS = prove
 (`!G (g:num->A) n.
        (!k. k < n ==> g k IN group_carrier G /\
                       ?m. ~(m = 0) /\ group_pow G (g k) m = group_id G)
        ==> FINITE(IMAGE (\c. group_lincomb G g c n) (:num->int))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{group_id G:A}` THEN
    REWRITE_TAC[FINITE_SING; group_lincomb] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(k:num) < n ==> k < SUC n`]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(g:num->A) n IN group_carrier G /\
    ?m. ~(m = 0) /\ group_pow G (g n) m = group_id G`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `group_setmul G (IMAGE (\c. group_lincomb G (g:num->A) c n) (:num->int))
                   (group_carrier(subgroup_generated G {g n}))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; group_lincomb] THEN
  X_GEN_TAC `c:num->int` THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`group_lincomb G (g:num->A) c n`; `group_zpow G ((g:num->A) n) (c n)`] THEN
  REWRITE_TAC[IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN MESON_TAC[]);;

let GROUP_RANK_EQ_0_FINITE = prove
 (`!G:A group.
        abelian_group G /\ finitely_generated_group G
        ==> (group_rank G = 0 <=> FINITE(group_carrier G))`,
  GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[GROUP_RANK_FINITE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `G:A group` QRK_RANK_0_TORSION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `G:A group` RANKEX_FINITELY_GENERATED_LINCOMB) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:num->A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\c. group_lincomb G (g:num->A) c n) (:num->int)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QRK_FINITE_LINCOMBS THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_UNIV] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic extension k(sqrt d) and its conjugation.                    *)
(* ------------------------------------------------------------------------- *)

(* A number field has characteristic 0, so 2 is nonzero in it.              *)

let NUMBER_FIELD_TWO_NONZERO = prove
 (`!k:A ring. number_field k ==> ~(ring_of_num k 2 = ring_0 k)`,
  GEN_TAC THEN REWRITE_TAC[number_field; RING_CHAR_EQ_0] THEN
  DISCH_THEN(MP_TAC o SPEC `2:num` o CONJUNCT1) THEN
  REWRITE_TAC[ARITH_EQ]);;

(* The basis 1, sqrt d of k(sqrt d) over k.                                  *)

let QQX_QUADRATIC_RING_FINITE_EXTENSION = prove
 (`!k d:A.
        field k /\ field(quadratic_ring k (ring_0 k,d)) /\
        d IN ring_carrier k
        ==> finite_extension (k,quadratic_ring k (ring_0 k,d))
                             (\x. x,ring_0 k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_EXTENSION; field_extension;
               RING_MONOMORPHISM_QUADRATIC_RING; RING_0] THEN
  EXISTS_TAC `{(ring_1 k,ring_0 k),(ring_0 k,ring_1 k)}:A#A->bool` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET;
               QUADRATIC_RING_CLAUSES; RING_0; RING_1] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `u1:A`] THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u0,u1) =
    ring_add (quadratic_ring k (ring_0 k,d))
     (ring_mul (quadratic_ring k (ring_0 k,d)) ((\x. x,ring_0 k) u0)
               (ring_1 k,ring_0 k))
     (ring_mul (quadratic_ring k (ring_0 k,d)) ((\x. x,ring_0 k) u1)
               (ring_0 k,ring_1 k)):A#A`
  SUBST1_TAC THENL
   [REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0; PAIR_EQ] THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN TRY(MATCH_MP_TAC RING_SPAN_INC) THEN
  ASM_SIMP_TAC[IN_INSERT; QUADRATIC_RING_CLAUSES; RING_0; RING_1]);;

let NF_QUADRATIC_NUMBER_FIELD = prove
 (`!k:A ring d.
        number_field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d))
        ==> number_field(quadratic_ring k (ring_0 k,d)) /\
            ring_monomorphism(k,quadratic_ring k (ring_0 k,d))
                             (\x. x,ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING; RING_0] THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `quadratic_ring k (ring_0 k,d:A)`;
                       `\x:A. x,ring_0 (k:A ring)`]
    NUMBER_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC QQX_QUADRATIC_RING_FINITE_EXTENSION THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN
  ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_ADD_RZERO; RING_POW]);;

(* Conjugation (x,y) |-> (x,-y) fixes (x,y) iff y = 0 and negates it iff     *)
(* x = 0, as 2 is nonzero.                                                   *)

let QQX_RING_NEG_EQ_SELF = INTEGRAL_DOMAIN_RULE
 `!r y:A.
        integral_domain r /\ ~(ring_of_num r 2 = ring_0 r) /\
        y IN ring_carrier r
        ==> (ring_neg r y = y <=> y = ring_0 r) /\
            (y = ring_neg r y <=> y = ring_0 r)`;;

let QUADRATIC_CONJ_FIXED = prove
 (`!k:A ring d x y.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        d IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k
        ==> (quadratic_conj k (ring_0 k,d) (x,y) = (x,y) <=>
             y = ring_0 k) /\
            (quadratic_conj k (ring_0 k,d) (x,y) =
             ring_neg (quadratic_ring k (ring_0 k,d)) (x,y) <=>
             x = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[quadratic_conj; QUADRATIC_RING_CLAUSES; RING_0; PAIR_EQ;
               RING_MUL_LZERO; RING_SUB_RZERO] THEN
  ASM_SIMP_TAC[QQX_RING_NEG_EQ_SELF]);;

(* ------------------------------------------------------------------------- *)
(* The points fixed and negated by conjugation, and the rank formula for     *)
(* models y^2 = x^3 + a2 x^2 + a4 x + a6.                                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Basic facts on k(sqrt d) = quadratic_ring k (ring_0 k,d), pairs (x,y)     *)
(* for x + y sqrt d, and two tactics: QPM_CARRIER_ONLY_TAC keeps only        *)
(* the carrier facts among the assumptions (before RING_TAC), and            *)
(* QPM_INV_TAC proves identities with divisions by d in a field k (literally *)
(* these names, with d nonzero among the assumptions).                       *)
(* ------------------------------------------------------------------------- *)

let QPM_CARRIER_ONLY_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    not(can (term_match [] `(x:A) IN ring_carrier (r:A ring)`) (concl th)))));;

let QPM_INV_TAC : tactic =
  REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN
  SUBGOAL_THEN `ring_mul k d (ring_inv k d) = ring_1 (k:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k d IN ring_carrier (k:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv k d:A`,`v:A`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
  RING_TAC;;

let QPM_RING_POW_3 = prove
 (`!r:B ring x.
        x IN ring_carrier r
        ==> ring_pow r x 3 = ring_mul r x (ring_mul r x x)`,
  RING_TAC);;

let QPM_D_NONZERO = prove
 (`!k:A ring d.
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d))
        ==> ~(d = ring_0 k)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 k:A`) THEN
  ASM_SIMP_TAC[RING_0; RING_POW_ZERO; ARITH_EQ]);;

let QPM_FIELD = prove
 (`!k:A ring d.
        field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d))
        ==> field(quadratic_ring k (ring_0 k,d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN
  ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_ADD_RZERO; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Points of y^2 = x^3 + a2 x^2 + a4 x + a6 over k(sqrt d) with              *)
(* X = (x,0) and Y = (y,0) or Y = (0,y).                                     *)
(* ------------------------------------------------------------------------- *)

let QPM_CURVE_EMBED = prove
 (`!k:A ring d a2 a4 a6 x y.
        d IN ring_carrier k /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> (ec_curve(quadratic_ring k (ring_0 k,d),
                      (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                      (a4,ring_0 k),(a6,ring_0 k))
                     (SOME((x,ring_0 k),(y,ring_0 k))) <=>
             ec_curve(k,ring_0 k,a2,ring_0 k,a4,a6) (SOME(x,y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_curve; RING_0] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW_2; QPM_RING_POW_3; RING_0; RING_MUL] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  MATCH_MP_TAC(TAUT `b /\ (a <=> c) ==> (a /\ b <=> c)`) THEN
  CONJ_TAC THEN QPM_CARRIER_ONLY_TAC THEN RING_TAC);;

let QPM_CURVE_SQRT = prove
 (`!k:A ring d a2 a4 a6 x y.
        d IN ring_carrier k /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> (ec_curve(quadratic_ring k (ring_0 k,d),
                      (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                      (a4,ring_0 k),(a6,ring_0 k))
                     (SOME((x,ring_0 k),(ring_0 k,y))) <=>
             x IN ring_carrier k /\ y IN ring_carrier k /\
             ring_mul k d (ring_pow k y 2) =
             ring_add k (ring_pow k x 3)
              (ring_add k (ring_mul k a2 (ring_pow k x 2))
                          (ring_add k (ring_mul k a4 x) a6)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_curve; RING_0] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW_2; QPM_RING_POW_3; RING_0; RING_MUL] THEN
  REWRITE_TAC[PAIR_EQ] THEN
  MATCH_MP_TAC(TAUT `b /\ (a <=> c) ==> (a /\ b <=> c)`) THEN
  CONJ_TAC THEN QPM_CARRIER_ONLY_TAC THEN RING_TAC);;

let QPM_EMBED_EXISTS = prove
 (`!k:A ring a2 a4 a6 x1 y1 x2 y2.
        (?q. ec_curve(k,ring_0 k,a2,ring_0 k,a4,a6) q /\
             SOME((x1,y1),(x2,y2)) = ec_map (\x. x,ring_0 k) q) <=>
        y1 = ring_0 k /\ y2 = ring_0 k /\
        ec_curve(k,ring_0 k,a2,ring_0 k,a4,a6) (SOME(x1,x2))`,
  REWRITE_TAC[EXISTS_OPTION_THM; EXISTS_PAIR_THM; ec_map; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

let QPM_TWIST_EXISTS = prove
 (`!k:A ring d a2 a4 a6 x1 y1 x2 y2.
        field k /\ d IN ring_carrier k /\ ~(d = ring_0 k) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ((?q. ec_curve(k,ring_0 k,ring_mul k d a2,ring_0 k,
                           ring_mul k (ring_pow k d 2) a4,
                           ring_mul k (ring_pow k d 3) a6) q /\
                  SOME((x1,y1),(x2,y2)) = ec_twist_map k d q) <=>
             y1 = ring_0 k /\ x2 = ring_0 k /\
             x1 IN ring_carrier k /\ y2 IN ring_carrier k /\
             ring_mul k d (ring_pow k y2 2) =
             ring_add k (ring_pow k x1 3)
              (ring_add k (ring_mul k a2 (ring_pow k x1 2))
                          (ring_add k (ring_mul k a4 x1) a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_OPTION_THM; EXISTS_PAIR_THM; ec_twist_map;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
      STRIP_ASSUME_TAC)) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC] THEN
    QPM_INV_TAC;
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_mul k x1 d:A`;
                          `ring_mul k y2 (ring_pow k d 2):A`] THEN
    ASM_SIMP_TAC[FIELD_DIV_MUL_CANCEL; RING_POW; FIELD_POW_NONZERO] THEN
    REWRITE_TAC[ec_curve] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul k d (ring_pow k y2 2) =
                 ring_add k (ring_pow k x1 3)
                  (ring_add k (ring_mul k a2 (ring_pow k x1 2))
                              (ring_add k (ring_mul k a4 x1) (a6:A)))` THEN
    QPM_CARRIER_ONLY_TAC THEN RING_TAC]);;

let QPM_CURVE_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> x IN ring_carrier f /\ y IN ring_carrier f`,
  SIMP_TAC[ec_curve]);;

let QPM_NEG_QUAD = prove
 (`!k:A ring d a2 a4 a6 x1 y1 x2 y2.
        d IN ring_carrier k /\
        x1 IN ring_carrier k /\ y1 IN ring_carrier k /\
        x2 IN ring_carrier k /\ y2 IN ring_carrier k
        ==> ec_neg(quadratic_ring k (ring_0 k,d),
                   (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                   (a4,ring_0 k),(a6,ring_0 k))
                  (SOME((x1,y1),(x2,y2))) =
            SOME((x1,y1),ring_neg (quadratic_ring k (ring_0 k,d)) (x2,y2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN QPM_CARRIER_ONLY_TAC THEN RING_TAC);;

let QPM_PAIR_CARRIER = prove
 (`!k:A ring d x y.
        d IN ring_carrier k
        ==> ((x,y) IN ring_carrier(quadratic_ring k (ring_0 k,d)) <=>
             x IN ring_carrier k /\ y IN ring_carrier k)`,
  SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0]);;

let QPM_GROUP_QUAD = prove
 (`!k:A ring d a2 a4 a6.
        field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> group_carrier(ec_group(quadratic_ring k (ring_0 k,d),
                                   (ring_0 k,ring_0 k),(a2,ring_0 k),
                                   (ring_0 k,ring_0 k),(a4,ring_0 k),
                                   (a6,ring_0 k))) =
            ec_points(quadratic_ring k (ring_0 k,d),
                      (ring_0 k,ring_0 k),(a2,ring_0 k),
                      (ring_0 k,ring_0 k),(a4,ring_0 k),(a6,ring_0 k)) /\
            group_id(ec_group(quadratic_ring k (ring_0 k,d),
                              (ring_0 k,ring_0 k),(a2,ring_0 k),
                              (ring_0 k,ring_0 k),(a4,ring_0 k),
                              (a6,ring_0 k))) = NONE /\
            group_inv(ec_group(quadratic_ring k (ring_0 k,d),
                               (ring_0 k,ring_0 k),(a2,ring_0 k),
                               (ring_0 k,ring_0 k),(a4,ring_0 k),
                               (a6,ring_0 k))) =
            ec_neg(quadratic_ring k (ring_0 k,d),
                   (ring_0 k,ring_0 k),(a2,ring_0 k),
                   (ring_0 k,ring_0 k),(a4,ring_0 k),(a6,ring_0 k)) /\
            group_mul(ec_group(quadratic_ring k (ring_0 k,d),
                               (ring_0 k,ring_0 k),(a2,ring_0 k),
                               (ring_0 k,ring_0 k),(a4,ring_0 k),
                               (a6,ring_0 k))) =
            ec_add(quadratic_ring k (ring_0 k,d),
                   (ring_0 k,ring_0 k),(a2,ring_0 k),
                   (ring_0 k,ring_0 k),(a4,ring_0 k),(a6,ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC EC_GROUP THEN
  ASM_SIMP_TAC[QPM_PAIR_CARRIER; RING_0] THEN MATCH_MP_TAC QPM_FIELD THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The points fixed by the conjugation come from E(k), those negated by      *)
(* it from the twist d y^2 = x^3 + a2 x^2 + a4 x + a6.                       *)
(* ------------------------------------------------------------------------- *)

let EC_QUADRATIC_PLUS = prove
 (`!k:A ring d a2 a4 a6 p.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(quadratic_ring k (ring_0 k,d),
                 (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                 (a4,ring_0 k),(a6,ring_0 k)) p
        ==> (ec_map (quadratic_conj k (ring_0 k,d)) p = p <=>
             ?q. ec_curve(k,ring_0 k,a2,ring_0 k,a4,a6) q /\
                 p = ec_map (\x. x,ring_0 k) q)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`p:((A#A)#(A#A))option`,`p:((A#A)#(A#A))option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_map] THEN STRIP_TAC THEN
    EXISTS_TAC `NONE:(A#A)option` THEN REWRITE_TAC[ec_curve; ec_map];
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QPM_CURVE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[QUADRATIC_CONJ_FIXED; QPM_EMBED_EXISTS] THEN
  EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`; `a2:A`; `a4:A`; `a6:A`; `x1:A`; `x2:A`]
    QPM_CURVE_EMBED) THEN
  ASM_REWRITE_TAC[]);;

let EC_QUADRATIC_MINUS = prove
 (`!k:A ring d a2 a4 a6 p.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve(quadratic_ring k (ring_0 k,d),
                 (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                 (a4,ring_0 k),(a6,ring_0 k)) p
        ==> (ec_map (quadratic_conj k (ring_0 k,d)) p =
             group_inv (ec_group(quadratic_ring k (ring_0 k,d),
                                 (ring_0 k,ring_0 k),(a2,ring_0 k),
                                 (ring_0 k,ring_0 k),(a4,ring_0 k),
                                 (a6,ring_0 k))) p <=>
             ?q. ec_curve(k,ring_0 k,ring_mul k d a2,ring_0 k,
                          ring_mul k (ring_pow k d 2) a4,
                          ring_mul k (ring_pow k d 3) a6) q /\
                 p = ec_twist_map k d q)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`p:((A#A)#(A#A))option`,`p:((A#A)#(A#A))option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[QPM_GROUP_QUAD] THEN
    REWRITE_TAC[ec_map; ec_neg] THEN
    EXISTS_TAC `NONE:(A#A)option` THEN REWRITE_TAC[ec_curve; ec_twist_map];
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QPM_D_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QPM_CURVE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[QPM_GROUP_QUAD; QPM_NEG_QUAD] THEN
  REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[QUADRATIC_CONJ_FIXED; QPM_TWIST_EXISTS] THEN
  EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`; `a2:A`; `a4:A`; `a6:A`; `x1:A`; `y2:A`]
    QPM_CURVE_SQRT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The change of variables with u = sqrt d over k(sqrt d) takes the          *)
(* embedded twist to the embedded curve, and its composite with the          *)
(* embedding is ec_twist_map.                                                *)
(* ------------------------------------------------------------------------- *)

let QPM_RING_POW_46 = prove
 (`!r:B ring x.
        x IN ring_carrier r
        ==> ring_pow r x 4 = ring_mul r (ring_pow r x 2) (ring_pow r x 2) /\
            ring_pow r x 6 =
            ring_mul r (ring_pow r x 2)
              (ring_mul r (ring_pow r x 2) (ring_pow r x 2))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let QPM_SQRT_POWERS = prove
 (`!k:A ring d.
        d IN ring_carrier k
        ==> ring_pow (quadratic_ring k (ring_0 k,d)) (ring_0 k,ring_1 k) 2 =
            (d,ring_0 k) /\
            ring_pow (quadratic_ring k (ring_0 k,d)) (ring_0 k,ring_1 k) 3 =
            (ring_0 k,d) /\
            ring_pow (quadratic_ring k (ring_0 k,d)) (ring_0 k,ring_1 k) 4 =
            (ring_pow k d 2,ring_0 k) /\
            ring_pow (quadratic_ring k (ring_0 k,d)) (ring_0 k,ring_1 k) 6 =
            (ring_pow k d 3,ring_0 k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_0 k,ring_1 k) IN
    ring_carrier(quadratic_ring (k:A ring) (ring_0 k,d))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[QPM_RING_POW_46; QPM_RING_POW_3; RING_POW_2; RING_MUL] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN QPM_CARRIER_ONLY_TAC THEN RING_TAC);;

let QPM_COV_SQRT = prove
 (`!k:A ring d a2 a4 a6.
        field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_cov(quadratic_ring k (ring_0 k,d),
                   (ring_0 k,ring_0 k),(ring_mul k d a2,ring_0 k),
                   (ring_0 k,ring_0 k),
                   (ring_mul k (ring_pow k d 2) a4,ring_0 k),
                   (ring_mul k (ring_pow k d 3) a6,ring_0 k))
                  ((ring_0 k,ring_1 k),(ring_0 k,ring_0 k),
                   (ring_0 k,ring_0 k),(ring_0 k,ring_0 k)) =
            (quadratic_ring k (ring_0 k,d),
             (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
             (a4,ring_0 k),(a6,ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QPM_D_NONZERO) THEN
  SUBGOAL_THEN `field(quadratic_ring k (ring_0 k,d:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC QPM_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`quadratic_ring k (ring_0 k,d):(A#A)ring`;
                 `(ring_0 k,ring_0 k):A#A`; `(ring_mul k d a2,ring_0 k):A#A`;
                 `(ring_0 k,ring_0 k):A#A`;
                 `(ring_mul k (ring_pow k d 2) a4,ring_0 k):A#A`;
                 `(ring_mul k (ring_pow k d 3) a6,ring_0 k):A#A`;
                 `(ring_0 k,ring_1 k):A#A`] EC_COV_SCALE) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_0; RING_1; FIELD_NONTRIVIAL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[QPM_SQRT_POWERS] THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_SIMP_TAC[PAIR_EQ; RING_MUL; RING_POW; RING_0; RING_1;
               FIELD_NONTRIVIAL; FIELD_POW_NONZERO] THEN
  REPEAT CONJ_TAC THEN QPM_CARRIER_ONLY_TAC THEN RING_TAC);;

let QPM_DROP_EQS_TAC : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in is_eq c || is_forall c)));;

let QPM_CARRIER_OR_TAC (tac:tactic) : tactic =
  W(fun (_,w) -> if is_binary "IN" w then RING_CARRIER_TAC else tac);;

let QPM_COV_POINT_SQRT = prove
 (`!k:A ring d x y.
        field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ec_cov_point (quadratic_ring k (ring_0 k,d))
              ((ring_0 k,ring_1 k),(ring_0 k,ring_0 k),
               (ring_0 k,ring_0 k),(ring_0 k,ring_0 k))
              (ec_map (\x. x,ring_0 k) (SOME(x,y))) =
            ec_twist_map k d (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QPM_D_NONZERO) THEN
  SUBGOAL_THEN `field(quadratic_ring k (ring_0 k,d:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC QPM_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_map; ec_cov_point; ec_twist_map; option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[QPM_SQRT_POWERS] THEN
  CONJ_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_SIMP_TAC[PAIR_EQ; RING_MUL; RING_POW; RING_0; RING_1; RING_SUB;
               RING_DIV] THEN
  QPM_DROP_EQS_TAC THEN REPEAT CONJ_TAC THEN QPM_CARRIER_OR_TAC QPM_INV_TAC);;

let QPM_TWIST_DISC_SHORT = prove
 (`!k:A ring d a2 a4 a6.
        d IN ring_carrier k /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_disc(k,ring_0 k,ring_mul k d a2,ring_0 k,
                    ring_mul k (ring_pow k d 2) a4,
                    ring_mul k (ring_pow k d 3) a6) =
            ring_mul k (ring_pow k d 6)
                       (ec_disc(k,ring_0 k,a2,ring_0 k,a4,a6))`,
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let QPM_EC_MAP_EMBED_INJ = prove
 (`!k:A ring p q.
        ec_map (\x:A. x,ring_0 k) p = ec_map (\x. x,ring_0 k) q <=> p = q`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
    option_DISTINCT; option_INJ; PAIR_EQ]);;

let QPM_EC_MAP_EMBED_MONO = prove
 (`!k:A ring d a1 a2 a3 a4 a6.
        field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> group_monomorphism
             (ec_group(k,a1,a2,a3,a4,a6),
              ec_group(quadratic_ring k (ring_0 k,d),
                       (a1,ring_0 k),(a2,ring_0 k),(a3,ring_0 k),
                       (a4,ring_0 k),(a6,ring_0 k)))
             (ec_map (\x. x,ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(quadratic_ring k (ring_0 k,d:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC QPM_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_monomorphism; QPM_EC_MAP_EMBED_INJ] THEN
  MP_TAC(ISPECL [`k:A ring`; `quadratic_ring k (ring_0 k,d):(A#A)ring`;
                 `\x:A. x,ring_0(k:A ring)`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING; RING_0]);;

let QPM_GROUP_CARRIER_COORDS = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        SOME(x,y) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
        ==> x IN ring_carrier f /\ y IN ring_carrier f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "IN" o concl)) THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE o REWRITE_RULE[IN]) THEN
  REWRITE_TAC[QPM_CURVE_CARRIER]);;

let QPM_RING_0 = prove
 (`!k:A ring d.
        d IN ring_carrier k
        ==> ring_0(quadratic_ring k (ring_0 k,d)) = (ring_0 k,ring_0 k)`,
  SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0]);;

let EC_TWIST_MAP_MONOMORPHISM = prove
 (`!k:A ring d a2 a4 a6.
        field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a2,ring_0 k,a4,a6) = ring_0 k)
        ==> group_monomorphism
             (ec_group(k,ring_0 k,ring_mul k d a2,ring_0 k,
                       ring_mul k (ring_pow k d 2) a4,
                       ring_mul k (ring_pow k d 3) a6),
              ec_group(quadratic_ring k (ring_0 k,d),
                       (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                       (a4,ring_0 k),(a6,ring_0 k)))
             (ec_twist_map k d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QPM_D_NONZERO) THEN
  SUBGOAL_THEN `field(quadratic_ring k (ring_0 k,d:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC QPM_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_0 k,ring_mul k d a2,ring_0 k,
              ring_mul k (ring_pow k d 2) a4,
              ring_mul k (ring_pow k d 3) a6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QPM_TWIST_DISC_SHORT; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
                 RING_POW; EC_INVARIANTS_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_MONOMORPHISM_EQ THEN
  EXISTS_TAC
   `ec_cov_point (quadratic_ring k (ring_0 k,d))
      ((ring_0 k,ring_1 k),(ring_0 k,ring_0 k),
       (ring_0 k,ring_0 k),(ring_0 k,ring_0 k)) o
    ec_map (\x:A. x,ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `ec_group(quadratic_ring k (ring_0 k,d),
               (ring_0 k,ring_0 k),(ring_mul k d a2,ring_0 k),
               (ring_0 k,ring_0 k),
               (ring_mul k (ring_pow k d 2) a4,ring_0 k),
               (ring_mul k (ring_pow k d 3) a6,ring_0 (k:A ring)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `d:A`; `ring_0 k:A`; `ring_mul k d a2:A`;
                     `ring_0 k:A`; `ring_mul k (ring_pow k d 2) a4:A`;
                     `ring_mul k (ring_pow k d 3) a6:A`]
        QPM_EC_MAP_EMBED_MONO) THEN
      ASM_SIMP_TAC[RING_0; RING_MUL; RING_POW];
      MP_TAC(ISPECL [`quadratic_ring k (ring_0 k,d):(A#A)ring`;
                     `(ring_0 k,ring_0 k):A#A`;
                     `(ring_mul k d a2,ring_0 k):A#A`;
                     `(ring_0 k,ring_0 k):A#A`;
                     `(ring_mul k (ring_pow k d 2) a4,ring_0 k):A#A`;
                     `(ring_mul k (ring_pow k d 3) a6,ring_0 k):A#A`;
                     `(ring_0 k,ring_1 k):A#A`; `(ring_0 k,ring_0 k):A#A`;
                     `(ring_0 k,ring_0 k):A#A`; `(ring_0 k,ring_0 k):A#A`]
        EC_COV_GROUP_ISOMORPHISM) THEN
      MP_TAC(ISPECL [`k:A ring`; `d:A`; `a2:A`; `a4:A`; `a6:A`]
        QPM_COV_SQRT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[QPM_PAIR_CARRIER; QPM_RING_0; RING_0; RING_1; RING_MUL;
                   RING_POW; PAIR_EQ; FIELD_NONTRIVIAL;
                   GROUP_ISOMORPHISM_IMP_MONOMORPHISM]];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; o_THM] THEN
    REWRITE_TAC[CONJUNCT1 ec_map; CONJUNCT1 ec_twist_map;
                CONJUNCT1 ec_cov_point] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_mul k d a2:A`;
                   `ring_0 k:A`; `ring_mul k (ring_pow k d 2) a4:A`;
                   `ring_mul k (ring_pow k d 3) a6:A`; `x:A`; `y:A`]
      QPM_GROUP_CARRIER_COORDS) THEN
    ASM_SIMP_TAC[RING_0; RING_MUL; RING_POW] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC QPM_COV_POINT_SQRT THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugation acts on E(k(sqrt d)) as an involutive homomorphism;       *)
(* points with -P = P (2-torsion) are finitely many.                         *)
(* ------------------------------------------------------------------------- *)

let QPM_CONJ_EMBED = prove
 (`!k:A ring d a.
        a IN ring_carrier k
        ==> quadratic_conj k (ring_0 k,d) (a,ring_0 k) = (a,ring_0 k)`,
  SIMP_TAC[quadratic_conj; PAIR_EQ; RING_MUL_LZERO; RING_0; RING_SUB_RZERO;
           RING_NEG_0]);;

let QPM_CONJ_GROUP_HOMOMORPHISM = prove
 (`!k:A ring d a2 a4 a6.
        field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a2,ring_0 k,a4,a6) = ring_0 k)
        ==> group_homomorphism
             (ec_group(quadratic_ring k (ring_0 k,d),
                       (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                       (a4,ring_0 k),(a6,ring_0 k)),
              ec_group(quadratic_ring k (ring_0 k,d),
                       (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                       (a4,ring_0 k),(a6,ring_0 k)))
             (ec_map (quadratic_conj k (ring_0 k,d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(quadratic_ring k (ring_0 k,d:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC QPM_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`quadratic_ring k (ring_0 k,d):(A#A)ring`;
                 `quadratic_ring k (ring_0 k,d):(A#A)ring`;
                 `quadratic_conj k (ring_0 k,d:A)`;
                 `(ring_0 k,ring_0 k):A#A`; `(a2:A,ring_0 k):A#A`;
                 `(ring_0 k,ring_0 k):A#A`; `(a4:A,ring_0 k):A#A`;
                 `(a6:A,ring_0 k):A#A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[QPM_CONJ_EMBED; RING_0; QPM_PAIR_CARRIER] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_QUADRATIC_CONJ THEN
    ASM_REWRITE_TAC[RING_0];
    MP_TAC(ISPECL [`k:A ring`; `quadratic_ring k (ring_0 k,d):(A#A)ring`;
                   `\x:A. x,ring_0(k:A ring)`; `ring_0 k:A`; `a2:A`;
                   `ring_0 k:A`; `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING; RING_0]]);;

let QPM_CONJ_INVOLUTION = prove
 (`!k:A ring d a2 a4 a6 p.
        d IN ring_carrier k /\
        ec_curve(quadratic_ring k (ring_0 k,d),
                 (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
                 (a4,ring_0 k),(a6,ring_0 k)) p
        ==> ec_map (quadratic_conj k (ring_0 k,d))
             (ec_map (quadratic_conj k (ring_0 k,d)) p) = p`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`p:((A#A)#(A#A))option`,`p:((A#A)#(A#A))option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN MATCH_MP_TAC QUADRATIC_CONJ_CONJ THEN
  ASM_REWRITE_TAC[RING_0]);;

let QPM_INV_FIXED_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE {p | p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                        group_inv(ec_group(f,a1,a2,a3,a4,a6)) p = p}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_TWO_TORSION_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `NONE INSERT
    IMAGE SOME {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                        ring_add f (ring_mul f (ring_of_num f 2) y)
                                   (ring_add f (ring_mul f a1 x) a3) =
                        ring_0 (f:A ring)}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular; EC_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_ELIM_THM;
              IN_INSERT; IN_IMAGE; option_DISTINCT] THEN
  REWRITE_TAC[IN; ec_neg; option_INJ; PAIR_EQ; EXISTS_PAIR_THM;
              IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QPM_CURVE_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)) =
               (y:A)` THEN
  QPM_CARRIER_ONLY_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ranks: if s is an involutive endomorphism of a finitely generated         *)
(* abelian group G, with the fixed points and the points sent to their       *)
(* inverses the images of monomorphisms from H1 and H2, and only finitely    *)
(* many x in G with x^-1 = x, then rank G = rank H1 + rank H2, since         *)
(* 2 P = (P + s P) + (P - s P).                                              *)
(* ------------------------------------------------------------------------- *)

let QPM_ABELIAN_SQUARE = prove
 (`!G x a:A.
        abelian_group G /\ x IN group_carrier G /\ a IN group_carrier G
        ==> group_pow G x 2 =
            group_mul G (group_mul G x a) (group_mul G x (group_inv G a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G x (group_inv G a) = group_mul G (group_inv G a) (x:A)`
  SUBST1_TAC THENL [ASM_MESON_TAC[abelian_group; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_2] THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G x a:A.
        x IN group_carrier G /\ a IN group_carrier G
        ==> group_mul G x x =
            group_mul G (group_mul G x a)
                        (group_mul G (group_inv G a) x)`) THEN
  ASM_REWRITE_TAC[]);;

let QPM_RANK_PLUS_MINUS = prove
 (`!G (H1:B group) (H2:C group) (s:A->A) (f1:B->A) (f2:C->A).
        abelian_group G /\ finitely_generated_group G /\
        group_homomorphism(G,G) s /\
        (!x. x IN group_carrier G ==> s(s x) = x) /\
        group_monomorphism(H1,G) f1 /\ group_monomorphism(H2,G) f2 /\
        (!x. x IN group_carrier G
             ==> (s x = x <=> ?y. y IN group_carrier H1 /\ x = f1 y)) /\
        (!x. x IN group_carrier G
             ==> (s x = group_inv G x <=>
                  ?y. y IN group_carrier H2 /\ x = f2 y)) /\
        FINITE {x | x IN group_carrier G /\ group_inv G x = x}
        ==> group_rank G = group_rank H1 + group_rank H2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `h1 = group_image (H1,G) (f1:B->A)` THEN
  ABBREV_TAC `h2 = group_image (H2,G) (f2:C->A)` THEN
  SUBGOAL_THEN `(h1:A->bool) subgroup_of G /\ (h2:A->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h1"; "h2"] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBGROUP_GROUP_IMAGE THEN ASM_SMT_TAC[group_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN h1 <=> x IN group_carrier G /\ (s:A->A) x = x`
  ASSUME_TAC THENL
   [EXPAND_TAC "h1" THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
    ASM_SMT_TAC[group_monomorphism; group_homomorphism; SUBSET;
                  FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN h2 <=> x IN group_carrier G /\ (s:A->A) x = group_inv G x`
  ASSUME_TAC THENL
   [EXPAND_TAC "h2" THEN REWRITE_TAC[group_image; IN_IMAGE] THEN
    ASM_SMT_TAC[group_monomorphism; group_homomorphism; SUBSET;
                  FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_rank (H1:B group) = group_rank (subgroup_generated G (h1:A->bool)) /\
    group_rank (H2:C group) = group_rank (subgroup_generated G (h2:A->bool))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_RANK_ISOMORPHIC THEN
    REWRITE_TAC[isomorphic_group] THENL
     [EXISTS_TAC `f1:B->A`; EXISTS_TAC `f2:C->A`] THEN
    MAP_EVERY EXPAND_TAC ["h1"; "h2"] THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM_ONTO_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h1:A->bool`; `h2:A->bool`]
    GROUP_RANK_SETMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:A | x IN group_carrier G /\ group_inv G x = x}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th)))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RANK_SUBGROUP_TORSION THEN
  ASM_SIMP_TAC[SUBGROUP_SETMUL] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `(s:A->A) x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  EXISTS_TAC `2` THEN REWRITE_TAC[ARITH_EQ] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`group_mul G x ((s:A->A) x)`;
                        `group_mul G x (group_inv G ((s:A->A) x))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL];
    ASM_SIMP_TAC[GROUP_MUL] THEN ASM_SMT_TAC[abelian_group];
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV];
    MATCH_MP_TAC QPM_ABELIAN_SQUARE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The rank formula over a number field.                                     *)
(* ------------------------------------------------------------------------- *)

let NF_EC_QUADRATIC_RANK_SHORT = prove
 (`!k:A ring d a2 a4 a6.
        number_field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a2,ring_0 k,a4,a6) = ring_0 k)
        ==> group_rank(ec_group(quadratic_ring k (ring_0 k,d),
                                (ring_0 k,ring_0 k),(a2,ring_0 k),
                                (ring_0 k,ring_0 k),(a4,ring_0 k),
                                (a6,ring_0 k))) =
            group_rank(ec_group(k,ring_0 k,a2,ring_0 k,a4,a6)) +
            group_rank(ec_group(k,ring_0 k,ring_mul k d a2,ring_0 k,
                                ring_mul k (ring_pow k d 2) a4,
                                ring_mul k (ring_pow k d 3) a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_TWO_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP QPM_D_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] NF_QUADRATIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(quadratic_ring k (ring_0 k,d:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC QPM_FIELD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(quadratic_ring k (ring_0 k,d),
              (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
              (a4,ring_0 k),(a6,ring_0 k)) =
      ring_0(quadratic_ring k (ring_0 k,d:A)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `quadratic_ring k (ring_0 k,d):(A#A)ring`;
                   `\x:A. x,ring_0(k:A ring)`; `ring_0 k:A`; `a2:A`;
                   `ring_0 k:A`; `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_QUADRATIC_RING; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_0 k,ring_mul k d a2,ring_0 k,
              ring_mul k (ring_pow k d 2) a4,
              ring_mul k (ring_pow k d 3) a6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QPM_TWIST_DISC_SHORT; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
                 RING_POW; EC_INVARIANTS_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(quadratic_ring k (ring_0 k,d),
              (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
              (a4,ring_0 k),(a6,ring_0 (k:A ring)))`;
    `ec_group(k:A ring,ring_0 k,a2,ring_0 k,a4,a6)`;
    `ec_group(k,ring_0 k,ring_mul k d a2,ring_0 k,
              ring_mul k (ring_pow k d 2) a4,
              ring_mul k (ring_pow k d 3) (a6:A))`;
    `ec_map (quadratic_conj k (ring_0 k,d:A))`;
    `ec_map (\x:A. x,ring_0(k:A ring))`;
    `ec_twist_map (k:A ring) d`] QPM_RANK_PLUS_MINUS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(quadratic_ring k (ring_0 k,d),
                           (ring_0 k,ring_0 k),(a2,ring_0 k),
                           (ring_0 k,ring_0 k),(a4,ring_0 k),
                           (a6,ring_0 (k:A ring)))) =
    ec_curve(quadratic_ring k (ring_0 k,d),
             (ring_0 k,ring_0 k),(a2,ring_0 k),(ring_0 k,ring_0 k),
             (a4,ring_0 k),(a6,ring_0 (k:A ring))) /\
    group_carrier(ec_group(k:A ring,ring_0 k,a2,ring_0 k,a4,a6)) =
    ec_curve(k:A ring,ring_0 k,a2,ring_0 k,a4,a6) /\
    group_carrier(ec_group(k,ring_0 k,ring_mul k d a2,ring_0 k,
                           ring_mul k (ring_pow k d 2) a4,
                           ring_mul k (ring_pow k d 3) (a6:A))) =
    ec_curve(k,ring_0 k,ring_mul k d a2,ring_0 k,
             ring_mul k (ring_pow k d 2) a4,
             ring_mul k (ring_pow k d 3) (a6:A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN
    ASM_SIMP_TAC[ec_nonsingular; QPM_PAIR_CARRIER; RING_0; RING_MUL;
                 RING_POW];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_SIMP_TAC[QPM_PAIR_CARRIER; RING_0];
    MATCH_MP_TAC MORDELL_WEIL_NUMBER_FIELD THEN
    ASM_SIMP_TAC[QPM_PAIR_CARRIER; RING_0];
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `a2:A`; `a4:A`; `a6:A`]
      QPM_CONJ_GROUP_HOMOMORPHISM) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN] THEN X_GEN_TAC `p:((A#A)#(A#A))option` THEN
    DISCH_TAC THEN MATCH_MP_TAC QPM_CONJ_INVOLUTION THEN
    MAP_EVERY EXISTS_TAC [`a2:A`; `a4:A`; `a6:A`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `ring_0 k:A`; `a2:A`; `ring_0 k:A`;
                   `a4:A`; `a6:A`] QPM_EC_MAP_EMBED_MONO) THEN
    ASM_REWRITE_TAC[RING_0];
    MP_TAC(ISPECL [`k:A ring`; `d:A`; `a2:A`; `a4:A`; `a6:A`]
      EC_TWIST_MAP_MONOMORPHISM) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN] THEN X_GEN_TAC `p:((A#A)#(A#A))option` THEN
    DISCH_TAC THEN MATCH_MP_TAC EC_QUADRATIC_PLUS THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN] THEN X_GEN_TAC `p:((A#A)#(A#A))option` THEN
    DISCH_TAC THEN MATCH_MP_TAC EC_QUADRATIC_MINUS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC QPM_INV_FIXED_FINITE THEN
    ASM_SIMP_TAC[QPM_PAIR_CARRIER; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* The twist of a general model and the rank formula.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The discriminant of the twist and its models over k.                      *)
(* ------------------------------------------------------------------------- *)

let EC_TWIST_DISC = prove
 (`!k:A ring d a1 a2 a3 a4 a6.
        d IN ring_carrier k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_disc(k,ec_twist k d (a1,a2,a3,a4,a6)) =
            ring_mul k (ring_of_num k 4096)
              (ring_mul k (ring_pow k d 6) (ec_disc(k,a1,a2,a3,a4,a6)))`,
  REWRITE_TAC[ec_twist; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let QTW_NF_EC_MODEL = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ring_mul k u b1 =
        ring_add k a1 (ring_mul k (ring_of_num k 2) s) /\
        ring_mul k (ring_pow k u 2) b2 =
        ring_sub k
         (ring_add k (ring_sub k a2 (ring_mul k s a1))
                     (ring_mul k (ring_of_num k 3) r))
         (ring_pow k s 2) /\
        ring_mul k (ring_pow k u 3) b3 =
        ring_add k (ring_add k a3 (ring_mul k r a1))
                   (ring_mul k (ring_of_num k 2) t) /\
        ring_mul k (ring_pow k u 4) b4 =
        ring_sub k
         (ring_add k
           (ring_sub k
             (ring_add k (ring_sub k a4 (ring_mul k s a3))
                         (ring_mul k (ring_of_num k 2)
                                     (ring_mul k r a2)))
             (ring_mul k (ring_add k t (ring_mul k r s)) a1))
           (ring_mul k (ring_of_num k 3) (ring_pow k r 2)))
         (ring_mul k (ring_of_num k 2) (ring_mul k s t)) /\
        ring_mul k (ring_pow k u 6) b6 =
        ring_sub k
         (ring_sub k
           (ring_sub k
             (ring_add k
               (ring_add k (ring_add k a6 (ring_mul k r a4))
                           (ring_mul k (ring_pow k r 2) a2))
               (ring_pow k r 3))
             (ring_mul k t a3))
           (ring_pow k t 2))
         (ring_mul k r (ring_mul k t a1))
        ==> nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nf_ec_model] THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  MP_TAC(SPEC_ALL NF_EC_COV_EQ) THEN ASM_REWRITE_TAC[]);;

let QTW_HALF = prove
 (`!k:A ring.
        field k /\ ~(ring_of_num k 2 = ring_0 k)
        ==> ?w. w IN ring_carrier k /\ ~(w = ring_0 k) /\
                ring_mul k (ring_of_num k 2) w = ring_1 k`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_inv k (ring_of_num k 2):A` THEN
  ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_INV_EQ_0; FIELD_MUL_RINV]);;

let EC_TWIST_MODEL = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> nf_ec_model k (a1,a2,a3,a4,a6)
                          (ec_twist k (ring_1 k) (a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` QTW_HALF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6] THEN
  MATCH_MP_TAC QTW_NF_EC_MODEL THEN
  MAP_EVERY EXISTS_TAC
   [`w:A`; `ring_0 k:A`; `ring_neg k (ring_mul k a1 w):A`;
    `ring_neg k (ring_mul k a3 w):A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
  RING_TAC);;

let EC_TWIST_SHORT = prove
 (`!k:A ring d a2 a4 a6.
        field k /\ ~(ring_of_num k 2 = ring_0 k) /\ d IN ring_carrier k /\
        a2 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> nf_ec_model k
              (ring_0 k,ring_mul k d a2,ring_0 k,
               ring_mul k (ring_pow k d 2) a4,ring_mul k (ring_pow k d 3) a6)
              (ec_twist k d (ring_0 k,a2,ring_0 k,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` QTW_HALF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6] THEN
  MATCH_MP_TAC QTW_NF_EC_MODEL THEN
  MAP_EVERY EXISTS_TAC
   [`w:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
  RING_TAC);;

let EC_TWIST_SQUARE = prove
 (`!k:A ring c d a1 a2 a3 a4 a6.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
        d IN ring_carrier k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> nf_ec_model k (ec_twist k d (a1,a2,a3,a4,a6))
              (ec_twist k (ring_mul k (ring_pow k c 2) d) (a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] RING_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] FIELD_INV_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv k c:A`,`v:A`) THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6] THEN
  MATCH_MP_TAC QTW_NF_EC_MODEL THEN
  MAP_EVERY EXISTS_TAC
   [`v:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Models are preserved by ring monomorphisms of fields and give isomorphic  *)
(* groups.                                                                   *)
(* ------------------------------------------------------------------------- *)

let QTW_EC_COV_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\ ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ec_cov(k',h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
            (k',h b1,h b2,h b3,h b4,h b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    not(is_var(lhs(concl th)))))) THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
  REWRITE_TAC[]);;

let QTW_NF_EC_MODEL_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> nf_ec_model k' (h a1,h a2,h a3,h a4,h a6)
                           (h b1,h b2,h b3,h b4,h b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MAP_EVERY EXISTS_TAC [`(h:A->B) u`; `(h:A->B) r`; `(h:A->B) s`;
                        `(h:A->B) t`] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `u:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC QTW_EC_COV_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[]]);;

let QTW_NF_EC_MODEL_ISOMORPHIC = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_group(k,a1,a2,a3,a4,a6) isomorphic_group
            ec_group(k,b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EC_COV_ISOMORPHIC_GROUP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rank formula for general models, through the model ec_twist k 1 a     *)
(* = (0,b2,0,8 b4,16 b6), whose classical twist by d is ec_twist k d a.      *)
(* ------------------------------------------------------------------------- *)

let QTW_EC_TWIST_ALT = prove
 (`!k:A ring d a1 a2 a3 a4 a6.
        d IN ring_carrier k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_twist k d (a1,a2,a3,a4,a6) =
            (ring_0 k,ring_mul k d (ec_b2(k,a1,a2,a3,a4,a6)),ring_0 k,
             ring_mul k (ring_pow k d 2)
               (ring_mul k (ring_of_num k 8) (ec_b4(k,a1,a2,a3,a4,a6))),
             ring_mul k (ring_pow k d 3)
               (ring_mul k (ring_of_num k 16) (ec_b6(k,a1,a2,a3,a4,a6))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let QTW_EC_TWIST_ONE = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_twist k (ring_1 k) (a1,a2,a3,a4,a6) =
            (ring_0 k,ec_b2(k,a1,a2,a3,a4,a6),ring_0 k,
             ring_mul k (ring_of_num k 8) (ec_b4(k,a1,a2,a3,a4,a6)),
             ring_mul k (ring_of_num k 16) (ec_b6(k,a1,a2,a3,a4,a6)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let QTW_QUADRATIC_RANK_MODEL = prove
 (`!k:A ring d a1 a2 a3 a4 a6 b2 b4 b6.
        number_field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (ring_0 k,b2,ring_0 k,b4,b6)
        ==> group_rank(ec_group(quadratic_ring k (ring_0 k,d),
                                (a1,ring_0 k),(a2,ring_0 k),(a3,ring_0 k),
                                (a4,ring_0 k),(a6,ring_0 k))) =
            group_rank(ec_group(k,a1,a2,a3,a4,a6)) +
            group_rank(ec_group(k,ring_0 k,ring_mul k d b2,ring_0 k,
                                ring_mul k (ring_pow k d 2) b4,
                                ring_mul k (ring_pow k d 3) b6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(quadratic_ring k (ring_0 k:A,d))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_ADD_RZERO; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`]
    RING_MONOMORPHISM_QUADRATIC_RING) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `b2:A`; `ring_0 k:A`; `b4:A`; `b6:A`]
    NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `b2:A`; `ring_0 k:A`; `b4:A`; `b6:A`]
    QTW_NF_EC_MODEL_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP GROUP_RANK_ISOMORPHIC) THEN
  MP_TAC(ISPECL [`k:A ring`; `quadratic_ring k (ring_0 k:A,d)`;
                 `\x:A. x,ring_0 (k:A ring)`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `b2:A`; `ring_0 k:A`; `b4:A`; `b6:A`]
    QTW_NF_EC_MODEL_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`quadratic_ring k (ring_0 k:A,d)`;
                 `(a1:A,ring_0 (k:A ring))`; `(a2:A,ring_0 (k:A ring))`;
                 `(a3:A,ring_0 (k:A ring))`; `(a4:A,ring_0 (k:A ring))`;
                 `(a6:A,ring_0 (k:A ring))`;
                 `(ring_0 k:A,ring_0 (k:A ring))`; `(b2:A,ring_0 (k:A ring))`;
                 `(ring_0 k:A,ring_0 (k:A ring))`; `(b4:A,ring_0 (k:A ring))`;
                 `(b6:A,ring_0 (k:A ring))`]
    QTW_NF_EC_MODEL_ISOMORPHIC) THEN
  ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES; RING_0] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP GROUP_RANK_ISOMORPHIC) THEN
  MATCH_MP_TAC NF_EC_QUADRATIC_RANK_SHORT THEN ASM_REWRITE_TAC[]);;

let NF_EC_QUADRATIC_TWIST_RANK = prove
 (`!k:A ring d a1 a2 a3 a4 a6.
        number_field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> group_rank(ec_group(quadratic_ring k (ring_0 k,d),
                                (a1,ring_0 k),(a2,ring_0 k),(a3,ring_0 k),
                                (a4,ring_0 k),(a6,ring_0 k))) =
            group_rank(ec_group(k,a1,a2,a3,a4,a6)) +
            group_rank(ec_group(k,ec_twist k d (a1,a2,a3,a4,a6)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_TWO_NONZERO) THEN
  ASM_SIMP_TAC[QTW_EC_TWIST_ALT] THEN
  MATCH_MP_TAC QTW_QUADRATIC_RANK_MODEL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_TWIST_MODEL) THEN
  ASM_SIMP_TAC[QTW_EC_TWIST_ONE]);;

let NF_EC_QUADRATIC_RANK_STABLE = prove
 (`!k:A ring d a1 a2 a3 a4 a6.
        number_field k /\ d IN ring_carrier k /\
        (!x. x IN ring_carrier k ==> ~(ring_pow k x 2 = d)) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (group_rank(ec_group(quadratic_ring k (ring_0 k,d),
                                 (a1,ring_0 k),(a2,ring_0 k),(a3,ring_0 k),
                                 (a4,ring_0 k),(a6,ring_0 k))) =
             group_rank(ec_group(k,a1,a2,a3,a4,a6)) <=>
             FINITE(group_carrier
                     (ec_group(k,ec_twist k d (a1,a2,a3,a4,a6)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL NF_EC_QUADRATIC_TWIST_RANK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `(m:num) + n = m <=> n = 0`] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 k:A`) THEN
    ASM_REWRITE_TAC[RING_0; RING_POW_ZERO; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 4096 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [number_field]) THEN
    REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ec_twist k d (a1,a2,a3,a4,a6)) = ring_0 (k:A ring))`
  MP_TAC THENL
   [ASM_SIMP_TAC[EC_TWIST_DISC; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_POW; RING_MUL;
                 FIELD_POW_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[ec_twist] THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_RANK_EQ_0_FINITE THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP; MATCH_MP_TAC MORDELL_WEIL_NUMBER_FIELD] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nftwist_iface;;
type_invention_error := ellport_nftwist_tie;;
