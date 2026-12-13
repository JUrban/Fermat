(* ========================================================================= *)
(* Ranks. group_rank G is the size r of an independent family when no        *)
(* family of size r + 1 is independent; it exists for finitely generated     *)
(* abelian groups and is an isomorphism invariant. For E(Q), rank 0 follows  *)
(* from finiteness, and rank <= 1 from a halving bound E = S + 2E with       *)
(* |S| < 4 |E[2]| (an infinite descent on canonical heights over independent *)
(* pairs). In rank 1, E(Q) is the torsion plus a cyclic group. Example:      *)
(* y^2 = x^3 - 25x has rank 1 and E(Q) = Z/2 x Z/2 x Z.                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/descent3.ml";;
needs "ANT/fingen_group.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecrank_iface = !the_interface;;
let ellport_ecrank_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rank of a group: the size r of an independent family when no family   *)
(* of size r + 1 is independent. Independence passes to initial segments,    *)
(* so such an r is unique when it exists.                                    *)
(* ------------------------------------------------------------------------- *)

let group_rank = new_definition
 `group_rank (G:A group) =
        @r. (?P. group_independent G P r) /\
            ~(?P. group_independent G P (r + 1))`;;

let GROUP_LINCOMB_EQ = prove
 (`!G (P:num->A) c d r.
        (!i. i < r ==> c i = d i)
        ==> group_lincomb G P c r = group_lincomb G P d r`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THEN DISCH_TAC THEN
  BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`];
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let GROUP_LINCOMB_RESTRICT = prove
 (`!G (P:num->A) c r s.
        (!i. i < s ==> P i IN group_carrier G) /\ r <= s
        ==> group_lincomb G P (\i. if i < r then c i else &0) s =
            group_lincomb G P c r`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[group_lincomb];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_CASES_TAC `r = SUC s` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC GROUP_LINCOMB_EQ THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_lincomb] THEN
  SUBGOAL_THEN `~((s:num) < r) /\ r <= s` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`r <= SUC s`; `~(r = SUC s)`] THEN ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GROUP_ZPOW_0] THEN
  SUBGOAL_THEN `!i. i < s ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_MESON_TAC[ARITH_RULE `(i:num) < s ==> i < SUC s`]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_LINCOMB]);;

let GROUP_INDEPENDENT_MONO = prove
 (`!G (P:num->A) r s.
        group_independent G P s /\ r <= s ==> group_independent G P r`,
  REWRITE_TAC[group_independent] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LTE_TRANS]; ALL_TAC] THEN
  X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. if i < r then (c:num->int) i else &0`) THEN
  ASM_SIMP_TAC[GROUP_LINCOMB_RESTRICT] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let GROUP_INDEPENDENT_0 = prove
 (`!G (P:num->A). group_independent G P 0`,
  REWRITE_TAC[group_independent; LT]);;

let GROUP_RANK_UNIQUE = prove
 (`!G:A group r.
        (?P. group_independent G P r) /\
        ~(?P. group_independent G P (r + 1))
        ==> group_rank G = r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[group_rank] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `s:num` THEN
  BETA_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `Q:num->A`) ASSUME_TAC) THEN
    REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN CONJ_TAC THEN
    DISCH_TAC THEN ASM_MESON_TAC[GROUP_INDEPENDENT_MONO;
                                 ARITH_RULE `(s:num) < r ==> s + 1 <= r`];
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]]);;

let GROUP_RANK_EQ_0 = prove
 (`!G:A group.
        (!x. x IN group_carrier G
             ==> ?n. ~(n = 0) /\ group_pow G x n = group_id G)
        ==> group_rank G = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_RANK_UNIQUE THEN
  REWRITE_TAC[GROUP_INDEPENDENT_0; ADD; NOT_EXISTS_THM; group_independent] THEN
  X_GEN_TAC `P:num->A` THEN
  REWRITE_TAC[ONE; LT] THEN REWRITE_TAC[GSYM ONE; FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(P:num->A) 0`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `\i:num. &n:int`) THEN
  REWRITE_TAC[ONE; group_lincomb; GROUP_ZPOW_POW] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_POW; INT_OF_NUM_EQ]);;

let GROUP_RANK_FINITE = prove
 (`!G:A group. FINITE(group_carrier G) ==> group_rank G = 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_RANK_EQ_0 THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  EXISTS_TAC `CARD(group_carrier(G:A group))` THEN
  ASM_SIMP_TAC[GROUP_POW_GROUP_ORDER; CARD_EQ_0] THEN
  ASM_MESON_TAC[MEMBER_NOT_EMPTY]);;

let GROUP_RANK_EQ_1 = prove
 (`!G:A group.
        (?x. x IN group_carrier G /\
             !n. ~(n = 0) ==> ~(group_pow G x n = group_id G)) /\
        (!P. ~group_independent G P 2)
        ==> group_rank G = 1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_RANK_UNIQUE THEN
  ASM_REWRITE_TAC[ARITH] THEN EXISTS_TAC `\i:num. (x:A)` THEN
  REWRITE_TAC[group_independent; ONE; LT; group_lincomb] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW] THEN
  X_GEN_TAC `c:num->int` THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID] THEN
  SUBGOAL_THEN `group_element_order G (x:A) = 0` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[INT_DIVIDES_ZERO] THEN MESON_TAC[]);;

let GROUP_LINCOMB_HOMOMORPHISM = prove
 (`!G H (f:A->B) (P:num->A) c r.
        group_homomorphism(G,H) f /\ (!i. i < r ==> P i IN group_carrier G)
        ==> f(group_lincomb G P c r) = group_lincomb H (f o P) c r`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THEN STRIP_TAC THENL
   [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:num->A) r IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(r:num) < SUC r`]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[GROUP_LINCOMB; GROUP_ZPOW; o_THM]);;

let GROUP_INDEPENDENT_MONOMORPHIC_IMAGE = prove
 (`!G H (f:A->B) (P:num->A) r.
        group_monomorphism(G,H) f /\ group_independent G P r
        ==> group_independent H (f o P) r`,
  REWRITE_TAC[GROUP_MONOMORPHISM_ALT; group_independent] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[o_THM] THEN
    ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_LINCOMB; GROUP_LINCOMB_HOMOMORPHISM]);;

let GROUP_RANK_ISOMORPHIC = prove
 (`!(G:A group) (H:B group).
        G isomorphic_group H ==> group_rank G = group_rank H`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. (?P. group_independent (G:A group) P r) <=>
        (?Q. group_independent (H:B group) Q r)`
  (fun th -> REWRITE_TAC[group_rank; th]) THEN
  GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `f:A->B` o REWRITE_RULE[isomorphic_group]) THEN
    EXISTS_TAC `(f:A->B) o (P:num->A)`;
    FIRST_X_ASSUM(X_CHOOSE_TAC `g:B->A` o
      REWRITE_RULE[isomorphic_group] o ONCE_REWRITE_RULE[ISOMORPHIC_GROUP_SYM])
    THEN EXISTS_TAC `(g:B->A) o (Q:num->B)`] THEN
  MATCH_MP_TAC GROUP_INDEPENDENT_MONOMORPHIC_IMAGE THEN
  ASM_MESON_TAC[GROUP_ISOMORPHISM_IMP_MONOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Integer Gaussian elimination: s integer linear forms in variables indexed *)
(* by a finite set with more than s elements have a nontrivial common zero.  *)
(* ------------------------------------------------------------------------- *)

let RANKEX_ISUM_ELIM = prove
 (`!(t:B->bool) j (m:B->num->int) s d k.
     FINITE t /\ j IN t
     ==> isum t (\i. (if i = j then --(isum (t DELETE j) (\i. d i * m i s))
                      else m j s * d i) * m i k) =
         isum (t DELETE j) (\i. d i * (m j s * m i k - m i s * m j k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!f. isum t f = (f:B->int) j + isum (t DELETE j) f`
    (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[ISUM_DELETE] THEN INT_ARITH_TAC; REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `isum (t DELETE j)
      (\i. (if i = j then --(isum (t DELETE j) (\i. d i * m i s))
            else m j s * d i) * m i k) =
    (m:B->num->int) j s * isum (t DELETE j) (\i. d i * m i k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    SIMP_TAC[IN_DELETE; INT_MUL_ASSOC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_ARITH `d * (a * b - c * e):int = a * (d * b) - e * (d * c)`;
               ISUM_SUB; FINITE_DELETE; ISUM_LMUL] THEN
  INT_ARITH_TAC);;

let INT_LINEAR_DEPENDENCE = prove
 (`!s (I:B->bool) (m:B->num->int).
        FINITE I /\ s < CARD I
        ==> ?c. (?i. i IN I /\ ~(c i = &0)) /\
                !k. k < s ==> isum I (\i. c i * m i k) = &0`,
  INDUCT_TAC THEN X_GEN_TAC `t:B->bool` THEN X_GEN_TAC `m:B->num->int` THEN
  STRIP_TAC THENL
   [EXISTS_TAC `\i:B. &1:int` THEN
    REWRITE_TAC[LT; INT_OF_NUM_EQ; ARITH_EQ; MEMBER_NOT_EMPTY] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[CARD_CLAUSES; LT_REFL]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `!i:B. i IN t ==> (m:B->num->int) i s = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`t:B->bool`; `m:B->num->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B->int` THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC ISUM_EQ_0 THEN
    ASM_SIMP_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(t:B->bool) DELETE j`;
    `\i k. (m:B->num->int) j s * m i k - m i s * m j k`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN ASM_ARITH_TAC;
    REWRITE_TAC[IN_DELETE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->int` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `i1:B` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `\i:B. if i = j then --(isum (t DELETE j) (\i. d i * m i s))
                    else (m:B->num->int) j s * d i` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `i1:B` THEN ASM_REWRITE_TAC[INT_ENTIRE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RANKEX_ISUM_ELIM] THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[LT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[INT_ARITH `a * b - b * a:int = &0`; INT_MUL_RZERO; ISUM_0]);;

(* ------------------------------------------------------------------------- *)
(* If g(0), ..., g(s-1) generate an abelian group as integer combinations,   *)
(* an independent family in it has at most s elements.                       *)
(* ------------------------------------------------------------------------- *)

let RANKEX_LINCOMB_0 = prove
 (`!G (P:num->A) r. group_lincomb G P (\i. &0) r = group_id G`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[group_lincomb; GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ID]);;

let RANKEX_ISUM_NUMSEG_LT_SUC = prove
 (`!f k. isum {i | i < SUC k} f = isum {i | i < k} f + f k`,
  REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  REWRITE_TAC[INT_ADD_SYM]);;

let RANKEX_LINCOMB_LINCOMB = prove
 (`!G (g:num->A) s (P:num->A) m c r.
        abelian_group G /\ (!k. k < s ==> g k IN group_carrier G) /\
        (!i. i < r ==> P i = group_lincomb G g (m i) s)
        ==> group_lincomb G P c r =
            group_lincomb G g (\k. isum {i | i < r} (\i. c i * m i k)) s`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[group_lincomb; NUMSEG_CLAUSES_LT; ISUM_CLAUSES;
                RANKEX_LINCOMB_0];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`]; DISCH_TAC] THEN
  SUBGOAL_THEN `(P:num->A) r = group_lincomb G g (m r) s` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[group_lincomb; GROUP_LINCOMB_ZPOW; GROUP_LINCOMB_ADD;
               RANKEX_ISUM_NUMSEG_LT_SUC]);;

let GROUP_INDEPENDENT_BOUND = prove
 (`!G (g:num->A) s (P:num->A) r.
        abelian_group G /\ (!k. k < s ==> g k IN group_carrier G) /\
        (!x. x IN group_carrier G ==> ?c. x = group_lincomb G g c s) /\
        group_independent G P r
        ==> r <= s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_independent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ind"))))) THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> ?c. (P:num->A) i = group_lincomb G g c s`
  MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num->num->int`) THEN
  MP_TAC(ISPECL [`s:num`; `{i:num | i < r}`; `m:num->num->int`]
    INT_LINEAR_DEPENDENCE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  USE_THEN "ind" (MP_TAC o SPEC `c:num->int`) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  MP_TAC(ISPECL [`G:A group`; `g:num->A`; `s:num`; `P:num->A`;
                 `m:num->num->int`; `c:num->int`; `r:num`]
    RANKEX_LINCOMB_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `group_lincomb G (g:num->A) (\k. &0) s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_LINCOMB_EQ THEN ASM_SIMP_TAC[];
    REWRITE_TAC[RANKEX_LINCOMB_0]]);;

(* ------------------------------------------------------------------------- *)
(* A finitely generated abelian group has a rank.                            *)
(* ------------------------------------------------------------------------- *)

let RANKEX_FINITELY_GENERATED_LINCOMB = prove
 (`!G:A group.
        abelian_group G /\ finitely_generated_group G
        ==> ?n (g:num->A).
                (!k. k < n ==> g k IN group_carrier G) /\
                (!x. x IN group_carrier G ==> ?c. x = group_lincomb G g c n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` FINITELY_GENERATED_ABELIAN_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:A->bool`; `CARD(s:A->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`CARD(s:A->bool)`; `g:num->A`] THEN
  SUBGOAL_THEN `!k. k < CARD(s:A->bool) ==> (g:num->A) k IN group_carrier G`
  ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `s = IMAGE (g:num->A) {i | i < CARD(s:A->bool)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(x:A) IN group_carrier G`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->num` SUBST1_TAC) THEN
  EXISTS_TAC `\i. &(m((g:num->A) i)):int` THEN
  ASM_SIMP_TAC[GROUP_LINCOMB_GROUP_SUM] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [ASSUME `s = IMAGE (g:num->A) {i | i < CARD(s:A->bool)}`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; GROUP_ZPOW_POW]);;

let FINITELY_GENERATED_GROUP_RANK = prove
 (`!G:A group.
        abelian_group G /\ finitely_generated_group G
        ==> (?P. group_independent G P (group_rank G)) /\
            ~(?P. group_independent G P (group_rank G + 1))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `G:A group` RANKEX_FINITELY_GENERATED_LINCOMB) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:num->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?r. (?P. group_independent G (P:num->A) r) /\
        !q. (?P. group_independent G (P:num->A) q) ==> q <= r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_MAX] THEN
    CONJ_TAC THENL [MESON_TAC[GROUP_INDEPENDENT_0]; EXISTS_TAC `n:num`] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `P:num->A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `g:num->A`; `n:num`; `P:num->A`; `q:num`]
      GROUP_INDEPENDENT_BOUND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_rank (G:A group) = r` SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_RANK_UNIQUE; ALL_TAC] THEN
  ASM_MESON_TAC[ARITH_RULE `~((r:num) + 1 <= r)`]);;

(* ------------------------------------------------------------------------- *)
(* Rank one: the group is its torsion plus a cyclic group, generated by      *)
(* an element of least positive height. A group with such a decomposition    *)
(* g, t1, t2 (t1, t2 of order 2) and trivial kernel is Z/2 x Z/2 x Z.        *)
(* ------------------------------------------------------------------------- *)

let FINITE_REAL_MIN_EXISTS = prove
 (`!(f:A->real) s.
        FINITE s /\ ~(s = {}) ==> ?a. a IN s /\ !x. x IN s ==> f a <= f x`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; EXISTS_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(f:A->real) a <= f b` THENL
   [DISJ1_TAC THEN ASM_MESON_TAC[REAL_LE_TRANS; REAL_LE_REFL];
    DISJ2_TAC THEN EXISTS_TAC `b:A` THEN
    ASM_MESON_TAC[REAL_LT_IMP_LE; REAL_NOT_LE]]);;

let GROUP_RANK_1_GENERATOR = prove
 (`!G (h:A->real) pr.
        abelian_group G /\
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> pr x y = pr y x) /\
        (!x. x IN group_carrier G ==> h x = pr x x) /\
        (!x. x IN group_carrier G
             ==> (h x = &0 <=>
                  ?n. ~(n = 0) /\ group_pow G x n = group_id G)) /\
        (!x. x IN group_carrier G ==> &0 <= h x) /\
        (!B. FINITE {x | x IN group_carrier G /\ h x <= B}) /\
        (?x. x IN group_carrier G /\ ~(h x = &0)) /\
        (!P. ~group_independent G P 2)
        ==> ?g. g IN group_carrier G /\ ~(h g = &0) /\
                !x. x IN group_carrier G
                    ==> ?n t. t IN group_carrier G /\ h t = &0 /\
                              x = group_mul G (group_zpow G g n) t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (LABEL_TAC "sym") (CONJUNCTS_THEN2 (LABEL_TAC "hp")
   (CONJUNCTS_THEN2 (LABEL_TAC "h0") (CONJUNCTS_THEN2 (LABEL_TAC "pos")
   (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x1:A` STRIP_ASSUME_TAC) (LABEL_TAC "dep"))))))))) THEN
  MP_TAC(ISPECL [`h:A->real`;
                 `{x | x IN group_carrier G /\ (h:A->real) x <= h x1 /\
                       ~(h x = &0)}`] FINITE_REAL_MIN_EXISTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{x | x IN group_carrier G /\ (h:A->real) x <= h x1}` THEN
      USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN SET_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `x1:A` THEN ASM_REWRITE_TAC[REAL_LE_REFL]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `g:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G /\ ~(h x = &0) ==> h g <= h x`
  (LABEL_TAC "min") THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(h:A->real) x <= h x1` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[REAL_NOT_LE; REAL_LT_IMP_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (h:A->real) g` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LE]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  USE_THEN "dep" (MP_TAC o SPEC `\i:num. if i = 0 then (x:A) else g`) THEN
  REWRITE_TAC[group_independent; TWO; ONE; group_lincomb; LT; NOT_SUC] THEN
  REWRITE_TAC[FORALL_UNWIND_THM2;
              TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM] THEN
  ASM_REWRITE_TAC[NOT_SUC; NOT_FORALL_THM; NOT_IMP] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `u = (c:num->int) 0` THEN
  ABBREV_TAC `v = (c:num->int) (SUC 0)` THEN
  SUBGOAL_THEN `~(u:int = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `group_mul G (group_zpow G x u) (group_zpow G g v) =
                 group_id G:A` THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_0] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((h:A->real) g = &0)` THEN
    USE_THEN "h0" (fun th -> SIMP_TAC[th; ASSUME `(g:A) IN group_carrier G`])
    THEN EXISTS_TAC `num_of_int(abs v)` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO] THEN
      ASM_SMT_TAC[];
      MP_TAC(ISPECL [`G:A group`; `g:A`; `v:int`] GROUP_ZPOW_ABS_EQ_ID) THEN
      ASM_SIMP_TAC[group_zpow; INT_ABS_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a z. (a:A) IN group_carrier G
          ==> (pr:A->A->real) (group_zpow G a z) (g:A) =
              real_of_int z * pr a g`
  (LABEL_TAC "pz") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_PAIRING_ZPOW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a z. (a:A) IN group_carrier G
          ==> (h:A->real)(group_zpow G a z) = real_of_int z pow 2 * h a`
  (LABEL_TAC "hz") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hp" (fun th -> ASM_SIMP_TAC[th; GROUP_ZPOW]) THEN
    MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`; `a:A`;
                   `group_zpow G (a:A) z`; `z:int`] GROUP_PAIRING_ZPOW) THEN
    MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`; `a:A`; `a:A`; `z:int`]
      GROUP_PAIRING_ZPOW) THEN
    USE_THEN "sym" (MP_TAC o SPECL [`a:A`; `group_zpow G (a:A) z`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_ZPOW] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `lam = (pr:A->A->real) x g / h g` THEN
  ABBREV_TAC `n = int_of_real(floor(lam + &1 / &2))` THEN
  SUBGOAL_THEN `abs(lam - real_of_int n) <= &1 / &2` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN SIMP_TAC[REAL_OF_INT_OF_REAL; FLOOR] THEN
    MP_TAC(SPEC `lam + &1 / &2` FLOOR) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `n:int` THEN
  EXISTS_TAC `group_mul G x (group_zpow G g (--n)):A` THEN
  SUBGOAL_THEN
   `group_mul G x (group_zpow G g (--n)) IN group_carrier G:A->bool`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`G:A group`; `g:A`; `n:int`; `--n:int`] GROUP_ZPOW_ADD) THEN
    ASM_REWRITE_TAC[INT_ARITH `n + --n:int = &0`; GROUP_ZPOW_0] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_mul G (group_zpow G g n) (group_mul G x (group_zpow G g (--n))) =
      group_mul G x (group_mul G (group_zpow G g n) (group_zpow G g (--n))):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[abelian_group; GROUP_ZPOW];
      ASM_SIMP_TAC[GROUP_MUL_RID]]] THEN
  SUBGOAL_THEN
   `group_zpow G (group_mul G x (group_zpow G g (--n))) u =
    group_zpow G g (--v + --n * u):A`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GSYM GROUP_ZPOW_MUL;
                 GROUP_ZPOW_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_ZPOW_NEG] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_RINV_UNIQUE THEN ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_of_int u pow 2 * (h:A->real)(group_mul G x (group_zpow G g (--n))) =
    real_of_int(--v + --n * u) pow 2 * h g /\
    real_of_int u * (pr:A->A->real) (group_mul G x (group_zpow G g (--n))) g =
    real_of_int(--v + --n * u) * h g /\
    pr (group_mul G x (group_zpow G g (--n))) g =
    pr x g - real_of_int n * h g`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hz" (fun th ->
        MP_TAC(SPEC `u:int` (MATCH_MP th (ASSUME
          `group_mul G x (group_zpow G g (--n)) IN group_carrier G:A->bool`)))
        THEN
        MP_TAC(SPEC `--v + --n * u:int`
          (MATCH_MP th (ASSUME `(g:A) IN group_carrier G`)))) THEN
      REWRITE_TAC[ASSUME
       `group_zpow G (group_mul G x (group_zpow G g (--n))) u =
        group_zpow G g (--v + --n * u):A`] THEN
      CONV_TAC REAL_RING;
      USE_THEN "pz" (fun th ->
        MP_TAC(SPEC `u:int` (MATCH_MP th (ASSUME
          `group_mul G x (group_zpow G g (--n)) IN group_carrier G:A->bool`)))
        THEN
        MP_TAC(SPEC `--v + --n * u:int`
          (MATCH_MP th (ASSUME `(g:A) IN group_carrier G`)))) THEN
      USE_THEN "hp" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(g:A) IN group_carrier G`))) THEN
      REWRITE_TAC[ASSUME
       `group_zpow G (group_mul G x (group_zpow G g (--n))) u =
        group_zpow G g (--v + --n * u):A`] THEN
      CONV_TAC REAL_RING;
      USE_THEN "add" (fun th -> MP_TAC(SPECL
       [`x:A`; `group_zpow G g (--n):A`; `g:A`] th)) THEN
      USE_THEN "pz" (fun th ->
        MP_TAC(SPEC `--n:int`
          (MATCH_MP th (ASSUME `(g:A) IN group_carrier G`)))) THEN
      USE_THEN "hp" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(g:A) IN group_carrier G`))) THEN
      SIMP_TAC[GROUP_ZPOW; int_neg_th; ASSUME `(g:A) IN group_carrier G`;
               ASSUME `(x:A) IN group_carrier G`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->real)(group_mul G x (group_zpow G g (--n))) =
    (lam - real_of_int n) pow 2 * h g`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `~(real_of_int u = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    UNDISCH_TAC `(pr:A->A->real) x g / h g = lam` THEN
    UNDISCH_TAC `~((h:A->real) g = &0)` THEN
    UNDISCH_TAC
     `real_of_int u pow 2 * (h:A->real)(group_mul G x (group_zpow G g (--n))) =
      real_of_int(--v + --n * u) pow 2 * h g` THEN
    UNDISCH_TAC
     `real_of_int u * (pr:A->A->real)
        (group_mul G x (group_zpow G g (--n))) g =
      real_of_int(--v + --n * u) * h g` THEN
    UNDISCH_TAC
     `(pr:A->A->real) (group_mul G x (group_zpow G g (--n))) g =
      pr x g - real_of_int n * h g` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  USE_THEN "min" (fun th -> MP_TAC(MATCH_MP th (CONJ
   (ASSUME `group_mul G x (group_zpow G g (--n)) IN group_carrier G:A->bool`)
   (ASSUME `~((h:A->real)(group_mul G x (group_zpow G g (--n))) = &0)`))))
  THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `q * hg <= (&1 / &4) * hg /\ &0 < hg ==> ~(hg <= q * hg)`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
  SUBGOAL_THEN `&1 / &4 = (&1 / &2) pow 2` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let GROUP_ZPOW_REM_2 = prove
 (`!G (x:A) n.
        x IN group_carrier G /\ group_mul G x x = group_id G
        ==> group_zpow G x n = group_zpow G x (n rem &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:int`; `&2:int`] INT_DIVISION) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT1 th]) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_POW] THEN
  ASM_SIMP_TAC[GROUP_POW_2; GROUP_ZPOW_ID; GROUP_MUL_LID; GROUP_ZPOW]);;

let ISOMORPHIC_GROUP_KLEIN_TIMES_INTEGER = prove
 (`!G (g:A) t1 t2.
        abelian_group G /\
        g IN group_carrier G /\ t1 IN group_carrier G /\
        t2 IN group_carrier G /\
        group_mul G t1 t1 = group_id G /\ group_mul G t2 t2 = group_id G /\
        (!x. x IN group_carrier G
             ==> ?n a b. x = group_mul G (group_zpow G g n)
                              (group_mul G (group_zpow G t1 a)
                                           (group_zpow G t2 b))) /\
        (!n a b. group_mul G (group_zpow G g n)
                  (group_mul G (group_zpow G t1 a) (group_zpow G t2 b)) =
                 group_id G
                 ==> n = &0 /\ &2 divides a /\ &2 divides b)
        ==> G isomorphic_group
            prod_group (prod_group (integer_mod_group 2) (integer_mod_group 2))
                       integer_group`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  REWRITE_TAC[isomorphic_group] THEN
  EXISTS_TAC `\((a,b),n). group_mul G (group_zpow G g n)
                (group_mul G (group_zpow G t1 a) (group_zpow G (t2:A) b))` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (prod_group (prod_group (integer_mod_group 2) (integer_mod_group 2))
                 integer_group,G)
     (\((a,b),n). group_mul G (group_zpow G g n)
                (group_mul G (group_zpow G t1 a) (group_zpow G (t2:A) b)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; PROD_GROUP; INTEGER_GROUP;
                INTEGER_MOD_GROUP; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
                IN_CROSS] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `n:int`; `a':int`; `b':int`;
                         `n':int`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`G:A group`; `t1:A`; `a + a':int`] GROUP_ZPOW_REM_2) THEN
    MP_TAC(ISPECL [`G:A group`; `t2:A`; `b + b':int`] GROUP_ZPOW_REM_2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_MUL_SWAP; GROUP_MUL; GROUP_ZPOW];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; PROD_GROUP; IN_CROSS;
                INTEGER_GROUP; IN_UNIV] THEN
    SIMP_TAC[INTEGER_MOD_GROUP; ARITH; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
      DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` (X_CHOOSE_THEN `a:int`
      (X_CHOOSE_THEN `b:int` SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`a rem &2`; `b rem &2`; `n:int`] THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_REM_2] THEN
    SIMP_TAC[INT_REM_POS; INT_REM_LT; INT_OF_NUM_EQ; ARITH_EQ;
             INT_ARITH `&0:int <= &2`] THEN
    MP_TAC(SPECL [`a:int`; `&2:int`] INT_DIVISION) THEN
    MP_TAC(SPECL [`b:int`; `&2:int`] INT_DIVISION) THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism
     (prod_group (prod_group (integer_mod_group 2) (integer_mod_group 2))
                 integer_group,G)
     (\((a,b),n). group_mul G (group_zpow G g n)
                (group_mul G (group_zpow G t1 a) (group_zpow G (t2:A) b)))`
  (fun th -> SMT_TAC[REWRITE_RULE[group_monomorphism] th]) THEN
  ASM_REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; INTEGER_GROUP; IN_UNIV;
              PAIR_EQ] THEN
  SIMP_TAC[INTEGER_MOD_GROUP; ARITH; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `n:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:int`; `a:int`; `b:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN
   (MP_TAC o MATCH_MP INT_DIVIDES_LE))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0:int <= a`; `a:int < &2`; `&0:int <= b`; `b:int < &2`] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Elliptic curves over Q: rank 0 for the curves whose points were found     *)
(* earlier, heights of multiples, and the rank-one generator.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Rank 0 for the curves whose rational points were found.                   *)
(* ------------------------------------------------------------------------- *)

let EC_RANK_FINITE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE(ec_curve(rational_field,a1,a2,a3,a4,a6))
        ==> group_rank(ec_group(rational_field,a1,a2,a3,a4,a6)) = 0`,
  SIMP_TAC[GROUP_RANK_FINITE; EC_RATIONAL_GROUP]);;

let EC_RANK_0_EXAMPLES = prove
 (`group_rank(ec_group(rational_field,&0,&0,&0,--(&1),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&4),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,--(&9),&0)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,&0,&1)) = 0 /\
   group_rank(ec_group(rational_field,&0,&0,&0,&0,--(&432))) = 0`,
  REPEAT CONJ_TAC THEN MATCH_MP_TAC EC_RANK_FINITE THEN
  REWRITE_TAC[CONG1_POINTS; CONG2_POINTS; CONG3_POINTS; EULER_POINTS;
              EC_X3_MINUS_432_POINTS; FINITE_INSERT; FINITE_EMPTY;
              RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM;
              EC_DISC_J0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let EC_CANHEIGHT_ZPOW = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !x z. ec_curve(rational_field,a1,a2,a3,a4,a6) x
                  ==> ec_canheight(rational_field,a1,a2,a3,a4,a6)
                       (group_zpow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                   x z) =
                      real_of_int z pow 2 *
                      ec_canheight(rational_field,a1,a2,a3,a4,a6) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[group_zpow] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EC_CANHEIGHT_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,a1,a2,a3,a4,a6)
     (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) x
                (num_of_int(--z)))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM IN_EC_CURVE] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) o check
     (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                is_const(rator(lhs(concl th))) &&
                fst(dest_const(rator(lhs(concl th)))) = "group_carrier")) THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[IN_EC_CURVE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_CANHEIGHT_NEG; EC_CANHEIGHT_POW] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `&(num_of_int(--z)) = --(real_of_int z)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
    REWRITE_TAC[REAL_POW_NEG; ARITH]]);;

let EC_HEIGHT_PAIRING_ZPOW = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !x y z.
              ec_curve(rational_field,a1,a2,a3,a4,a6) x /\
              ec_curve(rational_field,a1,a2,a3,a4,a6) y
              ==> ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                   (group_zpow (ec_group(rational_field,a1,a2,a3,a4,a6))
                               x z) y =
                  real_of_int z *
                  ec_height_pairing(rational_field,a1,a2,a3,a4,a6) x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_HEIGHT_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `ec_height_pairing(rational_field,a1,a2,a3,a4,a6)`;
                 `x:(real#real)option`; `y:(real#real)option`; `z:int`]
                GROUP_PAIRING_ZPOW) THEN
  ASM_REWRITE_TAC[IN_EC_CURVE]);;

let EC_RANK_1_GENERATOR = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        (!P. ~group_independent
               (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2) /\
        (?x. ec_curve(rational_field,a1,a2,a3,a4,a6) x /\
             ~(ec_canheight(rational_field,a1,a2,a3,a4,a6) x = &0))
        ==> ?g. ec_curve(rational_field,a1,a2,a3,a4,a6) g /\
                ~(ec_canheight(rational_field,a1,a2,a3,a4,a6) g = &0) /\
                !x. ec_curve(rational_field,a1,a2,a3,a4,a6) x
                    ==> ?n t. ec_curve(rational_field,a1,a2,a3,a4,a6) t /\
                              ec_canheight(rational_field,a1,a2,a3,a4,a6)
                               t = &0 /\
                              x = ec_add(rational_field,a1,a2,a3,a4,a6)
                                   (group_zpow
                                     (ec_group(rational_field,a1,a2,a3,a4,a6))
                                     g n) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_HEIGHT_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
    `ec_canheight(rational_field,a1,a2,a3,a4,a6)`;
    `ec_height_pairing(rational_field,a1,a2,a3,a4,a6)`]
   GROUP_RANK_1_GENERATOR) THEN
  ASM_REWRITE_TAC[IN_EC_CURVE] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REPEAT CONJ_TAC THEN
  ASM_SIMP_TAC[EC_CANHEIGHT_EQ_0; EC_CANHEIGHT_POS; EC_CANHEIGHT_FINITE] THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* A rank-at-most-1 criterion via canonical heights. Let E be a Weierstrass  *)
(* curve over Q with Delta <> 0 and T a set of points of order dividing 2,   *)
(* and suppose E(Q) has no points of order 4 and E(Q) = S + 2E(Q) with       *)
(* |S| < 4|T|. Then no two points of E(Q) are independent. Proof: for an     *)
(* independent pair minimizing h(x) + h(y), the 4|T| points ax + by + t      *)
(* (a, b in {0,1}, t in T) are pairwise incongruent mod 2E(Q), since         *)
(* otherwise halving gives a smaller independent pair. Points of S off the   *)
(* curve can only cover -Q or one fixed point, so they do not help.          *)
(* ========================================================================= *)


(* ------------------------------------------------------------------------- *)
(* Independent pairs, and halving a relation ax + by + t = 2w.               *)
(* ------------------------------------------------------------------------- *)

let NOPAIR_LINCOMB_2 = prove
 (`!G (P:num->A) c.
        P 0 IN group_carrier G
        ==> group_lincomb G P c 2 =
            group_mul G (group_zpow G (P 0) (c 0)) (group_zpow G (P 1) (c 1))`,
  REWRITE_TAC[TWO; ONE; group_lincomb] THEN
  SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW]);;

let NOPAIR_IND_IFF = prove
 (`!G x y:A.
        x IN group_carrier G /\ y IN group_carrier G
        ==> ((!u v. group_mul G (group_zpow G x u) (group_zpow G y v) =
                    group_id G <=> u = &0 /\ v = &0) <=>
             (!u v. group_mul G (group_zpow G x u) (group_zpow G y v) =
                    group_id G ==> u = &0 /\ v = &0))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN EQ_TAC THENL
   [FIRST_X_ASSUM(ACCEPT_TAC o SPECL [`u:int`; `v:int`]);
    STRIP_TAC THEN ASM_REWRITE_TAC[GROUP_ZPOW_0] THEN
    MATCH_MP_TAC GROUP_MUL_LID THEN REWRITE_TAC[GROUP_ID]]);;

let NOPAIR_INDEPENDENT_2 = prove
 (`!G (P:num->A).
        group_independent G P 2 <=>
        P 0 IN group_carrier G /\ P 1 IN group_carrier G /\
        !u v. group_mul G (group_zpow G (P 0) u) (group_zpow G (P 1) v) =
              group_id G <=> u = &0 /\ v = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_independent; ARITH_RULE `(i:num) < 2 <=> i = 0 \/ i = 1`;
              TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  MATCH_MP_TAC(TAUT `(a /\ b ==> (c <=> d))
                     ==> ((a /\ b) /\ c <=> a /\ b /\ d)`) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[NOPAIR_LINCOMB_2; NOPAIR_IND_IFF] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. if i = 0 then u else v:int`) THEN
    REWRITE_TAC[ARITH_RULE `~((1:num) = 0)`];
    X_GEN_TAC `c:num->int` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(c:num->int) 0`; `(c:num->int) 1`]) THEN
    REWRITE_TAC[]]);;

let NOPAIR_HALF = prove
 (`!G (x:A) y w t a b.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        w IN group_carrier G /\ t IN group_carrier G /\
        group_mul G t t = group_id G /\
        group_mul G w w =
        group_mul G (group_mul G (group_zpow G x a) (group_zpow G y b)) t /\
        ~(a = &0) /\
        (!u v. group_mul G (group_zpow G x u) (group_zpow G y v) = group_id G
               <=> u = &0 /\ v = &0)
        ==> !u v. group_mul G (group_zpow G w u) (group_zpow G y v) =
                  group_id G <=> u = &0 /\ v = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `w:A`; `y:A`] NOPAIR_IND_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o fst o EQ_IMP_RULE o
    SPECL [`a * &2 * u:int`; `b * &2 * u + v * &4:int`]) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; ARITH_EQ] THEN
    STRIP_TAC THEN UNDISCH_TAC `b * &2 * u + v * &4:int = &0` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\z:A. group_zpow G z (&4)`) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_ZPOW_ID] THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN
  SUBGOAL_THEN
   `group_zpow G (w:A) (u * &4) = group_zpow G (group_mul G w w) (&2 * u)`
  SUBST1_TAC THENL
   [MP_TAC(MATCH_MP GROUP_ZPOW_2 (ASSUME `(w:A) IN group_carrier G`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN
    AP_TERM_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_MUL; GROUP_ZPOW] THEN
  SUBGOAL_THEN `group_zpow G (t:A) (&2 * u) = group_id G` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_2; GROUP_ZPOW_ID]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL; GROUP_MUL_RID; GROUP_MUL; GROUP_ZPOW] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_MUL_ASSOC; GROUP_ZPOW]);;

(* ------------------------------------------------------------------------- *)
(* With a canonical height, a relation x + t = 2w, y + t = 2w or             *)
(* x + y + t = 2w (t of order 2) gives an independent pair of smaller        *)
(* total height.                                                             *)
(* ------------------------------------------------------------------------- *)

let NOPAIR_IND_SYM = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        (!u v. group_mul G (group_zpow G x u) (group_zpow G y v) = group_id G
               <=> u = &0 /\ v = &0)
        ==> (!u v. group_mul G (group_zpow G y u) (group_zpow G x v) =
                   group_id G <=> u = &0 /\ v = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:int`; `u:int`]) THEN
  SUBGOAL_THEN
   `group_mul G (group_zpow G y u) (group_zpow G x v):A =
    group_mul G (group_zpow G x v) (group_zpow G y u)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJ_ACI]);;

let NOPAIR_POS = prove
 (`!G (h:A->real) x y.
        abelian_group G /\
        (!x. x IN group_carrier G ==> &0 <= h x) /\
        (!x. x IN group_carrier G
             ==> (h x = &0 <=>
                  ?n. ~(n = 0) /\ group_pow G x n = group_id G)) /\
        x IN group_carrier G /\ y IN group_carrier G /\
        (!u v. group_mul G (group_zpow G x u) (group_zpow G y v) = group_id G
               <=> u = &0 /\ v = &0)
        ==> !u v. ~(u = &0 /\ v = &0)
                  ==> &0 < h(group_mul G (group_zpow G x u)
                                         (group_zpow G y v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_mul G (group_zpow G (x:A) u) (group_zpow G y v) IN
                group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(a = &0) ==> &0 < a`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(u:int = &0 /\ v:int = &0)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u * &n:int`; `v * &n:int`]) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL; GSYM ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW] THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW; INT_ENTIRE; INT_OF_NUM_EQ]);;

let NOPAIR_HEIGHT_TORSION = prove
 (`!G (h:A->real) z t.
        (!x. x IN group_carrier G ==> h(group_mul G x x) = &4 * h x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) =
                   &2 * h x + &2 * h y) /\
        z IN group_carrier G /\ t IN group_carrier G /\
        group_mul G t t = group_id G
        ==> h(group_mul G z t) = h z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "4")
    (CONJUNCTS_THEN2 (LABEL_TAC "p") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_inv G t:A = t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_LINV_EQ]; ALL_TAC] THEN
  REMOVE_THEN "p" (MP_TAC o SPECL [`z:A`; `t:A`]) THEN
  REMOVE_THEN "4" (fun th ->
    MP_TAC(SPEC `t:A` th) THEN MP_TAC(SPEC `group_id G:A` th)) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN REAL_ARITH_TAC);;

let NOPAIR_SMALLER_LEFT = prove
 (`!G (h:A->real) x y t w.
        abelian_group G /\
        (!x. x IN group_carrier G ==> h(group_mul G x x) = &4 * h x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) =
                   &2 * h x + &2 * h y) /\
        (!x. x IN group_carrier G ==> &0 <= h x) /\
        (!x. x IN group_carrier G
             ==> (h x = &0 <=>
                  ?n. ~(n = 0) /\ group_pow G x n = group_id G)) /\
        x IN group_carrier G /\ y IN group_carrier G /\
        t IN group_carrier G /\ w IN group_carrier G /\
        group_mul G t t = group_id G /\
        (!u v. group_mul G (group_zpow G x u) (group_zpow G y v) = group_id G
               <=> u = &0 /\ v = &0) /\
        (group_mul G x t = group_mul G w w \/
         group_mul G (group_mul G x y) t = group_mul G w w /\ h y <= h x)
        ==> (!u v. group_mul G (group_zpow G w u) (group_zpow G y v) =
                   group_id G <=> u = &0 /\ v = &0) /\
            h w < h x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `x:A`; `y:A`] NOPAIR_POS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`&1:int`; `&0:int`] th) THEN
                       MP_TAC(SPECL [`&1:int`; `-- &1:int`] th)) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_ZPOW_0; GROUP_ZPOW_MINUS1;
               GROUP_MUL_RID] THEN
  CONV_TAC INT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `group_mul G x y:A`; `t:A`]
    NOPAIR_HEIGHT_TORSION) THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `x:A`; `t:A`]
    NOPAIR_HEIGHT_TORSION) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(h:A->real)(group_mul G w w) = &4 * h w /\
    h(group_mul G x y) + h(group_mul G x (group_inv G y)) =
    &2 * h x + &2 * h y`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `w:A`; `t:A`; `&1:int`;
                   `&0:int`] NOPAIR_HALF);
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `w:A`; `t:A`; `&1:int`;
                   `&1:int`] NOPAIR_HALF)] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_ZPOW_0; GROUP_MUL_RID] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `group_mul G w w:A`)) THEN
  ASM_REAL_ARITH_TAC);;

let NOPAIR_SMALLER = prove
 (`!G (h:A->real) x y t w.
        abelian_group G /\
        (!x. x IN group_carrier G ==> h(group_mul G x x) = &4 * h x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) =
                   &2 * h x + &2 * h y) /\
        (!x. x IN group_carrier G ==> &0 <= h x) /\
        (!x. x IN group_carrier G
             ==> (h x = &0 <=>
                  ?n. ~(n = 0) /\ group_pow G x n = group_id G)) /\
        x IN group_carrier G /\ y IN group_carrier G /\
        t IN group_carrier G /\ w IN group_carrier G /\
        group_mul G t t = group_id G /\
        (!u v. group_mul G (group_zpow G x u) (group_zpow G y v) = group_id G
               <=> u = &0 /\ v = &0) /\
        (group_mul G x t = group_mul G w w \/
         group_mul G y t = group_mul G w w \/
         group_mul G (group_mul G x y) t = group_mul G w w)
        ==> ?x' y'. x' IN group_carrier G /\ y' IN group_carrier G /\
                    (!u v. group_mul G (group_zpow G x' u)
                                       (group_zpow G y' v) = group_id G
                           <=> u = &0 /\ v = &0) /\
                    h x' + h y' < h x + h y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`] NOPAIR_IND_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [MP_TAC(ISPECL [`G:A group`; `h:A->real`; `x:A`; `y:A`; `t:A`; `w:A`]
      NOPAIR_SMALLER_LEFT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`G:A group`; `h:A->real`; `y:A`; `x:A`; `t:A`; `w:A`]
      NOPAIR_SMALLER_LEFT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NOPAIR_IND_SYM THEN ASM_REWRITE_TAC[];
    DISJ_CASES_TAC(REAL_ARITH `(h:A->real) y <= h x \/ h x <= h y`) THENL
     [MP_TAC(ISPECL [`G:A group`; `h:A->real`; `x:A`; `y:A`; `t:A`; `w:A`]
        NOPAIR_SMALLER_LEFT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`w:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`G:A group`; `h:A->real`; `y:A`; `x:A`; `t:A`; `w:A`]
        NOPAIR_SMALLER_LEFT) THEN
      SUBGOAL_THEN `group_mul G y x:A = group_mul G x y` SUBST1_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `w:A`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC NOPAIR_IND_SYM THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* If there is no such relation, the points ax + by + t are pairwise         *)
(* incongruent mod 2G, which is impossible when G = S + 2G, |S| < 4|T|.      *)
(* ------------------------------------------------------------------------- *)

let NOPAIR_SQUARE_CANCEL = prove
 (`!G p z v:A.
        abelian_group G /\ p IN group_carrier G /\ z IN group_carrier G /\
        v IN group_carrier G /\
        group_mul G p (group_mul G z z) = group_mul G v v
        ==> ?w. w IN group_carrier G /\ p = group_mul G w w`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `group_mul G v (group_inv G z):A` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MP_TAC(ISPECL [`G:A group`; `v:A`; `group_inv G z:A`; `v:A`;
                 `group_inv G z:A`] ABELIAN_GROUP_MUL_MUL_SWAP) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:A group`; `z:A`; `z:A`; `group_inv G z:A`;
                 `group_inv G z:A`] ABELIAN_GROUP_MUL_MUL_SWAP) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_ID] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RID]);;

let NOPAIR_AC16 = prove
 (`!G x y t1 t2:A a1 b1 a2 b2.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        t1 IN group_carrier G /\ t2 IN group_carrier G
        ==> group_mul G
             (group_mul G
               (group_mul G (if ~(a1 <=> a2) then x else group_id G)
                            (if ~(b1 <=> b2) then y else group_id G))
               (group_mul G t1 t2))
             (group_mul G
               (group_mul G (if a1 /\ a2 then x else group_id G)
                            (if b1 /\ b2 then y else group_id G))
               (group_mul G (if a1 /\ a2 then x else group_id G)
                            (if b1 /\ b2 then y else group_id G))) =
            group_mul G
             (group_mul G (group_mul G (if a1 then x else group_id G)
                                       (if b1 then y else group_id G)) t1)
             (group_mul G (group_mul G (if a2 then x else group_id G)
                                       (if b2 then y else group_id G)) t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  MAP_EVERY BOOL_CASES_TAC [`a1:bool`; `a2:bool`; `b1:bool`; `b2:bool`] THEN
  ASM(fun thl -> CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 8
                            thl))
   [GROUP_MUL; GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID]);;

let NOPAIR_INCONGRUENT = prove
 (`!G (x:A) y s w1 w2 a1 b1 t1 a2 b2 t2.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        s IN group_carrier G /\ w1 IN group_carrier G /\
        w2 IN group_carrier G /\ t1 IN group_carrier G /\
        t2 IN group_carrier G /\
        group_mul G t1 t1 = group_id G /\ group_mul G t2 t2 = group_id G /\
        group_mul G (group_mul G (if a1 then x else group_id G)
                                 (if b1 then y else group_id G)) t1 =
        group_mul G s (group_mul G w1 w1) /\
        group_mul G (group_mul G (if a2 then x else group_id G)
                                 (if b2 then y else group_id G)) t2 =
        group_mul G s (group_mul G w2 w2)
        ==> (!z. z IN group_carrier G
                 ==> (group_mul G (group_mul G z z) (group_mul G z z) =
                      group_id G <=> group_mul G z z = group_id G)) /\
            (!t w. t IN group_carrier G /\ group_mul G t t = group_id G /\
                   w IN group_carrier G
                   ==> ~(group_mul G x t = group_mul G w w) /\
                       ~(group_mul G y t = group_mul G w w) /\
                       ~(group_mul G (group_mul G x y) t = group_mul G w w))
            ==> a1 = a2 /\ b1 = b2 /\ t1 = t2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. (if c then x else group_id G) IN group_carrier G /\
                    (if c then y else group_id G:A) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G t1 t2) (group_mul G t1 t2) = group_id G:A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `t1:A`; `t2:A`; `t1:A`; `t2:A`]
      ABELIAN_GROUP_MUL_MUL_SWAP) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?W. W IN group_carrier G /\
        group_mul G (group_mul G (if ~(a1 <=> a2) then x else group_id G)
                                 (if ~(b1 <=> b2) then y else group_id G))
                    (group_mul G t1 t2) = group_mul G W W:A`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NOPAIR_SQUARE_CANCEL THEN
    EXISTS_TAC `group_mul G (if a1 /\ a2 then x else group_id G)
                            (if b1 /\ b2 then y else group_id G):A` THEN
    EXISTS_TAC `group_mul G s (group_mul G w1 w2):A` THEN
    ASM_SIMP_TAC[GROUP_MUL; NOPAIR_AC16] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [ABELIAN_GROUP_MUL_AC]) THEN
    ASM(fun thl -> CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss [])
                              8 thl)) [GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G (group_id G) (group_id G)) (group_mul G t1 t2) =
    group_mul G t1 t2 /\
    group_mul G (group_mul G x (group_id G)) (group_mul G t1 t2) =
    group_mul G x (group_mul G t1 t2) /\
    group_mul G (group_mul G (group_id G) y) (group_mul G t1 t2) =
    group_mul G y (group_mul G t1 t2):A`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL; GROUP_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `group_mul G W W:A`)) THEN
  ASM_CASES_TAC `a1 <=> a2` THEN ASM_CASES_TAC `b1 <=> b2` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `W:A` o check (fun th ->
      length(fst(strip_forall(concl th))) = 1)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `group_mul G W W:A`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `t1:A`; `t2:A`; `t2:A`] GROUP_MUL_RCANCEL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_mul G t1 t2:A`; `W:A`] o
    check (fun th -> length(fst(strip_forall(concl th))) = 2)) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
     ASM_REWRITE_TAC[]]));;

let NOPAIR_COUNT = prove
 (`!G (S:A->bool) U x y.
        abelian_group G /\ FINITE S /\ FINITE U /\ CARD S < 4 * CARD U /\
        S SUBSET group_carrier G /\
        (!t. t IN U
             ==> t IN group_carrier G /\ group_mul G t t = group_id G) /\
        (!z. z IN group_carrier G
             ==> ?s w. s IN S /\ w IN group_carrier G /\
                       z = group_mul G s (group_mul G w w)) /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> (!z. z IN group_carrier G
                 ==> (group_mul G (group_mul G z z) (group_mul G z z) =
                      group_id G <=> group_mul G z z = group_id G)) /\
            (!t w. t IN group_carrier G /\ group_mul G t t = group_id G /\
                   w IN group_carrier G
                   ==> ~(group_mul G x t = group_mul G w w) /\
                       ~(group_mul G y t = group_mul G w w) /\
                       ~(group_mul G (group_mul G x y) t = group_mul G w w))
            ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "nr") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `!z. z IN (:bool) CROSS ((:bool) CROSS U)
        ==> ?s w. s IN S /\ w IN group_carrier G /\
                  group_mul G
                   (group_mul G (if FST z then x else group_id G)
                                (if FST(SND z) then y else group_id G))
                   (SND(SND z)) =
                  group_mul G s (group_mul G w w):A`
  MP_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`a:bool`; `b:bool`; `t:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    TRY COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sf:bool#bool#A->A`
   (X_CHOOSE_THEN `wf:bool#bool#A->A` (LABEL_TAC "sw"))) THEN
  SUBGOAL_THEN
   `CARD((:bool) CROSS ((:bool) CROSS (U:A->bool))) <= CARD(S:A->bool)`
  MP_TAC THENL
   [TRANS_TAC LE_TRANS
     `CARD(IMAGE (sf:bool#bool#A->A) ((:bool) CROSS ((:bool) CROSS U)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_UNIV; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`a1:bool`; `b1:bool`; `t1:A`;
                           `a2:bool`; `b2:bool`; `t2:A`] THEN
      STRIP_TAC THEN
      USE_THEN "sw" (MP_TAC o SPEC `(a2,b2,t2):bool#bool#A`) THEN
      USE_THEN "sw" (MP_TAC o SPEC `(a1,b1,t1):bool#bool#A`) THEN
      REWRITE_TAC[IN_CROSS; IN_UNIV; FST; SND] THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`;
                     `(sf:bool#bool#A->A)(a1,b1,t1)`;
                     `(wf:bool#bool#A->A)(a1,b1,t1)`;
                     `(wf:bool#bool#A->A)(a2,b2,t2)`;
                     `a1:bool`; `b1:bool`; `t1:A`; `a2:bool`; `b2:bool`;
                     `t2:A`] NOPAIR_INCONGRUENT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "nr" (fun th -> DISCH_THEN(fun th' -> MP_TAC(MP th' th))) THEN
      REWRITE_TAC[];
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:bool#bool#A` THEN DISCH_TAC THEN
      USE_THEN "sw" (MP_TAC o SPEC `z:bool#bool#A`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CROSS; FINITE_CROSS; FINITE_BOOL; CARD_BOOL] THEN
  UNDISCH_TAC `CARD(S:A->bool) < 4 * CARD(U:A->bool)` THEN ARITH_TAC);;

let NOPAIR_GROUP = prove
 (`!G (h:A->real) S U (P:num->A).
        abelian_group G /\
        (!x. x IN group_carrier G ==> h(group_mul G x x) = &4 * h x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) =
                   &2 * h x + &2 * h y) /\
        (!x. x IN group_carrier G ==> &0 <= h x) /\
        (!B. FINITE {x | x IN group_carrier G /\ h x <= B}) /\
        (!x. x IN group_carrier G
             ==> (h x = &0 <=>
                  ?n. ~(n = 0) /\ group_pow G x n = group_id G)) /\
        FINITE S /\ FINITE U /\ CARD S < 4 * CARD U /\
        S SUBSET group_carrier G /\
        (!t. t IN U
             ==> t IN group_carrier G /\ group_mul G t t = group_id G) /\
        (!z. z IN group_carrier G
             ==> (group_mul G (group_mul G z z) (group_mul G z z) =
                  group_id G <=> group_mul G z z = group_id G)) /\
        (!z. z IN group_carrier G
             ==> ?s w. s IN S /\ w IN group_carrier G /\
                       z = group_mul G s (group_mul G w w))
        ==> ~group_independent G P 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NOPAIR_INDEPENDENT_2] THEN
  SUBGOAL_THEN
   `!p:A#A. ~(FST p IN group_carrier G /\ SND p IN group_carrier G /\
              !u v. group_mul G (group_zpow G (FST p) u)
                                (group_zpow G (SND p) v) = group_id G
                    <=> u = &0 /\ v = &0)`
   (MP_TAC o SPEC `((P:num->A) 0,(P:num->A) 1)`) THENL
   [ALL_TAC; REWRITE_TAC[FST; SND]] THEN
  SUBGOAL_THEN
   `WF(\p q:A#A. (FST p IN group_carrier G /\ SND p IN group_carrier G /\
                  !u v. group_mul G (group_zpow G (FST p) u)
                                    (group_zpow G (SND p) v) = group_id G
                        <=> u = &0 /\ v = &0) /\
                 h(FST p) + h(SND p) < h(FST q) + h(SND q))`
  MP_TAC THENL
   [MATCH_MP_TAC WF_FINITE THEN REWRITE_TAC[REAL_LT_REFL] THEN
    CONJ_TAC THENL [SMT_TAC[REAL_LT_TRANS]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x:A | x IN group_carrier G /\ h x <= h x0 + h y0} CROSS
                {x:A | x IN group_carrier G /\ h x <= h x0 + h y0}` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= (h:A->real) x /\ &0 <= h y` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[WF_IND] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `S:A->bool`; `U:A->bool`; `x:A`; `y:A`]
    NOPAIR_COUNT) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:A`; `w:A`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`; `x:A`; `y:A`; `t:A`; `w:A`]
    NOPAIR_SMALLER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':A` (X_CHOOSE_THEN `y':A` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`x':A`; `y':A`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Elements of S outside the group are harmless if each one, added to        *)
(* group elements p, lands in the group only at inv(p) or at a single        *)
(* fixed element.                                                            *)
(* ------------------------------------------------------------------------- *)

let NOPAIR_SHIFT = prove
 (`!G x s y r:A.
        abelian_group G /\ x IN group_carrier G /\ s IN group_carrier G /\
        y IN group_carrier G /\ r IN group_carrier G /\
        group_mul G x (group_mul G r r) = group_mul G s (group_mul G y y)
        ==> x = group_mul G s
                 (group_mul G (group_mul G y (group_inv G r))
                              (group_mul G y (group_inv G r)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `y:A`; `group_inv G r:A`; `y:A`;
                 `group_inv G r:A`] ABELIAN_GROUP_MUL_MUL_SWAP) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A`; `group_mul G y y:A`;
                 `group_mul G (group_inv G r) (group_inv G r):A`]
    GROUP_MUL_ASSOC) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `group_mul G r r:A`;
                 `group_mul G (group_inv G r) (group_inv G r):A`]
    GROUP_MUL_ASSOC) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:A group`; `r:A`; `r:A`; `group_inv G r:A`;
                 `group_inv G r:A`] ABELIAN_GROUP_MUL_MUL_SWAP) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]);;

let NOPAIR_POW_INJ = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        (!u v. group_mul G (group_zpow G x u) (group_zpow G y v) = group_id G
               <=> u = &0 /\ v = &0)
        ==> !m n. group_pow G (group_mul G x x) m =
                  group_pow G (group_mul G x x) n <=> m = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_element_order G (group_mul G x x:A) = 0` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0; GROUP_MUL] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&(2 * n):int`; `&0:int`]) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_POW; GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_POW;
                 GROUP_POW_MUL; GROUP_POW_2] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW; GROUP_MUL];
    ASM_SIMP_TAC[GROUP_POW_EQ; GROUP_MUL; CONG_MOD_0]]);;

let NOPAIR_COVER = prove
 (`!G (S:A->bool) x0 y0.
        abelian_group G /\ FINITE S /\
        x0 IN group_carrier G /\ y0 IN group_carrier G /\
        (!u v. group_mul G (group_zpow G x0 u) (group_zpow G y0 v) =
               group_id G <=> u = &0 /\ v = &0) /\
        (!z. z IN group_carrier G
             ==> ?s w. s IN S /\ w IN group_carrier G /\
                       z = group_mul G s (group_mul G w w))
        ==> (!s p q. ~(s IN group_carrier G) /\
                     p IN group_carrier G /\ q IN group_carrier G /\
                     group_mul G s p IN group_carrier G /\
                     group_mul G s q IN group_carrier G /\
                     ~(group_mul G s p = group_inv G p) /\
                     ~(group_mul G s q = group_inv G q)
                     ==> group_mul G s p = group_mul G s q)
            ==> !z. z IN group_carrier G
                    ==> ?s w. s IN IMAGE (\s. if s IN group_carrier G then s
                                              else group_id G) S /\
                              w IN group_carrier G /\
                              z = group_mul G s (group_mul G w w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(fun junk ->
   X_GEN_TAC `z:A` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`G:A group`; `x0:A`; `y0:A`] NOPAIR_POW_INJ) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o GEN `k:num` o
     SPEC `group_mul G z (group_pow G (group_mul G x0 x0) k):A` o
     check (fun th -> can (find_term is_exists) (concl th))) THEN
   ASM_SIMP_TAC[GROUP_MUL; GROUP_POW] THEN REWRITE_TAC[SKOLEM_THM] THEN
   DISCH_THEN(X_CHOOSE_THEN `sf:num->A`
     (X_CHOOSE_THEN `wf:num->A` (LABEL_TAC "sw"))) THEN
   ASM_CASES_TAC `?k. (sf:num->A) k IN group_carrier G` THENL
    [FIRST_X_ASSUM(X_CHOOSE_TAC `k:num`) THEN
     USE_THEN "sw" (STRIP_ASSUME_TAC o SPEC `k:num`) THEN
     MAP_EVERY EXISTS_TAC
      [`(sf:num->A) k`;
       `group_mul G ((wf:num->A) k) (group_inv G (group_pow G x0 k))`] THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(sf:num->A) k` THEN
       ASM_REWRITE_TAC[];
       ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
       MATCH_MP_TAC NOPAIR_SHIFT THEN
       ASM_SIMP_TAC[GROUP_POW; GSYM ABELIAN_GROUP_MUL_POW]];
     ALL_TAC] THEN
   FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
   ASM_CASES_TAC
    `?k. group_mul G z (group_pow G (group_mul G x0 x0) k) =
         group_inv G (group_mul G ((wf:num->A) k) (wf k))` THENL
    [FIRST_X_ASSUM(X_CHOOSE_TAC `k:num`) THEN
     USE_THEN "sw" (fun th -> let th' = SPEC `k:num` th in
       ASSUME_TAC(CONJUNCT1 th') THEN
       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
     MAP_EVERY EXISTS_TAC
      [`group_id G:A`;
       `group_mul G (group_inv G ((wf:num->A) k))
                    (group_inv G (group_pow G x0 k))`] THEN
     REPEAT CONJ_TAC THENL
      [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(sf:num->A) k` THEN
       ASM_REWRITE_TAC[];
       ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
       MATCH_MP_TAC NOPAIR_SHIFT THEN
       ASM_SIMP_TAC[GROUP_POW; GROUP_ID; GROUP_INV; GROUP_MUL; GROUP_MUL_LID;
                    GSYM ABELIAN_GROUP_MUL_POW; GROUP_INV_MUL]];
     ALL_TAC] THEN
   FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
   MATCH_MP_TAC(TAUT `F ==> p`) THEN
   SUBGOAL_THEN `!m n. (sf:num->A) m = sf n ==> m = n` ASSUME_TAC THENL
    [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN DISCH_TAC THEN
     USE_THEN "sw" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
     USE_THEN "sw" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
     REMOVE_THEN "sw" (K ALL_TAC) THEN
     FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
       concl th = `(sf:num->A) m = sf n`)) THEN
     FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC I [GSYM th]) o
       check (fun th -> is_forall(concl th) &&
         is_iff(snd(strip_forall(concl th))))) THEN
     SUBGOAL_THEN
      `group_pow G (group_mul G (x0:A) x0) m IN group_carrier G /\
       group_pow G (group_mul G x0 x0) n IN group_carrier G`
     STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW; GROUP_MUL]; ALL_TAC] THEN
     MP_TAC(ISPECL [`G:A group`; `z:A`;
                    `group_pow G (group_mul G x0 x0) m:A`;
                    `group_pow G (group_mul G x0 x0) n:A`]
       GROUP_MUL_LCANCEL) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
     MATCH_MP_TAC junk THEN
     REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
       is_eq(concl th) &&
       mem (lhs(concl th))
        [`group_mul G z (group_pow G (group_mul G x0 x0) m):A`;
         `group_mul G z (group_pow G (group_mul G x0 x0) n):A`]))) THEN
     ASM_SIMP_TAC[GROUP_MUL; GROUP_POW];
     ALL_TAC] THEN
   MP_TAC(ISPECL [`sf:num->A`; `S:A->bool`] FINITE_IMAGE_INJ) THEN
   ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[UNIV_GSPEC; GSYM INFINITE; num_INFINITE]));;

let NOPAIR_GROUP_JUNK = prove
 (`!G (h:A->real) S U (P:num->A).
        abelian_group G /\
        (!x. x IN group_carrier G ==> h(group_mul G x x) = &4 * h x) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> h(group_mul G x y) + h(group_mul G x (group_inv G y)) =
                   &2 * h x + &2 * h y) /\
        (!x. x IN group_carrier G ==> &0 <= h x) /\
        (!B. FINITE {x | x IN group_carrier G /\ h x <= B}) /\
        (!x. x IN group_carrier G
             ==> (h x = &0 <=>
                  ?n. ~(n = 0) /\ group_pow G x n = group_id G)) /\
        FINITE S /\ FINITE U /\ CARD S < 4 * CARD U /\
        (!t. t IN U
             ==> t IN group_carrier G /\ group_mul G t t = group_id G) /\
        (!z. z IN group_carrier G /\
             group_mul G (group_mul G z z) (group_mul G z z) = group_id G
             ==> group_mul G z z = group_id G) /\
        (!z. z IN group_carrier G
             ==> ?s w. s IN S /\ w IN group_carrier G /\
                       z = group_mul G s (group_mul G w w)) /\
        (!s p q. ~(s IN group_carrier G) /\
                 p IN group_carrier G /\ q IN group_carrier G /\
                 group_mul G s p IN group_carrier G /\
                 group_mul G s q IN group_carrier G /\
                 ~(group_mul G s p = group_inv G p) /\
                 ~(group_mul G s q = group_inv G q)
                 ==> group_mul G s p = group_mul G s q)
        ==> ~group_independent G P 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [NOPAIR_INDEPENDENT_2]) THEN
  MP_TAC(ISPECL [`G:A group`; `S:A->bool`; `(P:num->A) 0`; `(P:num->A) 1`]
    NOPAIR_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->real`;
                 `IMAGE (\s. if s IN group_carrier G then s else group_id G)
                        (S:A->bool)`;
                 `U:A->bool`; `P:num->A`] NOPAIR_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    TRANS_TAC LET_TRANS `CARD(S:A->bool)` THEN ASM_SIMP_TAC[CARD_IMAGE_LE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `s:A` THEN
    DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> aconv
       (concl th)
       `!z. z IN group_carrier G /\
            group_mul G (group_mul G z z) (group_mul G z z) = group_id G
            ==> group_mul G z z = group_id G:A`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL_LID THEN
      REWRITE_TAC[GROUP_ID]]]);;

(* ------------------------------------------------------------------------- *)
(* On E(Q), a point s off the curve has s + P on the curve only for          *)
(* P with the same x-coordinate as s (one fixed sum) or s + P = -P.          *)
(* ------------------------------------------------------------------------- *)

let NOPAIR_RATIONAL_DIV = prove
 (`!x y. ring_div rational_field x y = if rational y then x / y else &0`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RATIONAL_FIELD_OPS] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_ZERO; ring_unit; IN_RATIONAL_FIELD] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_MUL_RZERO]);;

let NOPAIR_EC_JUNK_SOME = prove
 (`!a1 a2 a3 a4 a6 u v x2 y2.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(u,v)) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6)
         (ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(u,v)) (SOME(x2,y2))) /\
        ~(ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(u,v)) (SOME(x2,y2)) =
          ec_neg(rational_field,a1,a2,a3,a4,a6) (SOME(x2,y2)))
        ==> x2 = u /\ ~(v + (y2 + (a1 * u + a3)) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x2:real = u` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(u,v))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `SOME(u:real,v:real) =
                  ec_neg(rational_field,a1,a2,a3,a4,a6) (SOME(u,y2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ; RATIONAL_FIELD_CLAUSES] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(u:real = x2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `ec_add(rational_field,a1,a2,a3,a4,a6)` (concl th)))) THEN
  ASM_REWRITE_TAC[ec_add; ec_neg] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; ec_curve;
              option_INJ; PAIR_EQ; IN_RATIONAL_FIELD] THEN
  ABBREV_TAC `l = ring_div rational_field (y2 - v) (x2 - u)` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
   `ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x2,y2))`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
   `~ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(u,v))`)) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; ec_curve;
              IN_RATIONAL_FIELD] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `x3 = (l pow 2 + a1 * l) - (a2 + (u + x2))` THEN
  ABBREV_TAC `y3 = --((l + a1) * x3 + (v - l * u)) - a3` THEN
  ASM_CASES_TAC `rational u` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~rational(x2 - u)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~rational u` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `u = x2 - (x2 - u)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_SIMP_TAC[RATIONAL_CLOSED]];
      ALL_TAC] THEN
    SUBGOAL_THEN `l = &0` SUBST_ALL_TAC THENL
     [EXPAND_TAC "l" THEN REWRITE_TAC[NOPAIR_RATIONAL_DIV] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~rational u` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `u = --x3 - (a2 + x2)` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[RATIONAL_CLOSED]]] THEN
  SUBGOAL_THEN `l * (x2 - u) = y2 - v` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[NOPAIR_RATIONAL_DIV] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED] THEN MATCH_MP_TAC REAL_DIV_RMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x3:real = x2` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `rational(y3 + a1 * x3 + a3 + y2) /\ rational(x3 - x2)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
    SUBGOAL_THEN `rational l` ASSUME_TAC THENL
     [SUBGOAL_THEN `l = --(y3 + a1 * x3 + a3 + y2) / (x3 - x2)` SUBST1_TAC
      THENL [ALL_TAC; ASM_SIMP_TAC[RATIONAL_CLOSED]] THEN
      MATCH_MP_TAC(REAL_FIELD `~(d = &0) /\ l * d = n ==> l = n / d`) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        let t = concl th in
        is_eq t && mem (rhs t) [`y3:real`; `y2 - v`]))) THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `rational v` ASSUME_TAC THENL
     [SUBGOAL_THEN `v = y2 - l * (x2 - u)` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[RATIONAL_CLOSED]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_conj(dest_neg(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let t = concl th in is_eq t &&
      mem (rhs t) [`y3:real`; `x3:real`; `y2 - v`;
                   `x2 pow 3 + a2 * x2 pow 2 + a4 * x2 + a6`;
                   `x3 pow 3 + a2 * x3 pow 2 + a4 * x3 + a6`]))) THEN
    UNDISCH_TAC `~(x3:real = x2)` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let t = concl th in is_eq t && mem (rhs t) [`y3:real`; `y2 - v`]))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;

let NOPAIR_EC_JUNK_FORM = prove
 (`!a1 a2 a3 a4 a6 s P.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~ec_curve(rational_field,a1,a2,a3,a4,a6) s /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
        ec_curve(rational_field,a1,a2,a3,a4,a6)
         (ec_add(rational_field,a1,a2,a3,a4,a6) s P) /\
        ~(ec_add(rational_field,a1,a2,a3,a4,a6) s P =
          ec_neg(rational_field,a1,a2,a3,a4,a6) P)
        ==> ?u v y. s = SOME(u,v) /\ P = SOME(u,y) /\
                    ~(v + (y + (a1 * u + a3)) = &0)`,
  REPLICATE_TAC 5 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1(CONJUNCT2 ec_add)] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x2:real`; `y2:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `v:real`; `x2:real`; `y2:real`]
    NOPAIR_EC_JUNK_SOME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `v:real`; `y2:real`] THEN
  ASM_REWRITE_TAC[]);;

let NOPAIR_EC_JUNK = prove
 (`!a1 a2 a3 a4 a6 s P Q.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~ec_curve(rational_field,a1,a2,a3,a4,a6) s /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
        ec_curve(rational_field,a1,a2,a3,a4,a6)
         (ec_add(rational_field,a1,a2,a3,a4,a6) s P) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6)
         (ec_add(rational_field,a1,a2,a3,a4,a6) s Q) /\
        ~(ec_add(rational_field,a1,a2,a3,a4,a6) s P =
          ec_neg(rational_field,a1,a2,a3,a4,a6) P) /\
        ~(ec_add(rational_field,a1,a2,a3,a4,a6) s Q =
          ec_neg(rational_field,a1,a2,a3,a4,a6) Q)
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) s P =
            ec_add(rational_field,a1,a2,a3,a4,a6) s Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `s:(real#real)option`; `Q:(real#real)option`]
    NOPAIR_EC_JUNK_FORM) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `s:(real#real)option`; `P:(real#real)option`]
    NOPAIR_EC_JUNK_FORM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real`; `v:real`; `y:real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u':real`; `v':real`; `y':real`] THEN STRIP_TAC THEN
  UNDISCH_TAC `s:(real#real)option = SOME(u',v')` THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let EC_NO_INDEPENDENT_PAIR = prove
 (`!a1 a2 a3 a4 a6 S T.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE S /\ FINITE T /\ CARD S < 4 * CARD T /\
        (!t. t IN T
             ==> ec_curve(rational_field,a1,a2,a3,a4,a6) t /\
                 ec_add(rational_field,a1,a2,a3,a4,a6) t t = NONE) /\
        (!x. ec_curve(rational_field,a1,a2,a3,a4,a6) x /\
             ec_add(rational_field,a1,a2,a3,a4,a6)
              (ec_add(rational_field,a1,a2,a3,a4,a6) x x)
              (ec_add(rational_field,a1,a2,a3,a4,a6) x x) = NONE
             ==> ec_add(rational_field,a1,a2,a3,a4,a6) x x = NONE) /\
        (!x. ec_curve(rational_field,a1,a2,a3,a4,a6) x
             ==> ?s y. s IN S /\ ec_curve(rational_field,a1,a2,a3,a4,a6) y /\
                       x = ec_add(rational_field,a1,a2,a3,a4,a6) s
                            (ec_add(rational_field,a1,a2,a3,a4,a6) y y))
        ==> !P. ~group_independent
                  (ec_group(rational_field,a1,a2,a3,a4,a6)) P 2`,
  MAP_EVERY X_GEN_TAC
   [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
    `S:(real#real)option->bool`; `U:(real#real)option->bool`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(SPECL
     [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`] th))
   [EC_RATIONAL_GROUP; EC_CANHEIGHT_DOUBLE; EC_CANHEIGHT_PARALLELOGRAM;
    EC_CANHEIGHT_POS; EC_CANHEIGHT_FINITE; EC_CANHEIGHT_EQ_0;
    NOPAIR_EC_JUNK] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `P:num->(real#real)option` THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `ec_canheight(rational_field,a1,a2,a3,a4,a6)`;
                 `S:(real#real)option->bool`; `U:(real#real)option->bool`;
                 `P:num->(real#real)option`] NOPAIR_GROUP_JUNK) THEN
  ASM_REWRITE_TAC[ISPEC `ec_curve(rational_field,a1,a2,a3,a4,a6)` IN]);;

(* ------------------------------------------------------------------------- *)
(* Halving: every point is s + 2Q with s in a set of at most |t0| |s0|       *)
(* points, when t0 and s0 cover the images of alpha and alpha-bar.           *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_HALVING = prove
 (`!a b:int t0 s0.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!d. d divides b /\ ~(d = &0)
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t * real_of_int d =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2)
        ==> ?S. FINITE S /\ CARD S <= CARD t0 * CARD s0 /\
                (!s. s IN S
                     ==> ec_curve(rational_field,&0,real_of_int a,&0,
                                  real_of_int b,&0) s) /\
                !P. ec_curve(rational_field,&0,real_of_int a,&0,
                             real_of_int b,&0) P
                    ==> ?s Q. s IN S /\
                              ec_curve(rational_field,&0,real_of_int a,&0,
                                       real_of_int b,&0) Q /\
                              P = ec_add(rational_field,&0,real_of_int a,&0,
                                         real_of_int b,&0) s
                                   (ec_add(rational_field,&0,real_of_int a,&0,
                                           real_of_int b,&0) Q Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOG2_INT_HYPS o
    CONJ (ASSUME `~(b:int = &0)`)) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `t0:(real#real)option->bool`]
    RATIONAL_ISOG2_ALPHA_POINTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_FACTS) THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`] ISOG2_RAT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,real_of_int a,&0,
                           real_of_int b,&0)` THEN
  ABBREV_TAC `H = ec_group(rational_field,&0,--(&2 * real_of_int a),&0,
                           real_of_int a pow 2 - &4 * real_of_int b,&0)` THEN
  ABBREV_TAC `fi = ec_isog2 rational_field (real_of_int a,real_of_int b)` THEN
  ABBREV_TAC
   `fd = ec_isog2_dual rational_field (real_of_int a,real_of_int b)` THEN
  DISCH_THEN(fun gth ->
    let ths = CONJUNCTS gth in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 5 ths; el 10 ths; el 11 ths] THEN
    let gr = end_itlist CONJ
              [el 1 ths; el 2 ths; el 3 ths; el 4 ths;
               el 6 ths; el 7 ths; el 8 ths; el 9 ths] in
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(t0:(real#real)option->bool) SUBSET group_carrier G /\
      (s0:(real#real)option->bool) SUBSET group_carrier H /\
      (!y. y IN group_carrier G ==> fd(fi y) = group_mul G y y) /\
      (!y. y IN group_carrier G
           ==> ?t q. t IN t0 /\ q IN group_carrier H /\
                     y = group_mul G t (fd q)) /\
      (!q. q IN group_carrier H
           ==> ?s r. s IN IMAGE (group_inv H) s0 /\ r IN group_carrier G /\
                     q = group_mul H s (fi r))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[gr; SUBSET; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `s:(real#real)option` THEN DISCH_TAC THEN
        REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN EXPAND_TAC "fd" THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fd" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `t0:(real#real)option->bool`;
                       `y:(real#real)option`] EC_ISOG2_DUAL_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[];
        X_GEN_TAC `q:(real#real)option` THEN REWRITE_TAC[IN] THEN
        DISCH_TAC THEN EXPAND_TAC "fi" THEN
        MP_TAC(ISPECL [`a:int`; `b:int`; `s0:(real#real)option->bool`;
                       `q:(real#real)option`] EC_ISOG2_COVER) THEN
        ASM_SIMP_TAC[] THEN REWRITE_TAC[IN] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?S:(real#real)option->bool.
          FINITE S /\
          CARD S <= CARD(t0:(real#real)option->bool) *
                    CARD(s0:(real#real)option->bool) /\
          S SUBSET group_carrier G /\
          !P. P IN group_carrier G
              ==> ?s Q. s IN S /\ Q IN group_carrier G /\
                        P = group_mul G s (group_mul G Q Q)`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[gr; SUBSET] THEN REWRITE_TAC[IN]]) THEN
  EXISTS_TAC
   `IMAGE (\z. group_mul G (FST z)
                ((fd:(real#real)option->(real#real)option)
                 (group_inv H (SND z))))
          ((t0:(real#real)option->bool) CROSS
           (s0:(real#real)option->bool))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_CROSS THEN
    ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS `CARD((t0:(real#real)option->bool) CROSS
                             (s0:(real#real)option->bool))` THEN
    ASM_SIMP_TAC[CARD_IMAGE_LE; FINITE_CROSS; CARD_CROSS; LE_REFL];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`t:(real#real)option`; `s:(real#real)option`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `group_homomorphism(H,G)
      (fd:(real#real)option->(real#real)option)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC GROUP_INV THEN ASM SET_TAC[];
    X_GEN_TAC `x:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`;
                   `H:((real#real)option)group`;
                   `fi:(real#real)option->(real#real)option`;
                   `fd:(real#real)option->(real#real)option`;
                   `t0:(real#real)option->bool`;
                   `IMAGE (group_inv H) (s0:(real#real)option->bool)`;
                   `x:(real#real)option`] GROUP_ISOGENY_HALVING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s0:(real#real)option->bool) SUBSET group_carrier H` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A rank <= 1 criterion from a 2-isogeny descent count.                     *)
(* ------------------------------------------------------------------------- *)

let EC_ISOG2_RANK_LE_1 = prove
 (`!a b:int t0 s0 t2.
        ~(b = &0) /\ ~(a pow 2 - &4 * b = &0) /\ FINITE t0 /\ FINITE s0 /\
        (!t. t IN t0
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!d. d divides b /\ ~(d = &0)
             ==> ?t w. t IN t0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (real_of_int a,real_of_int b) t * real_of_int d =
                       w pow 2) /\
        (!s. s IN s0
             ==> ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                          real_of_int a pow 2 - &4 * real_of_int b,&0) s) /\
        (!q. ec_curve(rational_field,&0,--(&2 * real_of_int a),&0,
                      real_of_int a pow 2 - &4 * real_of_int b,&0) q
             ==> ?s w. s IN s0 /\ rational w /\
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) q *
                       ec_isog2_alpha rational_field
                        (--(&2 * real_of_int a),
                         real_of_int a pow 2 - &4 * real_of_int b) s =
                       w pow 2) /\
        FINITE t2 /\ CARD t0 * CARD s0 < 4 * CARD t2 /\
        (!t. t IN t2
             ==> ec_curve(rational_field,&0,real_of_int a,&0,
                          real_of_int b,&0) t /\
                 ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  t t = NONE) /\
        (!x. ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,&0) x /\
             ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
              (ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                x x)
              (ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                x x) = NONE
             ==> ec_add(rational_field,&0,real_of_int a,&0,real_of_int b,&0)
                  x x = NONE)
        ==> !P. ~group_independent
                  (ec_group(rational_field,&0,real_of_int a,&0,
                            real_of_int b,&0)) P 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `t0:(real#real)option->bool`;
                `s0:(real#real)option->bool`] EC_ISOG2_HALVING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(real#real)option->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EC_NO_INDEPENDENT_PAIR THEN
  MAP_EVERY EXISTS_TAC
   [`S:(real#real)option->bool`; `t2:(real#real)option->bool`] THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT; EC_DISC_ISOG2_FORM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; ARITH_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_pow_th; GSYM int_mul_th;
                GSYM int_sub_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ASM_ARITH_TAC]);;

(* ========================================================================= *)
(* The congruent number curve E5: y^2 = x^3 - 25x. Its torsion subgroup is   *)
(* the 2-torsion {O, (0,0), (5,0), (-5,0)}, by good reduction at 3, and the  *)
(* 2-isogeny descent via y^2 = x^3 + 100x gives |E5(Q)/2E5(Q)| <= 8.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* k^2 = a m^4 + b n^4 has no coprime solutions for (a,b) one of (2,50),     *)
(* (50,2) and (10,10): look mod 5. Divisors of -25 and of 100.               *)
(* ------------------------------------------------------------------------- *)

let CONG5_INT_REM_CASES = prove
 (`!x:int. x rem &5 = &0 \/ x rem &5 = &1 \/ x rem &5 = &2 \/
           x rem &5 = &3 \/ x rem &5 = &4`,
  GEN_TAC THEN MP_TAC(SPECL [`x:int`; `&5:int`] INT_DIVISION) THEN
  INT_ARITH_TAC);;

let CONG5_INT_DIVIDES_SQUARE = prove
 (`!x:int. &5 divides x pow 2 <=> &5 divides x`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG5_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG5_INT_SQUARE_NE_2 = prove
 (`!x:int. ~((x pow 2 == &2) (mod &5))`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG5_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG5_INT_FOURTH = prove
 (`!x:int. ~(&5 divides x) ==> (x pow 4 == &1) (mod &5)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0; GSYM INT_REM_EQ] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `x:int` CONG5_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG5_INT_SUM4 = prove
 (`!m n:int. coprime(m,n) ==> ~(&5 divides m pow 4 + n pow 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_COPRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `&5:int`) THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  ONCE_REWRITE_TAC[GSYM INT_ADD_REM] THEN
  ONCE_REWRITE_TAC[GSYM INT_POW_REM] THEN
  STRIP_ASSUME_TAC(SPEC `m:int` CONG5_INT_REM_CASES) THEN
  STRIP_ASSUME_TAC(SPEC `n:int` CONG5_INT_REM_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let CONG5_INT_CASES = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &10 * m pow 4 + &10 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [ASM_CASES_TAC `&5 divides (m:int)` THENL
     [ALL_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP CONG5_INT_FOURTH) THEN
      REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
      MP_TAC(SPEC `k:int` CONG5_INT_SQUARE_NE_2) THEN
      REWRITE_TAC[int_congruent] THEN
      EXISTS_TAC `&2 * d + &10 * (n:int) pow 4` THEN ASM_INT_ARITH_TAC] THEN
    SUBGOAL_THEN `~(&5 divides (n:int))` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&5:int` o
        GEN_REWRITE_RULE I [INT_COPRIME]) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
      CONV_TAC INT_REDUCE_CONV;
      UNDISCH_TAC `&5 divides (m:int)` THEN REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST_ALL_TAC)] THEN
    SUBGOAL_THEN `&5 divides (k:int)` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONG5_INT_DIVIDES_SQUARE] THEN
      ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&250 * (b:int) pow 4 + &10 * n pow 4` THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CONG5_INT_FOURTH) THEN
    REWRITE_TAC[int_congruent] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    MP_TAC(SPEC `a:int` CONG5_INT_SQUARE_NE_2) THEN
    REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `&10 * (b:int) pow 4 + &2 * d` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    CONV_TAC INT_RING;
    SUBGOAL_THEN `&5 divides (k:int)` MP_TAC THENL
     [ONCE_REWRITE_TAC[GSYM CONG5_INT_DIVIDES_SQUARE] THEN
      ASM_REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `&2 * (m:int) pow 4 + &2 * n pow 4` THEN INT_ARITH_TAC;
      REWRITE_TAC[int_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` SUBST_ALL_TAC)] THEN
    MP_TAC(SPECL [`m:int`; `n:int`] CONG5_INT_SUM4) THEN
    ASM_REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&3 * (a:int) pow 2 - (m pow 4 + n pow 4)` THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_RING]);;

let CONG5_INT_NO_SOLUTIONS = prove
 (`!m n k:int.
        coprime(m,n)
        ==> ~(k pow 2 = &2 * m pow 4 + &50 * n pow 4) /\
            ~(k pow 2 = &50 * m pow 4 + &2 * n pow 4) /\
            ~(k pow 2 = &10 * m pow 4 + &10 * n pow 4)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o ONCE_REWRITE_RULE[INT_COPRIME_SYM]) THEN
  ASM_SIMP_TAC[CONG5_INT_CASES] THEN
  ONCE_REWRITE_TAC[INT_ADD_SYM] THEN ASM_SIMP_TAC[CONG5_INT_CASES]);;

let CONG5_BAR_DESCENT = prove
 (`!x y u d. rational y /\ rational u /\ ~(x = &0) /\
             y pow 2 = x pow 3 + &100 * x /\
             (d = &2 \/ d = &10 \/ d = &50)
             ==> ~(x = d * u pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `~(d = &0) /\ rational d` STRIP_ASSUME_TAC THENL
    [ASM_REWRITE_TAC[RATIONAL_NUM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN SUBST_ALL_TAC THEN
   MP_TAC(MATCH_MP RATIONAL_COPRIME_FRAC (ASSUME `rational u`)) THEN
   REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
   MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
     is_eq(concl th) && lhs(concl th) = `u:real`)) THEN
   SUBGOAL_THEN `~(real_of_int m = &0) /\ ~(real_of_int n = &0)`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [DISCH_TAC THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
         can (find_term ((=) `real_of_int m`)) (concl th))) THEN
       ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_POW_ZERO; ARITH_EQ;
                       REAL_MUL_RZERO];
       ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]];
     ALL_TAC] THEN
   ABBREV_TAC `k = y * real_of_int n pow 3 / (d * real_of_int m)` THEN
   SUBGOAL_THEN
    `k pow 2 = d * real_of_int m pow 4 + (&100 / d) * real_of_int n pow 4`
   ASSUME_TAC THENL
    [EXPAND_TAC "k" THEN
     FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
       lhs(concl th) = `(y:real) pow 2`)) THEN
     MAP_EVERY UNDISCH_TAC
      [`~(d = &0)`; `~(real_of_int m = &0)`; `~(real_of_int n = &0)`] THEN
     CONV_TAC REAL_FIELD;
     ALL_TAC] THEN
   SUBGOAL_THEN `rational k` ASSUME_TAC THENL
    [EXPAND_TAC "k" THEN
     REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RATIONAL_MUL ORELSE
            MATCH_MP_TAC RATIONAL_DIV ORELSE MATCH_MP_TAC RATIONAL_POW) THEN
     ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
     ALL_TAC] THEN
   FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
     is_eq(concl th) && lhs(concl th) = `d:real`)) THEN
   RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV REAL_RAT_DIV_CONV)) THEN
   SUBGOAL_THEN `integer k` MP_TAC THENL
    [MATCH_MP_TAC RATIONAL_SQUARE_INTEGER THEN ASM_REWRITE_TAC[] THEN
     REPEAT(MATCH_MP_TAC INTEGER_ADD ORELSE MATCH_MP_TAC INTEGER_MUL ORELSE
            MATCH_MP_TAC INTEGER_POW ORELSE CONJ_TAC) THEN
     REWRITE_TAC[INTEGER_REAL_OF_INT; INTEGER_CLOSED];
     DISCH_THEN(MP_TAC o MATCH_MP REAL_OF_INT_OF_REAL)] THEN
   DISCH_TAC THEN
   MP_TAC(SPECL [`m:int`; `n:int`; `int_of_real k`]
     CONG5_INT_NO_SOLUTIONS) THEN
   ASM_REWRITE_TAC[int_eq; int_pow_th; int_add_th; int_mul_th;
                   int_of_num_th]));;

let CONG5_INT_DIVIDES_NEG25 = prove
 (`!d:int. d divides --(&25) /\ ~(d = &0)
           ==> d = &1 \/ d = --(&1) \/ d = &5 \/ d = --(&5) \/
               d = &25 \/ d = --(&25)`,
  REWRITE_TAC[INT_DIVIDES_RNEG] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `25`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `n = 1 \/ n = 5 \/ n = 25` MP_TAC THENL
   [UNDISCH_TAC `n divides 25` THEN UNDISCH_TAC `n <= 25` THEN
    SPEC_TAC(`n:num`,`n:num`) THEN
    REWRITE_TAC[ARITH_RULE `(n:num) <= 25 <=> n < 26`] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC]);;

let CONG5_INT_DIVIDES_100 = prove
 (`!d:int. d divides &100 /\ &0 < d
           ==> d = &1 \/ d = &2 \/ d = &4 \/ d = &5 \/ d = &10 \/
               d = &20 \/ d = &25 \/ d = &50 \/ d = &100`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `100`] FLT4_INT_DIVISOR_ABS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `d:int = &n` SUBST1_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_EQ] THEN
  UNDISCH_TAC `n divides 100` THEN UNDISCH_TAC `n <= 100` THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  REWRITE_TAC[ARITH_RULE `(n:num) <= 100 <=> n < 101`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CONG5_CURVE_CLAUSES = prove
 (`(!x y. ec_curve(rational_field,&0,&0,&0,--(&25),&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 - &25 * x) /\
   (!x y. ec_curve(rational_field,&0,&0,&0,&100,&0) (SOME(x,y)) <=>
          rational x /\ rational y /\ y pow 2 = x pow 3 + &100 * x)`,
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT STRIP_TAC THEN
  REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Torsion by reduction mod 3, where y^2 = x^3 + 2x has 4 points.            *)
(* ------------------------------------------------------------------------- *)

let CONG5_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&0,&0,--(&25),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&0,&0,--(&25),&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&5,&0), SOME(--(&5),&0)}`,
  SUBGOAL_THEN `prime 3` ASSUME_TAC THENL
   [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `rat_pint 3 (&0) /\ rat_pint 3 (--(&25)) /\
    ~rat_pmult 3 1 (ec_disc(rational_field,&0,&0,&0,--(&25),&0))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] THEN
    REWRITE_TAC[EC_DISC_ISOG2_FORM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`3`; `&1000000:int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; GSYM num_divides] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_TORSION_FROM_REDUCTION THEN EXISTS_TAC `3` THEN
  MP_TAC(SPECL [`3`; `&0`; `--(&25)`; `&0`] EC_REDUCE_CURVE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rat_reduce 3 (&0) = &0 /\ rat_reduce 3 (--(&25)) = &2`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RAT_REDUCE_0] THEN
    SUBGOAL_THEN `--(&25) = real_of_int(--(&25))` SUBST1_TAC THENL
     [REWRITE_TAC[int_neg_th; int_of_num_th]; ALL_TAC] THEN
    ASM_SIMP_TAC[RAT_REDUCE_INT] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular;
               EC_CURVE_X3_MINUS_X_MOD3] THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0:int,&0:int), SOME(&1,&0), SOME(&2,&0)} = 4 /\
    FINITE {NONE, SOME(&0:real,&0:real), SOME(&5,&0), SOME(--(&5),&0)} /\
    CARD {NONE, SOME(&0:real,&0:real), SOME(&5,&0), SOME(--(&5),&0)} = 4`
  (fun th -> REWRITE_TAC[th; LE_REFL]) THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_RATIONAL_GROUP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    STRIP_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
    [REWRITE_TAC[CONG5_CURVE_CLAUSES; ec_curve; RATIONAL_NUM;
                 RATIONAL_NEG_EQ] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV;
     DISCH_TAC THEN EXISTS_TAC `2` THEN
     ASM_SIMP_TAC[ARITH_EQ; GROUP_POW_2; IN] THEN
     REWRITE_TAC[EC_ADD_EQ_NONE; ec_add; RATIONAL_FIELD_CLAUSES] THEN
     CONV_TAC REAL_RAT_REDUCE_CONV]));;

(* ------------------------------------------------------------------------- *)
(* n = 5: t0 = 2-torsion, s0 = {O, (5,25)} on y^2 = x^3 + 100x.              *)
(* ------------------------------------------------------------------------- *)

let CONG5_HALVING = prove
 (`?S. FINITE S /\ CARD S <= 8 /\
       (!s. s IN S ==> ec_curve(rational_field,&0,&0,&0,--(&25),&0) s) /\
       !P. ec_curve(rational_field,&0,&0,&0,--(&25),&0) P
           ==> ?s Q. s IN S /\
                     ec_curve(rational_field,&0,&0,&0,--(&25),&0) Q /\
                     P = ec_add(rational_field,&0,&0,&0,--(&25),&0) s
                          (ec_add(rational_field,&0,&0,&0,--(&25),&0) Q Q)`,
  MP_TAC(SPECL [`&0:int`; `--(&25):int`;
                `{NONE, SOME(&0:real,&0:real), SOME(&5,&0), SOME(--(&5),&0)}`;
                `{NONE, SOME(&5:real,&25:real)}`] EC_ISOG2_HALVING) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[REAL_ARITH `--(&2 * &0) = &0`;
              REAL_ARITH `&0 pow 2 - &4 * --(&25) = &100`] THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0:real,&0:real), SOME(&5,&0), SOME(--(&5),&0)} *
    CARD {NONE, SOME(&5:real,&25:real)} = 8`
  SUBST1_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN MATCH_MP_TAC] THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONG5_CURVE_CLAUSES; CONJUNCT1 ec_curve; CONJUNCT1 ec_add;
                EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES; RATIONAL_NUM;
                RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CONG5_INT_DIVIDES_NEG25) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THENL
     [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&5`];
      MAP_EVERY EXISTS_TAC [`SOME(&5:real,&0:real)`; `&5`];
      MAP_EVERY EXISTS_TAC [`SOME(--(&5):real,&0:real)`; `&5`];
      MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&5`];
      MAP_EVERY EXISTS_TAC [`SOME(&0:real,&0:real)`; `&25`]] THEN
    REWRITE_TAC[ec_isog2_alpha; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                int_neg_th; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONG5_CURVE_CLAUSES; CONJUNCT1 ec_curve; RATIONAL_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_isog2_alpha;
              RATIONAL_FIELD_CLAUSES] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&1`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `&10`] THEN
    REWRITE_TAC[RATIONAL_NUM; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&0:int`; `&100:int`; `SOME(x:real,y:real)`]
    RATIONAL_ISOG2_ALPHA_CLASSES) THEN
  ASM_REWRITE_TAC[int_of_num_th; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d:int`; `w:real`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONG5_CURVE_CLAUSES]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x`; `x pow 2 + &100`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `y:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `x:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < d` ASSUME_TAC THENL
   [REWRITE_TAC[int_lt; int_of_num_th; GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`x:real`; `--(real_of_int d)`] REAL_LT_MUL) THEN
    MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN
    SUBGOAL_THEN `~(real_of_int d = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `d:int` CONG5_INT_DIVIDES_100) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[int_of_num_th]) THENL
   [MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w:real`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &2`; `&2`] CONG5_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &2`];
    MAP_EVERY EXISTS_TAC [`SOME(&5:real,&25:real)`; `w:real`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &10`; `&10`] CONG5_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`SOME(&5:real,&25:real)`; `w / &2`];
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &5`];
    MP_TAC(SPECL [`x:real`; `y:real`; `w / &50`; `&50`] CONG5_BAR_DESCENT);
    MAP_EVERY EXISTS_TAC [`NONE:(real#real)option`; `w / &10`]] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; ec_isog2_alpha; RATIONAL_FIELD_CLAUSES] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  TRY(MATCH_MP_TAC(TAUT `p ==> ~p ==> q`)) THEN
  FIRST_X_ASSUM(MP_TAC o check ((=) `(w:real) pow 2` o rand o concl)) THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* y^2 = x^3 - 25x has rank exactly 1, and E(Q) = Z/2 x Z/2 x Z.             *)
(* ------------------------------------------------------------------------- *)

let CONG5_GROUP = prove
 (`abelian_group(ec_group(rational_field,&0,&0,&0,--(&25),&0)) /\
   group_carrier(ec_group(rational_field,&0,&0,&0,--(&25),&0)) =
   ec_curve(rational_field,&0,&0,&0,--(&25),&0) /\
   group_id(ec_group(rational_field,&0,&0,&0,--(&25),&0)) = NONE /\
   group_mul(ec_group(rational_field,&0,&0,&0,--(&25),&0)) =
   ec_add(rational_field,&0,&0,&0,--(&25),&0)`,
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_RATIONAL_GROUP) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[]);;

let CONG5_TWO_TORSION = prove
 (`!x. x IN {NONE, SOME(&0,&0), SOME(&5,&0), SOME(--(&5),&0)}
       ==> ec_curve(rational_field,&0,&0,&0,--(&25),&0) x /\
           ec_add(rational_field,&0,&0,&0,--(&25),&0) x x = NONE`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_curve; CONJUNCT1 ec_add; EC_ADD_EQ_NONE;
              RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD;
              RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let CONG5_POINT = prove
 (`ec_curve(rational_field,&0,&0,&0,--(&25),&0) (SOME(--(&4),&6)) /\
   !n. ~(n = 0)
       ==> ~(group_pow (ec_group(rational_field,&0,&0,&0,--(&25),&0))
                       (SOME(--(&4),&6)) n = NONE)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_curve; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
                IN_RATIONAL_FIELD; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `SOME(--(&4),&6) IN {NONE, SOME(&0,&0), SOME(&5,&0), SOME(--(&5),&0)}`
    MP_TAC THENL
     [REWRITE_TAC[GSYM CONG5_TORSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                  PAIR_EQ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV]]);;

let CONG5_NO_INDEPENDENT_PAIR = prove
 (`!P. ~group_independent
         (ec_group(rational_field,&0,&0,&0,--(&25),&0)) P 2`,
  STRIP_ASSUME_TAC CONG5_GROUP THEN
  X_CHOOSE_THEN `S:(real#real)option->bool` STRIP_ASSUME_TAC CONG5_HALVING THEN
  MATCH_MP_TAC EC_NO_INDEPENDENT_PAIR THEN
  MAP_EVERY EXISTS_TAC
   [`S:(real#real)option->bool`;
    `{NONE, SOME(&0,&0), SOME(&5,&0), SOME(--(&5),&0)}:
     (real#real)option->bool`] THEN
  ASM_REWRITE_TAC[CONG5_TWO_TORSION] THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0:real,&0:real), SOME(&5,&0), SOME(--(&5),&0)} = 4`
  SUBST1_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:(real#real)option` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:(real#real)option) IN
    {NONE, SOME(&0,&0), SOME(&5,&0), SOME(--(&5),&0)}`
  (fun th -> SIMP_TAC[MATCH_MP CONG5_TWO_TORSION th]) THEN
  REWRITE_TAC[GSYM CONG5_TORSION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `4` THEN REWRITE_TAC[ARITH_EQ] THEN
  SUBGOAL_THEN `(x:(real#real)option) IN
                group_carrier(ec_group(rational_field,&0,&0,&0,--(&25),&0))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `4 = 2 + 2`] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_2]);;

let EC_RANK_CONGRUENT_5 = prove
 (`group_rank(ec_group(rational_field,&0,&0,&0,--(&25),&0)) = 1`,
  MATCH_MP_TAC GROUP_RANK_EQ_1 THEN
  REWRITE_TAC[CONG5_NO_INDEPENDENT_PAIR] THEN
  EXISTS_TAC `SOME(--(&4),&6):(real#real)option` THEN
  REWRITE_TAC[CONG5_GROUP; CONG5_POINT; IN]);;

let CONG5_T3 = prove
 (`ec_add(rational_field,&0,&0,&0,--(&25),&0) (SOME(&0,&0)) (SOME(&5,&0)) =
   SOME(--(&5),&0)`,
  SIMP_TAC[EC_ADD_RATIONAL_A2A4; RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

let CONG5_KERNEL = prove
 (`!g n s.
        ec_curve(rational_field,&0,&0,&0,--(&25),&0) g /\
        ~(ec_canheight(rational_field,&0,&0,&0,--(&25),&0) g = &0) /\
        s IN {NONE, SOME(&0,&0), SOME(&5,&0), SOME(--(&5),&0)} /\
        ec_add(rational_field,&0,&0,&0,--(&25),&0)
         (group_zpow (ec_group(rational_field,&0,&0,&0,--(&25),&0)) g n) s =
        NONE
        ==> n = &0 /\ s = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_RATIONAL_GROUP) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CONG5_TWO_TORSION) THEN
  SUBGOAL_THEN
   `rational(&0) /\ rational(--(&25)) /\
    ~(ec_disc(rational_field,&0,&0,&0,--(&25),&0) = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow (ec_group(rational_field,&0,&0,&0,--(&25),&0)) g n =
    group_inv (ec_group(rational_field,&0,&0,&0,--(&25),&0)) s`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_RINV_UNIQUE THEN
    ASM_SIMP_TAC[GROUP_ZPOW; IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `n:int = &0` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `ec_canheight(rational_field,&0,&0,&0,--(&25),&0) s = &0`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_CANHEIGHT_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `ec_curve(rational_field,&0,&0,&0,--(&25),&0) s`)]) THEN
      EXISTS_TAC `2` THEN ASM_SIMP_TAC[GROUP_POW_2; IN; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_CANHEIGHT_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:(real#real)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_CANHEIGHT_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:(real#real)option`; `n:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; ARITH_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    MESON_TAC[int_of_num_th;
              REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ec_add(rational_field,&0,&0,&0,--(&25),&0)
     (group_zpow (ec_group(rational_field,&0,&0,&0,--(&25),&0)) g (&0)) s =
    NONE` THEN
  REWRITE_TAC[GROUP_ZPOW_0] THEN ASM_REWRITE_TAC[CONJUNCT1 ec_add]);;

let CONG5_STRUCTURE = prove
 (`ec_group(rational_field,&0,&0,&0,--(&25),&0) isomorphic_group
   prod_group (prod_group (integer_mod_group 2) (integer_mod_group 2))
              integer_group`,
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_RATIONAL_GROUP) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_RANK_1_GENERATOR) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM;
              CONG5_NO_INDEPENDENT_PAIR] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ANTS_TAC THENL
   [EXISTS_TAC `SOME(--(&4),&6):(real#real)option` THEN
    REWRITE_TAC[CONG5_POINT] THEN
    MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_CANHEIGHT_EQ_0) THEN
    REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o SPEC `SOME(--(&4),&6):(real#real)option`) THEN
    REWRITE_TAC[CONG5_POINT] THEN DISCH_THEN SUBST1_TAC THEN
    MESON_TAC[CONG5_POINT];
    DISCH_THEN(X_CHOOSE_THEN `g:(real#real)option` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC `SOME(&0:real,&0:real)` CONG5_TWO_TORSION) THEN
  MP_TAC(SPEC `SOME(&5:real,&0:real)` CONG5_TWO_TORSION) THEN
  REWRITE_TAC[IN_INSERT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,--(&25),&0)`;
                 `g:(real#real)option`; `SOME(&0:real,&0:real)`;
                 `SOME(&5:real,&0:real)`]
         ISOMORPHIC_GROUP_KLEIN_TIMES_INTEGER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:(real#real)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:(real#real)option` o check
   (fun th -> is_forall(concl th) &&
              can (find_term ((=) `g:(real#real)option`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` (X_CHOOSE_THEN `t:(real#real)option`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `n:int` THEN
  SUBGOAL_THEN
   `(t:(real#real)option) IN
    {NONE, SOME(&0,&0), SOME(&5,&0), SOME(--(&5),&0)}`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CONG5_TORSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&25)`; `&0`] EC_CANHEIGHT_EQ_0) THEN
    REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ; EC_DISC_ISOG2_FORM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o SPEC `t:(real#real)option`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&0:int`; `&0:int`];
    MAP_EVERY EXISTS_TAC [`&1:int`; `&0:int`];
    MAP_EVERY EXISTS_TAC [`&0:int`; `&1:int`];
    MAP_EVERY EXISTS_TAC [`&1:int`; `&1:int`]] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_POW; GROUP_POW_1; IN;
               CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add); CONG5_T3];
    MAP_EVERY X_GEN_TAC [`n:int`; `a:int`; `b:int`] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,--(&25),&0)`;
                 `SOME(&0:real,&0:real)`; `a:int`] GROUP_ZPOW_REM_2) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,&0,&0,--(&25),&0)`;
                 `SOME(&5:real,&0:real)`; `b:int`] GROUP_ZPOW_REM_2) THEN
  ASM_REWRITE_TAC[IN] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  SUBGOAL_THEN `(a rem &2 = &0 \/ a rem &2 = &1) /\
                (b rem &2 = &0 \/ b rem &2 = &1)` MP_TAC THENL
   [MP_TAC(SPECL [`a:int`; `&2:int`] INT_DIVISION) THEN
    MP_TAC(SPECL [`b:int`; `&2:int`] INT_DIVISION) THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REDUCE_CONV) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`a rem &2`,`r:int`) THEN SPEC_TAC(`b rem &2`,`q:int`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST1_TAC)) THEN
  ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_ZPOW_POW; GROUP_POW_1; IN;
               CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add); CONG5_T3] THEN
  CONV_TAC INT_REDUCE_CONV THENL
     [DISCH_TAC THEN
       MP_TAC(SPECL [`g:(real#real)option`; `n:int`;
                     `NONE:(real#real)option`] CONG5_KERNEL) THEN
       ASM_REWRITE_TAC[IN_INSERT; CONJUNCT1(CONJUNCT2 ec_add)] THEN SIMP_TAC[];
      W(fun (asl,w) ->
         let s0 = rand(lhand(dest_neg w)) in
         DISCH_TAC THEN
         MP_TAC(SPECL [`g:(real#real)option`; `n:int`; s0] CONG5_KERNEL) THEN
         ASM_REWRITE_TAC[IN_INSERT; option_DISTINCT; NOT_IN_EMPTY]);
      W(fun (asl,w) ->
         let s0 = rand(lhand(dest_neg w)) in
         DISCH_TAC THEN
         MP_TAC(SPECL [`g:(real#real)option`; `n:int`; s0] CONG5_KERNEL) THEN
         ASM_REWRITE_TAC[IN_INSERT; option_DISTINCT; NOT_IN_EMPTY]);
      W(fun (asl,w) ->
         let s0 = rand(lhand(dest_neg w)) in
         DISCH_TAC THEN
         MP_TAC(SPECL [`g:(real#real)option`; `n:int`; s0] CONG5_KERNEL) THEN
         ASM_REWRITE_TAC[IN_INSERT; option_DISTINCT; NOT_IN_EMPTY])]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecrank_iface;;
type_invention_error := ellport_ecrank_tie;;
