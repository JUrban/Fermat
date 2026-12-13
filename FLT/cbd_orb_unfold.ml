(* ========================================================================= *)
(* Langlands-Tunnell at 3, the global elliptic comparison: the two geometric *)
(* sides unfolded over fundamental domains.                                  *)
(*                                                                           *)
(* ORB_SLAB_DOMAIN_SUBGROUP   every subgroup of GL2(k) has a fundamental     *)
(*    domain in the slab of GL2 of the adeles of a number field k.           *)
(* ORB_UNFOLD_LOWER_OPEN   for an open subgroup v of the ideles of k: the    *)
(*    elliptic side for the character chi cut off to (principal ideles) v    *)
(*    is the unordered sum, over representatives r of the elliptic elements  *)
(*    modulo conjugation and the scalars of v, of e(r) times the integral    *)
(*    over a fundamental domain of the centralizer of r in the slab of       *)
(*    x -> INT over v of chi(z) f(x^-1 r z x) dz; e(r) = 1/2 if r has trace  *)
(*    0 and -1 is a scalar of v, and 1 otherwise.                            *)
(* ORB_UNFOLD_LOWER   the same for v = all ideles.                           *)
(* ORB_UNFOLD_UPPER   for a cyclic extension l/k with generator sg: the      *)
(*    twisted elliptic side is the sum, over representatives r of the        *)
(*    elements with elliptic norm class modulo d -> a x^-1 d sg(x), of e(r)  *)
(*    times the integral over a fundamental domain of (scalars of l) times   *)
(*    (twisted centralizer of r) of x -> INT chi(z) ph(x^-1 r sg(z x)) dz;   *)
(*    e(r) = 1/2 exactly if y r sg(y)^-1 = b r for some y and b of norm -1.  *)
(*                                                                           *)
(* Method. One theorem, ORBU_UNFOLD_GENERAL, for a number field k, a set e0  *)
(* of rational matrices stable under the scalars and under a twisted         *)
(* conjugation, a continuous homomorphism sgm of GL2 of the adeles with its  *)
(* maps of the ideles and of the rational points, and an open subgroup v of  *)
(* the ideles; both sides are instances. Its proof unfolds twice with        *)
(* FUNDAMENTAL_DOMAIN_UNFOLD:                                                *)
(*  - the centre (ORBU_CENTRE_STEP, by FUNDAMENTAL_DOMAIN_UNFOLD_FREE_       *)
(*    CUTOFF): the principal ideles act freely on the adelic images of e0;   *)
(*    the integral over a fundamental domain omega of the kernel with the    *)
(*    cut-off character is the sum over representatives modulo the scalars   *)
(*    of v of the integrals over v;                                          *)
(*  - GL2 (ORBU_UNFOLD_CLASSES, by FUNDAMENTAL_DOMAIN_UNFOLD_COSETS): the    *)
(*    index set is the set of pairs (r, coset of the given group hs r), so   *)
(*    that the stabilizers are the groups hs r themselves; the weight e(r)   *)
(*    comes from regrouping the sum (ORBU_WEIGHTED_FIBRE_USUM): a class is   *)
(*    met once, or twice when hs r has index 2 in its stabilizer.            *)
(* The functions x -> INT chi(z) f(x^-1 m sgm(z x)) dz are measurable by     *)
(* Tonelli (MEASURE_MEASURABLE_SECTION_INTEGRAL) from joint continuity; the  *)
(* dominating function is the kernel of the norms, integrable by ORB_ELL_    *)
(* INTEGRABLE and ORB_ELL_INTEGRABLE_ABOVE. The stabilizers                  *)
(* are ORB_STABILIZER_ELLIPTIC, ORB_STABILIZER_TWISTED, ORB_STABILIZER_      *)
(* TWISTED_NORM_ONE, with Hilbert 90 (FLT/twistednorm.ml) for                *)
(* the index 2 above; the twisted elliptic set is treated with ORB_NORM_     *)
(* CLASS_MAP_EQ, SIGMA_NORM_POW_SCALAR and ORB_NORM_REP_SIGMA_CONJ.          *)
(*                                                                           *)
(* Parts: 1 general lemmas; 2 the unfolding modulo classes, abstractly; 3    *)
(* the adelic setting and the general theorem; 4 the lower side; 5 the upper *)
(* side. The file uses theorems of FLT/fundomain_unfold.ml and               *)
(* FLT/cbd_orb_normclass.ml. Loading: the needs lines below (the closure of  *)
(* FLT/cbd_defs.ml first); the file pins the numeral priorities after them   *)
(* and restores the interface at its end.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 60 of the 62 theorems of this file are kept.  *)

let cbd_orb_unfold_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
(* FUNDAMENTAL_DOMAIN_UNFOLD, USUMMABLE_EQ.                                  *)
type_invention_error := false;;
needs "FLT/fundomain_unfold.ml";;
(* ORB_ELL_INTEGRABLE, ORB_ELL_INTEGRABLE_ABOVE and two general lemmas.      *)
type_invention_error := false;;
needs "FLT/cbd_orb_integrable.ml";;
(* ORB_STABILIZER_ELLIPTIC, ORB_STABILIZER_TWISTED,                          *)
(* ORB_STABILIZER_TWISTED_NORM_ONE, SIGMA_NORM_POW_SCALAR,                   *)
(* ORB_NORM_REP_SIGMA_CONJ, ORB_NORM_CLASS_MAP_EQ.                           *)
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
type_invention_error := true;;

let cbd_orb_unfold_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The types of the adeles of k:A ring and of l:B ring (abbreviations for    *)
(* the parser only; the theorems print with the full types).                 *)

new_type_abbrev("orbu_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("orbu_adele_b",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

(* A tactic that assumes the conjuncts of the antecedent of the goal as they *)
(* stand (an existential conjunct stays existential).                        *)

let (ORBU_CONJ_ASSUME_TAC:tactic) =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* The assumption labelled s at the terms tms: its hypotheses are proved     *)
(* from the assumptions, its conclusion is given to ttac. (An instance of an *)
(* assumption that is put in front of the goal must not meet ASM_REWRITE_TAC *)
(* or ASM_SIMP_TAC: they rewrite it to T.)                                   *)

let ORBU_USE_THEN (s:string) (tms:term list) (ttac:thm_tactic) : tactic =
  USE_THEN s (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN NO_TAC; DISCH_THEN ttac];;

(* The same when the hypotheses are assumptions as they stand (the           *)
(* simplifier is slow with many assumptions).                                *)

let ORBU_USE_ASM_THEN (s:string) (tms:term list) (ttac:thm_tactic) : tactic =
  USE_THEN s (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ttac];;

(* The conjuncts of a theorem, or of the antecedent of the goal, as          *)
(* labelled assumptions.                                                     *)

let ORBU_LABELS_TAC (names:string list) : thm_tactic =
  fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t) (zip names (CONJUNCTS th));;

let ORBU_LABEL_CONJ_TAC (names:string list) : tactic =
  DISCH_THEN(ORBU_LABELS_TAC names);;

(* The clauses of GENERAL_LINEAR_GROUP and UNIT_GROUP for the operations.    *)

let ORBU_GL_ID = CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP);;
let ORBU_GL_INV = CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));;
let ORBU_GL_MUL = CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));;
let ORBU_UG_ID = CONJUNCT1(CONJUNCT2 UNIT_GROUP);;
let ORBU_UG_MUL = CONJUNCT2(CONJUNCT2(CONJUNCT2 UNIT_GROUP));;

(* The action of the statements, (\a x. ring_matrix_mul r a x), is the       *)
(* group multiplication. (REWRITE_TAC[ETA_AX] must not meet the term @m.     *)
(* haar_measure .. m of the statements: it would contract it.)               *)

let ORBU_GL_MUL_ETA = prove
 (`(!r:A ring. (\a (x:A^N^N). ring_matrix_mul r a x) =
               group_mul (general_linear_group r)) /\
   (!r:A ring. (\a (x:A^N^N). group_mul (general_linear_group r) a x) =
               group_mul (general_linear_group r))`,
  REWRITE_TAC[ORBU_GL_MUL; ETA_AX]);;

(* ========================================================================= *)
(* PART 1. General lemmas (no notion of this proof).                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Unordered sums: partial sums of nonnegative terms are below the sum.      *)
(* ------------------------------------------------------------------------- *)

let USUMS_CX_PARTIAL_SUM_LE = prove
 (`!(s:A->bool) (f:A->real) l t.
        ((\x. Cx(f x)) family_sums l) s /\ (!x. x IN s ==> &0 <= f x) /\
        FINITE t /\ t SUBSET s
        ==> sum t f <= Re l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sum t (f:A->real) - Re l` o
    GEN_REWRITE_RULE I [family_sums]) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT; NOT_EXISTS_THM] THEN
  X_GEN_TAC `t0:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `t0 UNION t:A->bool`))) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION; VSUM_CX;
                  REAL_NOT_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (t0 UNION t) (f:A->real) - Re l` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `a - c <= b - c <=> a <= b`] THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION] THEN ASM SET_TAC[];
    REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(Re(Cx(sum (t0 UNION t) (f:A->real)) - l))` THEN
    REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
    REWRITE_TAC[RE_SUB; RE_CX] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A set of pairwise inequivalent elements extends to a system of            *)
(* representatives of an equivalence relation on a set.                      *)
(* ------------------------------------------------------------------------- *)

let EQUIVALENCE_REPRESENTATIVES_EXTEND = prove
 (`!(s:A->bool) (R:A->A->bool) t.
        (!x. x IN s ==> R x x) /\
        (!x y. x IN s /\ y IN s /\ R x y ==> R y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s /\ R x y /\ R y z ==> R x z) /\
        t SUBSET s /\
        (!x y. x IN t /\ y IN t /\ R x y ==> x = y)
        ==> ?u. t SUBSET u /\ u SUBSET s /\
                !x. x IN s ==> ?!y. y IN u /\ R x y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = \x:A. if ?y. y IN t /\ (R:A->A->bool) x y
              then @y. y IN t /\ R x y else @y. y IN s /\ R x y` THEN
  SUBGOAL_THEN `!x:A. x IN s ==> c x IN s /\ (R:A->A->bool) x (c x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN BETA_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN ASM_SMT_TAC[];
      CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x':A. x IN s /\ x' IN s /\ (R:A->A->bool) x x' ==> c x = (c x':A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\y:A. y IN t /\ (R:A->A->bool) x y) = (\y. y IN t /\ R x' y) /\
      (\y:A. y IN s /\ (R:A->A->bool) x y) = (\y. y IN s /\ R x' y)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "c" THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN t ==> c x = x` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN BETA_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_abs o lhand o concl)) THEN
  EXISTS_TAC `IMAGE (c:A->A) s` THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(c:A->A) x` THEN REWRITE_TAC[IN_IMAGE] THEN
      ASM_MESON_TAC[];
      SUBGOAL_THEN
       `!y:A. y IN IMAGE (c:A->A) s /\ (R:A->A->bool) x y ==> y = c x`
       (fun th -> MESON_TAC[th]) THEN
      REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x':A` THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(R:A->A->bool) x' x` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Left cosets of a subgroup: the relation "x^-1 y in h" and countably many  *)
(* representatives.                                                          *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_LEFT_COSET_RELATION = prove
 (`!(G:A group) h a b z.
        h subgroup_of G /\ a IN group_carrier G /\ b IN group_carrier G /\
        z IN group_carrier G
        ==> group_mul G (group_inv G a) a IN h /\
            (group_mul G (group_inv G a) b IN h /\
             group_mul G (group_inv G b) z IN h
             ==> group_mul G (group_inv G a) z IN h) /\
            (group_mul G (group_inv G a) z IN h /\
             group_mul G (group_inv G b) z IN h
             ==> group_mul G (group_inv G a) b IN h) /\
            (group_mul G (group_inv G a) b IN h
             ==> group_mul G (group_inv G b) a IN h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_LINV] THEN ASM_MESON_TAC[IN_SUBGROUP_ID];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G a) z:A =
      group_mul G (group_mul G (group_inv G a) b)
                  (group_mul G (group_inv G b) z)`
    SUBST1_TAC THENL [GROUP_TAC; ASM_MESON_TAC[IN_SUBGROUP_MUL]];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G a) b:A =
      group_mul G (group_mul G (group_inv G a) z)
                  (group_inv G (group_mul G (group_inv G b) z))`
    SUBST1_TAC THENL
     [GROUP_TAC; ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G b) a:A =
      group_inv G (group_mul G (group_inv G a) b)`
    SUBST1_TAC THENL [GROUP_TAC; ASM_MESON_TAC[IN_SUBGROUP_INV]]]);;

let COUNTABLE_LEFT_COSET_REPRESENTATIVES = prove
 (`!(G:A group) h1 h2.
        h1 subgroup_of G /\ h2 subgroup_of G /\ h2 SUBSET h1 /\ COUNTABLE h1
        ==> ?(k:num->bool) (r:num->A).
               (!i. i IN k ==> r i IN h1) /\
               (!z. z IN h1
                    ==> ?!i. i IN k /\
                             group_mul G (group_inv G (r i)) z IN h2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(h1:A->bool = {})` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ID; NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPEC `h1:A->bool` COUNTABLE_AS_IMAGE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:num->A`) THEN
  SUBGOAL_THEN
   `(!i:num. (f:num->A) i IN h1) /\ (!z. z IN h1 ==> ?n. z = f n)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN `h1 = IMAGE (f:num->A) (:num)` (K ALL_TAC) THEN
  SUBGOAL_THEN `!z:A. z IN h1 ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. (f:num->A) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `{i:num | !j. j < i
                 ==> ~(group_mul G (group_inv G ((f:num->A) j)) (f i)
                       IN h2)}` THEN
  EXISTS_TAC `f:num->A` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?n:num. group_mul G (group_inv G ((f:num->A) n)) z IN h2`
  MP_TAC THENL
   [SUBGOAL_THEN `?n:num. z = (f:num->A) n` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[GROUP_MUL_LINV] THEN
    ASM_MESON_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `!m. m < i
          ==> ~(group_mul G (group_inv G ((f:num->A) m)) z IN h2)` THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `h2:A->bool`; `(f:num->A) j`;
                   `(f:num->A) i`; `z:A`] SUBGROUP_LEFT_COSET_RELATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`i1:num`; `i2:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE
     `~((i1:num) < i2) /\ ~(i2 < i1) ==> i1 = i2`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC
       `!j. j < i2
            ==> ~(group_mul G (group_inv G ((f:num->A) j)) (f i2) IN h2)` THEN
      DISCH_THEN(MP_TAC o SPEC `i1:num`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `h2:A->bool`; `(f:num->A) i1`;
                     `(f:num->A) i2`; `z:A`] SUBGROUP_LEFT_COSET_RELATION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN ASM_SIMP_TAC[];
      UNDISCH_TAC
       `!j. j < i1
            ==> ~(group_mul G (group_inv G ((f:num->A) j)) (f i1) IN h2)` THEN
      DISCH_THEN(MP_TAC o SPEC `i2:num`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `h2:A->bool`; `(f:num->A) i2`;
                     `(f:num->A) i1`; `z:A`] SUBGROUP_LEFT_COSET_RELATION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Fundamental domains: a subgroup of a countable group with a fundamental   *)
(* domain has one (the union of translates                                   *)
(* FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL of FLT/fundomain.ml, with the          *)
(* representatives above).                                                   *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_SUBGROUP_EXISTS = prove
 (`!(G:B group) (act:B->A->A) (m:A measure_space) h1 h2 d.
        group_action G (measure_carrier m) act /\
        (!z. z IN group_carrier G
             ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
        h1 subgroup_of G /\ h2 subgroup_of G /\ h2 SUBSET h1 /\
        COUNTABLE h1 /\ fundamental_domain h1 act m d
        ==> ?d'. fundamental_domain h2 act m d'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `h1:B->bool`; `h2:B->bool`]
    COUNTABLE_LEFT_COSET_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num->bool`
    (X_CHOOSE_THEN `r:num->B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `UNIONS {IMAGE ((act:B->A->A) (group_inv G ((r:num->B) i))) d |
            i IN k}` THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL THEN
  EXISTS_TAC `h1:B->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restricted measures.                                                      *)
(* ------------------------------------------------------------------------- *)

let RESTRICT_MEASURE_CARRIER = prove
 (`!m:A measure_space. restrict_measure m (measure_carrier m) = m`,
  GEN_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  SIMP_TAC[RESTRICT_MEASURE; MEASURE_SETS_CARRIER] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[MEASURE_SETS_SUBSET_CARRIER];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[MEASURE_FINITE_SUBSET_CARRIER];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:A->bool` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC MEASURE_VALUE_NOT_FINITE THEN
    ASM_MESON_TAC[MEASURE_FINITE_SUBSET_CARRIER]]);;

(* A measurable set stable under a subgroup of a group with a left invariant *)
(* measure: the subgroup acts on the restricted measure space and preserves  *)
(* it (after the proof of FUNDAMENTAL_DOMAIN_TRANSLATE_INTEGRAL,             *)
(* FLT/spectralcuspintegral.ml).                                             *)

let LEFT_INVARIANT_RESTRICT_GROUP_ACTION = prove
 (`!(G:A group) (m:A measure_space) gam s.
        left_invariant_measure G m /\ gam subgroup_of G /\
        s IN measure_sets m /\
        (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
        ==> group_action (subgroup_generated G gam)
              (measure_carrier(restrict_measure m s)) (group_mul G) /\
            (!z. z IN group_carrier(subgroup_generated G gam)
                 ==> pushforward_measure (group_mul G z)
                       (measure_carrier(restrict_measure m s))
                       (restrict_measure m s) =
                     restrict_measure m s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier G
        ==> pushforward_measure (group_mul G a) (group_carrier G) m =
            (m:A measure_space)`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gam SUBSET group_carrier(G:A group) /\
    (!z. z IN gam ==> group_inv G z IN gam)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN gam ==> (z:A) IN group_carrier G) /\
    (!x. x IN s ==> (x:A) IN group_carrier G)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_action] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                   `group_mul G (z:A)`; `s:A->bool`]
      PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `x = group_mul G (group_inv G z) (group_mul G z (x:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                   GROUP_INV];
      ASM_MESON_TAC[]]]);;

(* Finite sums of norms of measurable functions are measurable.              *)

let MEASURE_MEASURABLE_SUM_NORM = prove
 (`!(m:A measure_space) (f:K->A->real^N) t.
        FINITE t /\ (!i. i IN t ==> measure_measurable m (f i))
        ==> measure_measurable m (lift o (\x. sum t (\i. norm(f i x))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lift o (\x:A. sum t (\i:K. norm((f:K->A->real^N) i x))) =
    (\x. vsum t (\i. ((lift o norm) o f i) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_SUM] THEN GEN_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[o_THM];
    MATCH_MP_TAC MEASURE_MEASURABLE_VSUM THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_SIMP_TAC[CONTINUOUS_AT_LIFT_NORM]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding over a fundamental domain (FUNDAMENTAL_DOMAIN_UNFOLD) for a     *)
(* FREE action on the index set: the stabilizers are trivial and the whole   *)
(* space is a fundamental domain of each of them.                            *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_UNFOLD_FREE = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (fd:A->bool) (xs:C->bool) (act2:B->C->C) (rs:C->bool)
    (fx:C->A->complex).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     COUNTABLE xs /\ group_action (subgroup_generated grp gam) xs act2 /\
     (!z c. z IN gam /\ c IN xs /\ act2 z c = c ==> z = group_id grp) /\
     (!z c x. z IN gam /\ c IN xs /\ x IN measure_carrier m
              ==> fx (act2 z c) (act z x) = fx c x) /\
     (!c. c IN xs ==> measure_measurable m (fx c)) /\
     (?b. !t. FINITE t /\ t SUBSET xs
              ==> measure_real_integrable (restrict_measure m fd)
                    (\x. sum t (\c. norm(fx c x))) /\
                  measure_real_integral (restrict_measure m fd)
                    (\x. sum t (\c. norm(fx c x))) <= b) /\
     rs SUBSET xs /\
     (!c. c IN xs ==> ?!r. r IN rs /\ ?z. z IN gam /\ c = act2 z r)
     ==> (!r. r IN rs ==> measure_integrable m (fx r)) /\
         family_summable rs (\r. measure_integral m (fx r)) /\
         measure_integrable (restrict_measure m fd)
           (\x. family_sum xs (\c. fx c x)) /\
         measure_integral (restrict_measure m fd)
           (\x. family_sum xs (\c. fx c x)) =
         family_sum rs (\r. measure_integral m (fx r))`,
  REPEAT GEN_TAC THEN ORBU_CONJ_ASSUME_TAC THEN
  MP_TAC(ISPECL
   [`grp:B group`; `act:B->A->A`; `m:A measure_space`; `gam:B->bool`;
    `fd:A->bool`; `xs:C->bool`; `act2:B->C->C`; `rs:C->bool`;
    `(\r. measure_carrier m):C->A->bool`; `fx:C->A->complex`]
   FUNDAMENTAL_DOMAIN_UNFOLD) THEN
  REWRITE_TAC[RESTRICT_MEASURE_CARRIER] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN gam /\ (act2:B->C->C) z r = r} = {group_id (grp:B group)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `z:B` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      UNDISCH_TAC
       `!z c. z IN gam /\ c IN xs /\ (act2:B->C->C) z c = c
              ==> z = group_id (grp:B group)` THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `r:C` THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBGROUP_ID];
        UNDISCH_TAC
         `group_action (subgroup_generated grp gam) (xs:C->bool)
                       (act2:B->C->C)` THEN
        REWRITE_TAC[group_action; SUBGROUP_GENERATED] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
        ASM SET_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[fundamental_domain] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MEASURE_SETS_CARRIER];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN EXISTS_TAC `group_id (grp:B group)` THEN
    REWRITE_TAC[IN_SING] THEN
    UNDISCH_TAC `group_action grp (measure_carrier m) (act:B->A->A)` THEN
    REWRITE_TAC[group_action] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[GROUP_ID];
    REWRITE_TAC[IN_SING] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Systems of representatives of the left cosets of a family of subgroups    *)
(* hs r of a group gam, with the unit element for the cosets hs r.           *)
(* ------------------------------------------------------------------------- *)

let LEFT_COSET_REPRESENTATIVES_FAMILY = prove
 (`!(grp:B group) (gam:B->bool) (rs:C->bool) (hs:C->B->bool).
        gam subgroup_of grp /\
        (!r. r IN rs ==> hs r subgroup_of grp /\ hs r SUBSET gam)
        ==> ?ts. (!r a. (r,a) IN ts ==> r IN rs /\ a IN gam) /\
                 (!r. r IN rs ==> (r,group_id grp) IN ts) /\
                 (!r a. r IN rs /\ a IN gam
                        ==> ?!a'. (r,a') IN ts /\
                                  group_mul grp (group_inv grp a) a'
                                  IN hs r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN gam ==> z IN group_carrier grp` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id (grp:B group) IN gam` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{p:C#B | FST p IN rs /\ SND p IN gam}`;
    `\(p:C#B) (q:C#B).
        FST p = FST q /\
        group_mul grp (group_inv grp (SND p)) (SND q) IN hs (FST p)`;
    `IMAGE (\r:C. r,group_id (grp:B group)) rs`]
   EQUIVALENCE_REPRESENTATIVES_EXTEND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `p:C#B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`grp:B group`; `(hs:C->B->bool) (FST(p:C#B))`;
                     `SND(p:C#B)`; `SND(p:C#B)`; `SND(p:C#B)`]
        SUBGROUP_LEFT_COSET_RELATION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o el 0 o CONJUNCTS);
      MAP_EVERY X_GEN_TAC [`p:C#B`; `q:C#B`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `FST(p:C#B) = FST(q:C#B)` THEN
      DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`grp:B group`; `(hs:C->B->bool) (FST(q:C#B))`;
                     `SND(p:C#B)`; `SND(q:C#B)`; `SND(p:C#B)`]
        SUBGROUP_LEFT_COSET_RELATION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`p:C#B`; `q:C#B`; `u:C#B`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `FST(q:C#B) = FST(u:C#B)` THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `FST(p:C#B) = FST(u:C#B)` THEN
      DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`grp:B group`; `(hs:C->B->bool) (FST(u:C#B))`;
                     `SND(p:C#B)`; `SND(q:C#B)`; `SND(u:C#B)`]
        SUBGROUP_LEFT_COSET_RELATION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FST; SND] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; FST; SND;
                  PAIR_EQ] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:C#B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ts:C#B->bool` THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`r:C`; `a:B`] THEN DISCH_TAC THEN
    UNDISCH_TAC `(ts:C#B->bool) SUBSET {p | FST p IN rs /\ SND p IN gam}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(r:C,a:B)`) THEN ASM_REWRITE_TAC[FST; SND];
    X_GEN_TAC `r:C` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `IMAGE (\r:C. r,group_id (grp:B group)) rs SUBSET ts` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`r:C`; `a:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(r:C,a:B)` o check
     (fun th -> is_forall(concl th) &&
                type_of(fst(dest_forall(concl th))) = `:C#B`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; EXISTS_PAIR_THM; FORALL_PAIR_THM;
                FST; SND; PAIR_EQ] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding over coset representatives. For subgroups hs r of gam with      *)
(* fundamental domains ds r, a system ts of representatives (r,a) of the     *)
(* left cosets a (hs r) of gam, and functions gx r a with gx r (a h) = gx r  *)
(* a for h in hs r and gx r (z a) (z x) = gx r a x: the integral over a      *)
(* fundamental domain of gam of the sum over ts is the sum over r of the     *)
(* integrals of gx r 1 over ds r. (FUNDAMENTAL_DOMAIN_UNFOLD for the action  *)
(* of gam on ts by z (r,a) = (r, the representative of z a): the stabilizer  *)
(* of (r,1) is hs r.)                                                        *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_UNFOLD_COSETS = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (fd:A->bool) (rs:C->bool) (hs:C->B->bool) (ts:C#B->bool)
    (ds:C->A->bool) (gx:C->B->A->complex).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     COUNTABLE rs /\
     (!r. r IN rs
          ==> hs r subgroup_of grp /\ hs r SUBSET gam /\
              fundamental_domain (hs r) act m (ds r)) /\
     (!r a. (r,a) IN ts ==> r IN rs /\ a IN gam) /\
     (!r. r IN rs ==> (r,group_id grp) IN ts) /\
     (!r a. r IN rs /\ a IN gam
            ==> ?!a'. (r,a') IN ts /\
                      group_mul grp (group_inv grp a) a' IN hs r) /\
     (!r a h x. r IN rs /\ a IN gam /\ h IN hs r /\ x IN measure_carrier m
                ==> gx r (group_mul grp a h) x = gx r a x) /\
     (!r z a x. r IN rs /\ z IN gam /\ a IN gam /\ x IN measure_carrier m
                ==> gx r (group_mul grp z a) (act z x) = gx r a x) /\
     (!r a. r IN rs /\ a IN gam ==> measure_measurable m (gx r a)) /\
     (?b. !t. FINITE t /\ t SUBSET ts
              ==> measure_real_integrable (restrict_measure m fd)
                    (\x. sum t (\p. norm(gx (FST p) (SND p) x))) /\
                  measure_real_integral (restrict_measure m fd)
                    (\x. sum t (\p. norm(gx (FST p) (SND p) x))) <= b)
     ==> (!r. r IN rs
              ==> measure_integrable (restrict_measure m (ds r))
                    (gx r (group_id grp))) /\
         family_summable rs
          (\r. measure_integral (restrict_measure m (ds r))
                 (gx r (group_id grp))) /\
         measure_integrable (restrict_measure m fd)
           (\x. family_sum ts (\p. gx (FST p) (SND p) x)) /\
         measure_integral (restrict_measure m fd)
           (\x. family_sum ts (\p. gx (FST p) (SND p) x)) =
         family_sum rs
          (\r. measure_integral (restrict_measure m (ds r))
                 (gx r (group_id grp)))`,
  REPEAT GEN_TAC THEN ORBU_CONJ_ASSUME_TAC THEN
  SUBGOAL_THEN `!z:B. z IN gam ==> z IN group_carrier grp` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_id (grp:B group) IN gam` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN `!z w:B. z IN gam /\ w IN gam ==> group_mul grp z w IN gam`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!r:C. r IN rs ==> (hs:C->B->bool) r subgroup_of grp) /\
    (!r z. r IN rs /\ z IN hs r ==> (z:B) IN gam)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  (* the representative of the coset of a *)
  ABBREV_TAC
   `rp = \(r:C) (a:B).
            @a'. (r,a') IN (ts:C#B->bool) /\
                 group_mul grp (group_inv grp a) a' IN hs r` THEN
  SUBGOAL_THEN
   `!(r:C) (a:B). r IN rs /\ a IN gam
          ==> (r,(rp:C->B->B) r a) IN ts /\
              group_mul grp (group_inv grp a) (rp r a) IN hs r`
  (LABEL_TAC "ta") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "rp" THEN BETA_TAC THEN
    CONV_TAC SELECT_CONV THEN
    UNDISCH_TAC
     `!(r:C) (a:B). r IN rs /\ a IN gam
            ==> ?!a'. (r,a') IN ts /\
                      group_mul grp (group_inv grp a) a' IN hs r` THEN
    DISCH_THEN(MP_TAC o SPECL [`r:C`; `a:B`]) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:C) (a:B) a'. r IN rs /\ a IN gam /\ (r,a') IN ts /\
             group_mul grp (group_inv grp a) a' IN hs r
             ==> (rp:C->B->B) r a = a'`
  (LABEL_TAC "tb") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!(r:C) (a:B). r IN rs /\ a IN gam
            ==> ?!a'. (r,a') IN ts /\
                      group_mul grp (group_inv grp a) a' IN hs r` THEN
    DISCH_THEN(MP_TAC o SPECL [`r:C`; `a:B`]) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ta" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_abs o lhand o concl)) THEN
  SUBGOAL_THEN
   `!(r:C) (a:B). r IN rs /\ a IN gam ==> (rp:C->B->B) r a IN gam`
  (LABEL_TAC "tg") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!(r:C) (a:B). (r,a) IN ts ==> (rp:C->B->B) r a = a`
  (LABEL_TAC "tc") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "tb" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(r:C) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LINV] THEN ASM_SMT_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`grp:B group`; `act:B->A->A`; `m:A measure_space`; `gam:B->bool`;
    `fd:A->bool`; `ts:C#B->bool`;
    `\(z:B) (p:C#B). FST p,(rp:C->B->B) (FST p) (group_mul grp z (SND p))`;
    `IMAGE (\r:C. r,group_id (grp:B group)) rs`;
    `\p:C#B. (ds:C->A->bool) (FST p)`;
    `\p:C#B. (gx:C->B->A->complex) (FST p) (SND p)`]
   FUNDAMENTAL_DOMAIN_UNFOLD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      (* ts is countable *)
      MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `(rs:C->bool) CROSS (gam:B->bool)` THEN
      ASM_SIMP_TAC[COUNTABLE_CROSS] THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
      FIRST_ASSUM ACCEPT_TAC;
      (* the action on ts *)
      REWRITE_TAC[group_action] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[SUBGROUP_GENERATED; FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`z:B`; `r:C`; `a:B`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(r:C) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ORBU_USE_THEN "ta" [`r:C`; `group_mul grp z a:B`]
         (ACCEPT_TAC o CONJUNCT1);
        MAP_EVERY X_GEN_TAC [`r:C`; `a:B`] THEN DISCH_TAC THEN
        SUBGOAL_THEN `(r:C) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_LID];
        MAP_EVERY X_GEN_TAC [`z1:B`; `z2:B`; `r:C`; `a:B`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(r:C) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul grp z2 a IN gam /\
          (rp:C->B->B) r (group_mul grp z2 a) IN gam /\
          group_mul grp (group_inv grp (group_mul grp z2 a))
                        (rp r (group_mul grp z2 a)) IN hs r`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC `t:B = (rp:C->B->B) r (group_mul grp z2 a)` THEN
        SUBGOAL_THEN
         `group_mul grp (group_mul grp z1 z2) a IN gam /\
          group_mul grp z1 (t:B) IN gam`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(z1:B) IN group_carrier grp /\ z2 IN group_carrier grp /\
          a IN group_carrier grp /\ t IN group_carrier grp`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "tb" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL
         [`grp:B group`; `(hs:C->B->bool) r`;
          `group_mul grp (group_mul grp z1 z2) a:B`;
          `group_mul grp z1 t:B`;
          `(rp:C->B->B) r (group_mul grp z1 t)`]
         SUBGROUP_LEFT_COSET_RELATION) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o el 1 o CONJUNCTS) THEN
        ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN
           `group_mul grp
             (group_inv grp (group_mul grp (group_mul grp z1 z2) a))
             (group_mul grp z1 t) =
            group_mul grp (group_inv grp (group_mul grp z2 a)) (t:B)`
          SUBST1_TAC THENL [GROUP_TAC; FIRST_ASSUM ACCEPT_TAC];
          ORBU_USE_THEN "ta" [`r:C`; `group_mul grp z1 t:B`]
           (ACCEPT_TAC o CONJUNCT2)]];
      (* invariance of the summand *)
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`z:B`; `r:C`; `a:B`; `x:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(r:C) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul grp z a IN gam /\
        (rp:C->B->B) r (group_mul grp z a) IN gam /\
        group_mul grp (group_inv grp (group_mul grp z a))
                      (rp r (group_mul grp z a)) IN hs r`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(act:B->A->A) z x IN measure_carrier m` ASSUME_TAC THENL
       [UNDISCH_TAC `group_action grp (measure_carrier m) (act:B->A->A)` THEN
        REWRITE_TAC[group_action] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(rp:C->B->B) r (group_mul grp z a) =
        group_mul grp (group_mul grp z a)
         (group_mul grp (group_inv grp (group_mul grp z a))
                        (rp r (group_mul grp z a)))`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `group_mul grp z a IN group_carrier grp /\
          (rp:C->B->B) r (group_mul grp z a) IN group_carrier grp`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_LID];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(gx:C->B->A->complex) r (group_mul grp z a) ((act:B->A->A) z x)` THEN
      CONJ_TAC THENL
       [UNDISCH_TAC
         `!(r:C) (a:B) h (x:A).
             r IN rs /\ a IN gam /\ h IN hs r /\ x IN measure_carrier m
             ==> (gx:C->B->A->complex) r (group_mul grp a h) x = gx r a x` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `!(r:C) (z:B) a (x:A).
             r IN rs /\ z IN gam /\ a IN gam /\ x IN measure_carrier m
             ==> (gx:C->B->A->complex) r (group_mul grp z a) (act z x) =
                 gx r a x` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      (* measurability *)
      REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN ASM_SMT_TAC[];
      (* the bound *)
      REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      (* the representatives of the orbits *)
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`r:C`; `a:B`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(r:C) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `(r:C,group_id (grp:B group))` THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `r:C` THEN
          ASM_REWRITE_TAC[];
          EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[FST; SND; PAIR_EQ] THEN
          ASM_SIMP_TAC[GROUP_MUL_RID]];
        SUBGOAL_THEN
         `!q:C#B.
            q IN IMAGE (\r:C. r,group_id (grp:B group)) rs /\
            (?z:B. z IN gam /\
                   (r:C,a:B) =
                   (FST q,(rp:C->B->B) (FST q) (group_mul grp z (SND q))))
            ==> q = (r,group_id grp)`
         (fun th -> MESON_TAC[th]) THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; PAIR_EQ; FST; SND] THEN
        MESON_TAC[]];
      (* the stabilizers *)
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `r:C` THEN DISCH_TAC THEN
      REWRITE_TAC[FST; SND; PAIR_EQ] THEN
      SUBGOAL_THEN
       `{z:B | z IN gam /\
               (rp:C->B->B) r (group_mul grp z (group_id grp)) =
               group_id grp} = hs r`
      SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN `(z:B) IN group_carrier grp` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(rp:C->B->B) r z = group_id grp` ASSUME_TAC THENL
         [UNDISCH_TAC
           `(rp:C->B->B) r (group_mul grp z (group_id grp)) =
            group_id grp` THEN
          ASM_SIMP_TAC[GROUP_MUL_RID];
          ALL_TAC] THEN
        ORBU_USE_THEN "ta" [`r:C`; `z:B`] (MP_TAC o CONJUNCT2) THEN
        UNDISCH_THEN `(rp:C->B->B) r z = group_id grp` SUBST1_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV] THEN DISCH_TAC THEN
        SUBGOAL_THEN `z:B = group_inv grp (group_inv grp z)` SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_INV]; ASM_SMT_TAC[IN_SUBGROUP_INV]];
        DISCH_TAC THEN
        SUBGOAL_THEN `(z:B) IN gam` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(z:B) IN group_carrier grp` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_RID] THEN
        USE_THEN "tb" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_INV] THEN
        ASM_SMT_TAC[IN_SUBGROUP_INV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:C. x IN rs /\ y IN rs /\
            (\r:C. r,group_id (grp:B group)) x = (\r. r,group_id grp) y
            ==> x = y`
  ASSUME_TAC THENL [SIMP_TAC[PAIR_EQ]; ALL_TAC] THEN
  FIRST_ASSUM(fun inj ->
    REWRITE_TAC[FORALL_IN_IMAGE; MATCH_MP FAMILY_SUMMABLE_REINDEX inj;
                MATCH_MP FAMILY_SUM_REINDEX inj]) THEN
  REWRITE_TAC[o_DEF; FST; SND; ETA_AX] THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Parameter integrals are measurable: if f is measurable for the product    *)
(* measure and every section f(x,.) is integrable, then x -> the integral of *)
(* f(x,.) is measurable (Tonelli for the four nonnegative parts:             *)
(* PROD_SECTION_INTEGRAL_MEASURABLE of FLT/haarquotient.ml).                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_MEASURABLE_SECTION_INTEGRAL = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A#B->complex).
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_measurable (prod_measure m1 m2) f /\
        (!x. x IN measure_carrier m1 ==> measure_integrable m2 (\y. f(x,y)))
        ==> measure_measurable m1 (\x. measure_integral m2 (\y. f(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 2
        ==> measure_measurable m1
             (lift o (\x:A. measure_integral m2
                              (\y:B. (f:A#B->complex)(x,y))$i))`
  MP_TAC THENL
   [ALL_TAC;
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [MEASURE_MEASURABLE_REAL] THEN
    GEN_REWRITE_TAC RAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
    REWRITE_TAC[DIMINDEX_2] THEN MESON_TAC[]] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure m1 m2)
      (lift o (\w:A#B. (f:A#B->complex) w$i))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `measure_measurable (prod_measure m1 m2) (f:A#B->complex)` THEN
    GEN_REWRITE_TAC LAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
    GEN_REWRITE_TAC RAND_CONV [MEASURE_MEASURABLE_REAL] THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (prod_measure m1 m2)
      (lift o (\w:A#B. max ((f:A#B->complex) w$i) (&0))) /\
    measure_measurable (prod_measure m1 m2)
      (lift o (\w:A#B. max (--((f:A#B->complex) w$i)) (&0)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\w:A#B. (f:A#B->complex) w$i`; `\w:A#B. &0`]
       MEASURE_MEASURABLE_REAL_MAX) THEN
      ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL_CONST];
      MP_TAC(ISPECL
       [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\w:A#B. --((f:A#B->complex) w$i)`; `\w:A#B. &0`]
       MEASURE_MEASURABLE_REAL_MAX) THEN
      REWRITE_TAC[MEASURE_MEASURABLE_REAL_CONST] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
        `\w:A#B. (f:A#B->complex) w$i`] MEASURE_MEASURABLE_REAL_NEG) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`;
    `\w:A#B. max ((f:A#B->complex) w$i) (&0)`]
   PROD_SECTION_INTEGRAL_MEASURABLE) THEN
  MP_TAC(ISPECL
   [`m1:A measure_space`; `m2:B measure_space`;
    `\w:A#B. max (--((f:A#B->complex) w$i)) (&0)`]
   PROD_SECTION_INTEGRAL_MEASURABLE) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 <= max x (&0)`] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
  EXISTS_TAC
   `lift o (\x:A. measure_real_integral m2
                    (\y:B. max ((f:A#B->complex)(x,y)$i) (&0)) -
                  measure_real_integral m2
                    (\y:B. max (--(f(x,y)$i)) (&0)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m1:A measure_space`;
      `\x:A. measure_real_integral m2
               (\y:B. max ((f:A#B->complex)(x,y)$i) (&0))`;
      `\x:A. measure_real_integral m2
               (\y:B. max (--((f:A#B->complex)(x,y)$i)) (&0))`]
     MEASURE_MEASURABLE_REAL_SUB) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; LIFT_EQ] THEN
    SUBGOAL_THEN `measure_integrable m2 (\y:B. (f:A#B->complex)(x,y))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. (f:A#B->complex)(x,y)`;
                   `i:num`] MEASURE_INTEGRAL_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`m2:B measure_space`; `\y:B. (f:A#B->complex)(x,y)$i`]
      MEASURE_REAL_INTEGRAL_POSNEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* A continuous function on a product of second countable spaces is          *)
(* measurable for the product of restrictions of measures for which the open *)
(* sets are measurable.                                                      *)

let MEASURE_MEASURABLE_PROD_RESTRICT_CONTINUOUS = prove
 (`!(tp1:A topology) (tp2:B topology) (m1:A measure_space)
    (m2:B measure_space) s t (f:A#B->real^N).
        second_countable tp1 /\ second_countable tp2 /\
        sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
        measure_carrier m1 = topspace tp1 /\
        measure_carrier m2 = topspace tp2 /\
        (!u. open_in tp1 u ==> u IN measure_sets m1) /\
        (!u. open_in tp2 u ==> u IN measure_sets m2) /\
        s IN measure_sets m1 /\ t IN measure_sets m2 /\
        continuous_map (prod_topology tp1 tp2,euclidean) f
        ==> measure_measurable
              (prod_measure (restrict_measure m1 s) (restrict_measure m2 t))
              f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:A->bool) SUBSET topspace tp1 /\ (t:B->bool) SUBSET topspace tp2`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_CONTINUOUS_MAP_OPEN_SETS THEN
  EXISTS_TAC
   `prod_topology (subtopology tp1 (s:A->bool))
                  (subtopology tp2 (t:B->bool))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; RESTRICT_MEASURE;
                 TOPSPACE_PROD_TOPOLOGY; TOPSPACE_SUBTOPOLOGY;
                 SET_RULE `(s:C->bool) SUBSET u ==> u INTER s = s`];
    X_GEN_TAC `u:A#B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
    MAP_EVERY EXISTS_TAC
     [`subtopology tp1 (s:A->bool)`; `subtopology tp2 (t:B->bool)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY; SIGMA_FINITE_MEASURE_RESTRICT;
                 RESTRICT_MEASURE; TOPSPACE_SUBTOPOLOGY; OPEN_IMP_BOREL_IN;
                 SET_RULE `(s:C->bool) SUBSET u ==> u INTER s = s`] THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY; IN_ELIM_THM] THEN
    CONJ_TAC THEN GEN_TAC THEN
    DISCH_THEN(CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[MEASURE_SETS_INTER; INTER_SUBSET];
    REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
    ASM_REWRITE_TAC[]]);;

(* What a Haar measure on a second countable group gives.                    *)

let HAAR_MEASURE_SECOND_COUNTABLE_FACTS = prove
 (`!(G:A group) top m.
        haar_measure G top m /\ second_countable top
        ==> sigma_finite_measure m /\
            measure_carrier m = topspace top /\
            measure_carrier m = group_carrier G /\
            (!u. open_in top u ==> u IN measure_sets m) /\
            left_invariant_measure G m /\ topological_group G top`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `left_invariant_measure (G:A group) m /\ topological_group G top /\
    radon_measure top m`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HAAR_MEASURE_SIGMA_FINITE];
    UNDISCH_TAC `radon_measure (top:A topology) m` THEN
    SIMP_TAC[radon_measure];
    UNDISCH_TAC `left_invariant_measure (G:A group) m` THEN
    SIMP_TAC[left_invariant_measure];
    UNDISCH_TAC `radon_measure (top:A topology) m` THEN
    REWRITE_TAC[radon_measure] THEN MESON_TAC[OPEN_IMP_BOREL_IN]]);;

(* ------------------------------------------------------------------------- *)
(* More on unordered sums, measurable functions and restricted measures.     *)
(* ------------------------------------------------------------------------- *)

let USUMS_FINITE_SUPPORT = prove
 (`!(s:A->bool) u (f:A->real^N).
        FINITE u /\ u SUBSET s /\ (!x. x IN s /\ ~(x IN u) ==> f x = vec 0)
        ==> (f family_sums (vsum u f)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `u:A->bool`; `f:A->real^N`;
                 `vsum u (f:A->real^N)`] FAMILY_SUMS_SUPERSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FAMILY_SUMS_FINITE THEN
  ASM_REWRITE_TAC[]);;

let MEASURE_MEASURABLE_COND_ZERO = prove
 (`!(m:A measure_space) e (h:A->real^N).
        e IN measure_sets m /\ measure_measurable m h
        ==> measure_measurable m (\x. if x IN e then h x else vec 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_measurable m
             (lift o (\x:A. if x IN e then (h:A->real^N) x$i else &0))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                   `\x:A. (h:A->real^N) x$i`]
      MEASURE_MEASURABLE_REAL_CASES_ZERO) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `measure_measurable m (h:A->real^N)` THEN
    GEN_REWRITE_TAC LAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
    GEN_REWRITE_TAC RAND_CONV [MEASURE_MEASURABLE_REAL] THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [MEASURE_MEASURABLE_REAL] THEN
    GEN_REWRITE_TAC RAND_CONV [MEASURE_MEASURABLE_COMPONENTWISE] THEN
    REWRITE_TAC[COND_COMPONENT; VEC_COMPONENT] THEN MESON_TAC[]]);;

let MEASURE_INTEGRAL_RESTRICT_COND = prove
 (`!(m:A measure_space) e (h:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) h <=>
             measure_integrable m (\x. if x IN e then h x else vec 0)) /\
            measure_integral (restrict_measure m e) h =
            measure_integral m (\x. if x IN e then h x else vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable (restrict_measure (m:A measure_space) e)
           (\x. (h:A->real^N) x$i) <=>
         measure_real_integrable m
           (\x. (if x IN e then h x else vec 0)$i)) /\
        measure_real_integral (restrict_measure m e) (\x. h x$i) =
        measure_real_integral m (\x. (if x IN e then h x else vec 0)$i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`;
                   `\x:A. (h:A->real^N) x$i`]
      MEASURE_REAL_INTEGRAL_RESTRICT) THEN
    ASM_REWRITE_TAC[COND_COMPONENT; VEC_COMPONENT];
    ASM_REWRITE_TAC[measure_integrable; measure_integral]]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding for a free action, cut off to the saturation of a set: gam acts *)
(* freely on the index set es, vz is a measurable set with a z in vz iff a   *)
(* in hv for z in vz and a in gam, and the sum of the fz c z over c in es is *)
(* kz z. Then the integral over a fundamental domain of gam of kz, cut off   *)
(* to the translates of vz, is the sum over representatives d of es modulo   *)
(* hv of the integrals of fz d over vz. (FUNDAMENTAL_DOMAIN_UNFOLD_FREE for  *)
(* the pairs (c,d), c in the orbit of the representative d, with the         *)
(* function z -> fz c z cut off to a vz, c = a d.)                           *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_UNFOLD_FREE_CUTOFF = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (fd:A->bool) (hv:B->bool) (vz:A->bool) (es:C->bool) (tz:B->C->C)
    (r1:C->bool) (fz:C->A->complex) (kz:A->complex) (jz:A->real).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     hv subgroup_of grp /\ hv SUBSET gam /\
     vz IN measure_sets m /\
     (!a z. a IN gam /\ z IN vz ==> (act a z IN vz <=> a IN hv)) /\
     COUNTABLE es /\ group_action (subgroup_generated grp gam) es tz /\
     (!a c. a IN gam /\ c IN es /\ tz a c = c ==> a = group_id grp) /\
     (!a c z. a IN gam /\ c IN es /\ z IN measure_carrier m
              ==> fz (tz a c) (act a z) = fz c z) /\
     (!c. c IN es ==> measure_measurable m (fz c)) /\
     (!z. z IN fd ==> ((\c. fz c z) family_sums (kz z)) es) /\
     measure_real_integrable (restrict_measure m fd) jz /\
     (!z t. z IN fd /\ FINITE t /\ t SUBSET es
            ==> sum t (\c. norm(fz c z)) <= jz z) /\
     r1 SUBSET es /\
     (!c. c IN es ==> ?!d. d IN r1 /\ ?a. a IN hv /\ c = tz a d)
     ==> (!d. d IN r1 ==> measure_integrable (restrict_measure m vz) (fz d)) /\
         family_summable r1
             (\d. measure_integral (restrict_measure m vz) (fz d)) /\
         !kz'. (!z. z IN fd
                    ==> kz' z = if ?a. a IN gam /\ act a z IN vz
                                then kz z else Cx(&0))
               ==> measure_integrable (restrict_measure m fd) kz' /\
                   measure_integral (restrict_measure m fd) kz' =
                   family_sum r1
                    (\d. measure_integral (restrict_measure m vz) (fz d))`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["ga"; "pf"; "gs"; "gcnt"; "fdm"; "hs"; "hg"; "vm"; "vh"; "ecnt"; "act";
    "free"; "finv"; "fmeas"; "ksum"; "jint"; "jbd"; "r1e"; "rep"] THEN
  (* the measure space *)
  SUBGOAL_THEN `(fd:A->bool) IN measure_sets m` (LABEL_TAC "fds") THENL
   [USE_THEN "fdm" MP_TAC THEN SIMP_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:A. z IN fd ==> z IN measure_carrier m) /\
    (!z:A. z IN vz ==> z IN measure_carrier m)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fdc") (LABEL_TAC "vc")) THENL
   [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
  (* the group *)
  SUBGOAL_THEN `!z:B. z IN gam ==> z IN group_carrier grp`
  (LABEL_TAC "gc") THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id (grp:B group) IN gam /\
    (!z w:B. z IN gam /\ w IN gam ==> group_mul grp z w IN gam) /\
    (!z:B. z IN gam ==> group_inv grp z IN gam)`
  (CONJUNCTS_THEN2 (LABEL_TAC "g1")
    (CONJUNCTS_THEN2 (LABEL_TAC "gm") (LABEL_TAC "gi"))) THENL
   [ASM_SMT_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id (grp:B group) IN hv /\ (!z:B. z IN hv ==> z IN gam) /\
    (!z:B. z IN hv ==> group_inv grp z IN hv)`
  (CONJUNCTS_THEN2 (LABEL_TAC "h1")
    (CONJUNCTS_THEN2 (LABEL_TAC "hgm") (LABEL_TAC "hi"))) THENL
   [ASM_SMT_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_INV; SUBSET]; ALL_TAC] THEN
  (* the two actions *)
  SUBGOAL_THEN
   `(!a z. a IN gam /\ z IN measure_carrier m
           ==> (act:B->A->A) a z IN measure_carrier m) /\
    (!z. z IN measure_carrier m ==> (act:B->A->A) (group_id grp) z = z) /\
    (!a b z. a IN gam /\ b IN gam /\ z IN measure_carrier m
             ==> (act:B->A->A) (group_mul grp a b) z = act a (act b z))`
  (CONJUNCTS_THEN2 (LABEL_TAC "b1")
    (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b3"))) THENL
   [USE_THEN "ga" MP_TAC THEN REWRITE_TAC[group_action] THEN
    USE_THEN "gc" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a c. a IN gam /\ c IN es ==> (tz:B->C->C) a c IN es) /\
    (!c. c IN es ==> (tz:B->C->C) (group_id grp) c = c) /\
    (!a b c. a IN gam /\ b IN gam /\ c IN es
             ==> (tz:B->C->C) (group_mul grp a b) c = tz a (tz b c))`
  (CONJUNCTS_THEN2 (LABEL_TAC "a1")
    (CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "a3"))) THENL
   [USE_THEN "act" MP_TAC THEN
    REWRITE_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "gs" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* cancellation for the free action *)
  SUBGOAL_THEN
   `!a b c. a IN gam /\ b IN gam /\ c IN es /\
            (tz:B->C->C) a c = tz b c ==> a = b`
  (LABEL_TAC "can") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv grp (b:B) IN gam /\ group_mul grp (group_inv grp b) a IN gam`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul grp (group_inv grp b) (a:B) = group_id grp`
    MP_TAC THENL
     [USE_THEN "free" MATCH_MP_TAC THEN EXISTS_TAC `c:C` THEN
      ASM_REWRITE_TAC[] THEN
      ORBU_USE_THEN "a3" [`group_inv grp b:B`; `a:B`; `c:C`] SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ORBU_USE_THEN "a3" [`group_inv grp b:B`; `b:B`; `c:C`]
       (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `group_mul grp (group_inv grp b) (b:B) = group_id grp`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_SIMP_TAC[];
        USE_THEN "a2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(a:B) IN group_carrier grp /\ b IN group_carrier grp`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MESON_TAC[GROUP_LINV_EQ; GROUP_INV_INV; GROUP_INV]];
    ALL_TAC] THEN
  (* translates of vz *)
  SUBGOAL_THEN
   `!a b z. a IN gam /\ b IN gam /\ z IN measure_carrier m /\
            (act:B->A->A) (group_inv grp a) z IN vz /\
            act (group_inv grp b) z IN vz
            ==> group_mul grp (group_inv grp b) a IN hv`
  (LABEL_TAC "tv") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv grp (a:B) IN gam /\ group_inv grp (b:B) IN gam /\
      group_mul grp (group_inv grp b) a IN gam /\
      (a:B) IN group_carrier grp /\ b IN group_carrier grp`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "vh"
     (MP_TAC o SPECL [`group_mul grp (group_inv grp b) (a:B)`;
                      `(act:B->A->A) (group_inv grp a) z`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ORBU_USE_THEN "b3"
     [`group_mul grp (group_inv grp b) (a:B)`; `group_inv grp (a:B)`; `z:A`]
     (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_mul grp (group_mul grp (group_inv grp b) a) (group_inv grp a) =
      group_inv grp (b:B)`
    SUBST1_TAC THENL [GROUP_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the index set of pairs *)
  ABBREV_TAC
   `xs = {p:C#C | FST p IN es /\ SND p IN r1 /\
                  ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p)}` THEN
  SUBGOAL_THEN
   `!c d:C. (c,d) IN xs <=>
            c IN es /\ d IN r1 /\ ?a:B. a IN gam /\ c = (tz:B->C->C) a d`
  (LABEL_TAC "xsd") THENL
   [EXPAND_TAC "xs" THEN REWRITE_TAC[IN_ELIM_THM; FST; SND]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:C. d IN r1 ==> d IN es` (LABEL_TAC "r1c") THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  (* representatives modulo hv *)
  SUBGOAL_THEN
   `(!c:C. c IN es ==> ?d a:B. d IN r1 /\ a IN hv /\ c = (tz:B->C->C) a d) /\
    (!c d d' (a:B) a'. c IN es /\ d IN r1 /\ d' IN r1 /\ a IN hv /\ a' IN hv /\
                 c = (tz:B->C->C) a d /\ c = tz a' d' ==> d = d')`
  (CONJUNCTS_THEN2 (LABEL_TAC "re") (LABEL_TAC "ru")) THENL
   [USE_THEN "rep" MP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the condition of the cut-off summand in terms of one a *)
  SUBGOAL_THEN
   `!c d (a0:B) z. c IN es /\ d IN r1 /\ a0 IN gam /\
             c = (tz:B->C->C) a0 d /\ z IN measure_carrier m
             ==> ((?a. a IN gam /\ c = tz a d /\
                       (act:B->A->A) (group_inv grp a) z IN vz) <=>
                  act (group_inv grp a0) z IN vz)`
  (LABEL_TAC "cnd") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `a:B = a0`
       (fun th -> SUBST1_TAC(SYM th) THEN FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "can" MATCH_MP_TAC THEN EXISTS_TAC `d:C` THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "r1e" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_TAC `c = (tz:B->C->C) a d` THEN
        UNDISCH_TAC `c = (tz:B->C->C) a0 d` THEN MESON_TAC[]];
      DISCH_TAC THEN EXISTS_TAC `a0:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the cut-off summands are measurable *)
  SUBGOAL_THEN
   `!p:C#C. p IN xs
            ==> measure_measurable m
                 (\z:A. if ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                                 (act:B->A->A) (group_inv grp a) z IN vz
                        then (fz:C->A->complex) (FST p) z else Cx(&0))`
  (LABEL_TAC "fxm") THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`c:C`; `d:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `group_inv grp (a0:B) IN gam /\ group_inv grp a0 IN group_carrier grp`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_EQ_ON THEN
    EXISTS_TAC
     `\z:A. if z IN {z | z IN measure_carrier m /\
                         (act:B->A->A) (group_inv grp a0) z IN vz}
            then (fz:C->A->complex) c z else vec 0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_COND_ZERO THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`]
          MEASURE_SETS_PUSHFORWARD_PREIMAGE) THEN
        REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[ETA_AX] THEN USE_THEN "fmeas" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN BETA_TAC THEN
      ORBU_USE_ASM_THEN "cnd" [`c:C`; `d:C`; `a0:B`; `z:A`] SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`grp:B group`; `act:B->A->A`; `m:A measure_space`; `gam:B->bool`;
    `fd:A->bool`; `xs:C#C->bool`;
    `\(a:B) (p:C#C). (tz:B->C->C) a (FST p),SND p`;
    `IMAGE (\d:C. d,d) r1`;
    `\(p:C#C) (z:A).
        if ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                 (act:B->A->A) (group_inv grp a) z IN vz
        then (fz:C->A->complex) (FST p) z else Cx(&0)`]
   FUNDAMENTAL_DOMAIN_UNFOLD_FREE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      (* xs is countable *)
      MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `(es:C->bool) CROSS (es:C->bool)` THEN
      ASM_SIMP_TAC[COUNTABLE_CROSS] THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_SMT_TAC[];
      (* the action on xs *)
      REWRITE_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
      USE_THEN "gs" (fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
      ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`b:B`; `c:C`; `d:C`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)))) THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM ACCEPT_TAC;
          EXISTS_TAC `group_mul grp b (a:B)` THEN CONJ_TAC THENL
           [USE_THEN "gm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            UNDISCH_THEN `c = (tz:B->C->C) a d` SUBST1_TAC THEN
            CONV_TAC SYM_CONV THEN USE_THEN "a3" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[] THEN USE_THEN "r1c" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[]]];
        MAP_EVERY X_GEN_TAC [`c:C`; `d:C`] THEN STRIP_TAC THEN
        USE_THEN "a2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`a:B`; `b:B`; `c:C`; `d:C`] THEN STRIP_TAC THEN
        USE_THEN "a3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      (* the action is free *)
      ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`a:B`; `c:C`; `d:C`] THEN STRIP_TAC THEN
      USE_THEN "free" MATCH_MP_TAC THEN EXISTS_TAC `c:C` THEN
      ASM_REWRITE_TAC[];
      (* invariance of the summand *)
      ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`b:B`; `c:C`; `d:C`; `z:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC))) ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(tz:B->C->C) b c IN es /\ group_mul grp b (a0:B) IN gam /\
        (act:B->A->A) b z IN measure_carrier m /\
        (b:B) IN group_carrier grp /\ a0 IN group_carrier grp /\
        group_inv grp (a0:B) IN gam`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(tz:B->C->C) b c = tz (group_mul grp b a0) d`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        USE_THEN "a3" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ORBU_USE_ASM_THEN "cnd"
       [`(tz:B->C->C) b c`; `d:C`; `group_mul grp b (a0:B)`;
        `(act:B->A->A) b z`] SUBST1_TAC THEN
      ORBU_USE_ASM_THEN "cnd" [`c:C`; `d:C`; `a0:B`; `z:A`] SUBST1_TAC THEN
      SUBGOAL_THEN
       `(act:B->A->A) (group_inv grp (group_mul grp b a0)) (act b z) =
        act (group_inv grp a0) z`
      SUBST1_TAC THENL
       [ORBU_USE_THEN "b3"
         [`group_inv grp (group_mul grp b (a0:B))`; `b:B`; `z:A`]
         (SUBST1_TAC o SYM) THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN GROUP_TAC;
        ALL_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "finv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      (* measurability *)
      FIRST_ASSUM ACCEPT_TAC;
      (* the bound *)
      EXISTS_TAC
       `measure_real_integral (restrict_measure m fd) (jz:A->real)` THEN
      X_GEN_TAC `t:C#C->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_POS_MONO THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`m:A measure_space`;
          `\(p:C#C) (z:A).
              if ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                       (act:B->A->A) (group_inv grp a) z IN vz
              then (fz:C->A->complex) (FST p) z else Cx(&0)`;
          `t:C#C->bool`] MEASURE_MEASURABLE_SUM_NORM) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:C#C` THEN DISCH_TAC THEN
        USE_THEN "fxm" MATCH_MP_TAC THEN
        UNDISCH_TAC `(t:C#C->bool) SUBSET xs` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "fds" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
        X_GEN_TAC `z:A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
        SUBGOAL_THEN `(z:A) IN measure_carrier m` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC
         `tq = {p:C#C | p IN t /\
                        ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                              (act:B->A->A) (group_inv grp a) z IN vz}` THEN
        SUBGOAL_THEN
         `sum t (\p:C#C. norm(if ?a:B. a IN gam /\
                                   FST p = (tz:B->C->C) a (SND p) /\
                                   (act:B->A->A) (group_inv grp a) z IN vz
                              then (fz:C->A->complex) (FST p) z else Cx(&0))) =
          sum (IMAGE FST (tq:C#C->bool)) (\c. norm(fz c z))`
        SUBST1_TAC THENL
         [ALL_TAC;
          USE_THEN "jbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC FINITE_IMAGE THEN EXPAND_TAC "tq" THEN
            MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
            EXPAND_TAC "tq" THEN
            REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                        FORALL_PAIR_THM; FST; SND] THEN
            REPEAT STRIP_TAC THEN
            SUBGOAL_THEN `(p1:C,p2:C) IN xs` MP_TAC THENL
             [ASM_SMT_TAC[SUBSET]; ASM_REWRITE_TAC[] THEN SIMP_TAC[]]]] THEN
        TRANS_TAC EQ_TRANS
         `sum (tq:C#C->bool) (\p. norm((fz:C->A->complex) (FST p) z))` THEN
        CONJ_TAC THENL
         [EXPAND_TAC "tq" THEN REWRITE_TAC[SUM_RESTRICT_SET] THEN
          MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:C#C` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN COND_CASES_TAC THEN
          REWRITE_TAC[COMPLEX_NORM_0];
          ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`FST:C#C->C`; `\c:C. norm((fz:C->A->complex) c z)`;
          `tq:C#C->bool`] SUM_IMAGE) THEN
        REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        EXPAND_TAC "tq" THEN
        REWRITE_TAC[IN_ELIM_THM; FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [`c:C`; `d:C`; `c':C`; `d':C`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC))
         (CONJUNCTS_THEN2
           (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a':B` STRIP_ASSUME_TAC))
           (SUBST_ALL_TAC o SYM))) THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `(d:C) IN r1 /\ (d':C) IN r1` STRIP_ASSUME_TAC THENL
         [SUBGOAL_THEN `(c:C,d:C) IN xs /\ (c,d':C) IN xs` MP_TAC THENL
           [UNDISCH_TAC `(t:C#C->bool) SUBSET xs` THEN REWRITE_TAC[SUBSET] THEN
            ASM_SMT_TAC[];
            USE_THEN "xsd" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN `(d:C) IN es /\ (d':C) IN es` STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "r1c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul grp (group_inv grp a') (a:B) IN hv /\
          group_inv grp (a':B) IN gam /\ (a':B) IN group_carrier grp`
        STRIP_ASSUME_TAC THENL
         [REPEAT CONJ_TAC THENL
           [USE_THEN "tv" MATCH_MP_TAC THEN EXISTS_TAC `z:A` THEN
            ASM_REWRITE_TAC[];
            USE_THEN "gi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "gc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        USE_THEN "ru" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`d':C`; `group_mul grp (group_inv grp a') (a:B)`;
          `group_id (grp:B group)`] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          ORBU_USE_THEN "a3" [`group_inv grp a':B`; `a:B`; `d:C`]
           SUBST1_TAC THEN
          UNDISCH_THEN `c = (tz:B->C->C) a d` (SUBST1_TAC o SYM) THEN
          UNDISCH_THEN `c = (tz:B->C->C) a' d'` SUBST1_TAC THEN
          ORBU_USE_THEN "a3" [`group_inv grp a':B`; `a':B`; `d':C`]
           (SUBST1_TAC o SYM) THEN
          SUBGOAL_THEN
           `group_mul grp (group_inv grp a') (a':B) = group_id grp`
          SUBST1_TAC THENL
           [MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_REWRITE_TAC[];
            CONV_TAC SYM_CONV THEN USE_THEN "a2" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[]];
          CONV_TAC SYM_CONV THEN USE_THEN "a2" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]]];
      (* the representatives of the orbits *)
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `d:C` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `group_id (grp:B group)` THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:C`; `d:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC))) THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `(d:C,d:C)` THEN CONJ_TAC THENL
         [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d:C` THEN ASM_REWRITE_TAC[];
          EXISTS_TAC `a0:B` THEN ASM_REWRITE_TAC[FST; SND; PAIR_EQ]];
        REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; PAIR_EQ; FST; SND] THEN
        MESON_TAC[]]];
    ALL_TAC] THEN
  (* the summands of the representatives are the functions fz d cut to vz *)
  SUBGOAL_THEN
   `!d:C. d IN r1
          ==> (measure_integrable m
                (\z:A. if ?a:B. a IN gam /\ d = (tz:B->C->C) a d /\
                                (act:B->A->A) (group_inv grp a) z IN vz
                       then (fz:C->A->complex) d z else Cx(&0)) <=>
               measure_integrable (restrict_measure m vz) (fz d)) /\
              measure_integral m
                (\z:A. if ?a:B. a IN gam /\ d = (tz:B->C->C) a d /\
                                (act:B->A->A) (group_inv grp a) z IN vz
                       then (fz:C->A->complex) d z else Cx(&0)) =
              measure_integral (restrict_measure m vz) (fz d)`
  (LABEL_TAC "trm") THENL
   [X_GEN_TAC `d:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:C) IN es` ASSUME_TAC THENL
     [USE_THEN "r1c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(d:C) = (tz:B->C->C) (group_id grp) d` ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "a2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `vz:A->bool`;
                   `(fz:C->A->complex) d`] MEASURE_INTEGRAL_RESTRICT_COND) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN X_GEN_TAC `z:A` THEN
    DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "cnd"
     (MP_TAC o SPECL [`d:C`; `d:C`; `group_id (grp:B group)`; `z:A`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_INV_ID; COMPLEX_VEC_0] THEN
    ORBU_USE_THEN "b2" [`z:A`] SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  (* the sum of the cut-off summands *)
  SUBGOAL_THEN
   `!z:A. z IN fd
          ==> family_sum xs
               (\p:C#C. if ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                                 (act:B->A->A) (group_inv grp a) z IN vz
                        then (fz:C->A->complex) (FST p) z else Cx(&0)) =
              if ?a:B. a IN gam /\ (act:B->A->A) a z IN vz
              then (kz:A->complex) z else Cx(&0)`
  (LABEL_TAC "ps") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:A) IN measure_carrier m` ASSUME_TAC THENL
     [USE_THEN "fdc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN COND_CASES_TAC THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `!p:C#C. ~(?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                        (act:B->A->A) (group_inv grp a) z IN vz)`
       (fun th -> REWRITE_TAC[th]) THENL
       [USE_THEN "gi" MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`xs:C#C->bool`; `{}:C#C->bool`;
                     `(\p. Cx(&0)):C#C->complex`] USUMS_FINITE_SUPPORT) THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; VSUM_CLAUSES;
                  COMPLEX_VEC_0]] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `group_inv grp (a0:B) IN gam /\ (a0:B) IN group_carrier grp`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "gi" MATCH_MP_TAC; USE_THEN "gc" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* the representative that belongs to c at z *)
    SUBGOAL_THEN
     `?nu:C->C. !c. c IN es
                    ==> nu c IN r1 /\
                        ?a:B. a IN hv /\ (tz:B->C->C) a0 c = tz a (nu c)`
    (X_CHOOSE_THEN `nu:C->C` (LABEL_TAC "nu")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `c:C` THEN DISCH_TAC THEN
      USE_THEN "re" (MP_TAC o SPEC `(tz:B->C->C) a0 c`) THEN
      ANTS_TAC THENL
       [USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; MESON_TAC[]];
      ALL_TAC] THEN
    (* the pair (c, nu c) and its summand *)
    SUBGOAL_THEN
     `!c:C. c IN es
            ==> (c,(nu:C->C) c) IN xs /\
                (?a:B. a IN gam /\ c = (tz:B->C->C) a (nu c) /\
                       (act:B->A->A) (group_inv grp a) z IN vz)`
    (LABEL_TAC "pb") THENL
     [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
      USE_THEN "nu" (MP_TAC o SPEC `c:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a1:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(a1:B) IN gam /\ group_inv grp a1 IN hv /\ (nu:C->C) c IN es`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "hgm" MATCH_MP_TAC; USE_THEN "hi" MATCH_MP_TAC;
          USE_THEN "r1c" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_inv grp (a1:B) IN gam /\ (a1:B) IN group_carrier grp /\
        group_mul grp (group_inv grp a0) (a1:B) IN gam`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "hgm" MATCH_MP_TAC; USE_THEN "gc" MATCH_MP_TAC;
          USE_THEN "gm" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `c = (tz:B->C->C) (group_mul grp (group_inv grp a0) a1) ((nu:C->C) c)`
      ASSUME_TAC THENL
       [ORBU_USE_THEN "a3" [`group_inv grp a0:B`; `a1:B`; `(nu:C->C) c`]
         SUBST1_TAC THEN
        UNDISCH_THEN `(tz:B->C->C) a0 c = tz a1 ((nu:C->C) c)`
         (SUBST1_TAC o SYM) THEN
        ORBU_USE_THEN "a3" [`group_inv grp a0:B`; `a0:B`; `c:C`]
         (SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN `group_mul grp (group_inv grp a0) (a0:B) = group_id grp`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_REWRITE_TAC[];
          CONV_TAC SYM_CONV THEN USE_THEN "a2" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "xsd" (fun th -> REWRITE_TAC[th]) THEN
        ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `group_mul grp (group_inv grp a0) (a1:B)` THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `group_mul grp (group_inv grp a0) (a1:B)` THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          SUBGOAL_THEN
           `group_inv grp (group_mul grp (group_inv grp a0) (a1:B)) =
            group_mul grp (group_inv grp a1) a0`
          SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
          ORBU_USE_THEN "b3" [`group_inv grp a1:B`; `a0:B`; `z:A`]
           SUBST1_TAC THEN
          USE_THEN "vh"
           (MP_TAC o SPECL [`group_inv grp a1:B`; `(act:B->A->A) a0 z`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    (* the other pairs have summand 0 *)
    SUBGOAL_THEN
     `!c d:C. (c,d) IN xs /\
              (?a:B. a IN gam /\ c = (tz:B->C->C) a d /\
                     (act:B->A->A) (group_inv grp a) z IN vz)
              ==> d = (nu:C->C) c`
    (LABEL_TAC "pa") THENL
     [MAP_EVERY X_GEN_TAC [`c:C`; `d:C`] THEN
      USE_THEN "xsd" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))
       (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)) THEN
      USE_THEN "nu" (MP_TAC o SPEC `c:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a1:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(a:B) IN group_carrier grp /\ group_inv grp a IN gam /\
        group_mul grp a0 (a:B) IN gam /\ (d:C) IN es /\
        (tz:B->C->C) a0 c IN es`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "gc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "gi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "gm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "r1c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "ru" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(tz:B->C->C) a0 c`; `group_mul grp a0 (a:B)`; `a1:B`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        (* a0 a is in hv *)
        USE_THEN "vh"
         (MP_TAC o SPECL [`group_mul grp a0 (a:B)`;
                          `(act:B->A->A) (group_inv grp a) z`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ORBU_USE_THEN "b3"
         [`group_mul grp a0 (a:B)`; `group_inv grp (a:B)`; `z:A`]
         (SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN
         `group_mul grp (group_mul grp a0 a) (group_inv grp a) = (a0:B)`
        SUBST1_TAC THENL [GROUP_TAC; FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC;
        UNDISCH_THEN `c = (tz:B->C->C) a d` SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN USE_THEN "a3" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`xs:C#C->bool`; `IMAGE (\c:C. c,(nu:C->C) c) es`;
      `\p:C#C. if ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                        (act:B->A->A) (group_inv grp a) z IN vz
               then (fz:C->A->complex) (FST p) z else Cx(&0)`;
      `(kz:A->complex) z`] FAMILY_SUMS_SUPERSET) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        USE_THEN "pb" (fun th -> SIMP_TAC[th]);
        REWRITE_TAC[FORALL_PAIR_THM; IN_IMAGE; PAIR_EQ; FST; SND;
                    COMPLEX_VEC_0] THEN
        MAP_EVERY X_GEN_TAC [`c:C`; `d:C`] THEN STRIP_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `c:C` o
          GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN `(d:C) = (nu:C->C) c /\ c IN es`
         (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL
         [USE_THEN "pa" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          UNDISCH_TAC `(c:C,d:C) IN xs` THEN
          USE_THEN "xsd" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\c:C. c,(nu:C->C) c`; `es:C->bool`;
      `\p:C#C. if ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                        (act:B->A->A) (group_inv grp a) z IN vz
               then (fz:C->A->complex) (FST p) z else Cx(&0)`;
      `(kz:A->complex) z`] FAMILY_SUMS_REINDEX) THEN
    ANTS_TAC THENL [SIMP_TAC[PAIR_EQ]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC `\c:C. (fz:C->A->complex) c z` THEN CONJ_TAC THENL
     [X_GEN_TAC `c:C` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; FST; SND] THEN
      USE_THEN "pb" (MP_TAC o SPEC `c:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]);
      USE_THEN "ksum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* reindexing by the representatives *)
  SUBGOAL_THEN
   `!x y:C. x IN r1 /\ y IN r1 /\ (\d:C. d,d) x = (\d. d,d) y ==> x = y`
  ASSUME_TAC THENL [SIMP_TAC[PAIR_EQ]; ALL_TAC] THEN
  FIRST_ASSUM(fun inj ->
    REWRITE_TAC[FORALL_IN_IMAGE; MATCH_MP FAMILY_SUMMABLE_REINDEX inj;
                MATCH_MP FAMILY_SUM_REINDEX inj]) THEN
  REWRITE_TAC[o_DEF; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1")
   (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `d:C` THEN DISCH_TAC THEN
    USE_THEN "trm" (MP_TAC o SPEC `d:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC USUMMABLE_EQ THEN
    EXISTS_TAC
     `\d:C. measure_integral m
             (\z:A. if ?a:B. a IN gam /\ d = (tz:B->C->C) a d /\
                             (act:B->A->A) (group_inv grp a) z IN vz
                    then (fz:C->A->complex) d z else Cx(&0))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `d:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "trm" (MP_TAC o SPEC `d:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `kz':A->complex` THEN DISCH_THEN(LABEL_TAC "kzc") THEN
    MP_TAC(ISPECL
     [`restrict_measure (m:A measure_space) fd`; `kz':A->complex`;
      `\z:A. family_sum xs
        (\p:C#C. if ?a:B. a IN gam /\ FST p = (tz:B->C->C) a (SND p) /\
                          (act:B->A->A) (group_inv grp a) z IN vz
                 then (fz:C->A->complex) (FST p) z else Cx(&0))`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [USE_THEN "fds" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      USE_THEN "ps" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "kzc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL
     [USE_THEN "c3" ACCEPT_TAC;
      USE_THEN "c4" SUBST1_TAC THEN MATCH_MP_TAC USUM_EQ THEN
      X_GEN_TAC `d:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "trm" (MP_TAC o SPEC `d:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The bound that goes with the cut-off unfolding: the sum over finitely     *)
(* many representatives of the norms of the integrals over vz is at most the *)
(* integral of the dominating function over the fundamental domain. (The     *)
(* lemma above for the family of the norms.)                                 *)
(* ------------------------------------------------------------------------- *)

let USUMS_CX_RE_LE = prove
 (`!(s:A->bool) (f:A->real) l b.
        ((\x. Cx(f x)) family_sums l) s /\
        (!t. FINITE t /\ t SUBSET s ==> sum t f <= b)
        ==> Re l <= b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Re l - b` o GEN_REWRITE_RULE I [family_sums])
  THEN
  ASM_REWRITE_TAC[REAL_SUB_LT; NOT_EXISTS_THM] THEN
  X_GEN_TAC `t0:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `t0:A->bool`))) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; VSUM_CX; REAL_NOT_LT] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t0:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REWRITE_TAC[dist] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(Re(Cx(sum t0 (f:A->real)) - l))` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
  REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC);;

let MEASURE_MEASURABLE_CX_NORM = prove
 (`!(m:A measure_space) (f:A->real^N).
        measure_measurable m f ==> measure_measurable m (\x. Cx(norm(f x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. Cx(norm((f:A->real^N) x))) = (\v. Cx(norm v)) o f`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  ASM_REWRITE_TAC[CONTINUOUS_CX_LIFT;
                  REWRITE_RULE[o_DEF] CONTINUOUS_AT_LIFT_NORM]);;

let FUNDAMENTAL_DOMAIN_UNFOLD_FREE_CUTOFF_BOUND = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (fd:A->bool) (hv:B->bool) (vz:A->bool) (es:C->bool) (tz:B->C->C)
    (r1:C->bool) (fz:C->A->complex) (jz:A->real).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     hv subgroup_of grp /\ hv SUBSET gam /\
     vz IN measure_sets m /\
     (!a z. a IN gam /\ z IN vz ==> (act a z IN vz <=> a IN hv)) /\
     COUNTABLE es /\ group_action (subgroup_generated grp gam) es tz /\
     (!a c. a IN gam /\ c IN es /\ tz a c = c ==> a = group_id grp) /\
     (!a c z. a IN gam /\ c IN es /\ z IN measure_carrier m
              ==> fz (tz a c) (act a z) = fz c z) /\
     (!c. c IN es ==> measure_measurable m (fz c)) /\
     measure_real_integrable (restrict_measure m fd) jz /\
     (!z t. z IN fd /\ FINITE t /\ t SUBSET es
            ==> sum t (\c. norm(fz c z)) <= jz z) /\
     r1 SUBSET es /\
     (!c. c IN es ==> ?!d. d IN r1 /\ ?a. a IN hv /\ c = tz a d)
     ==> (!d. d IN r1
              ==> measure_integrable (restrict_measure m vz) (fz d)) /\
         !t. FINITE t /\ t SUBSET r1
             ==> sum t (\d. norm(measure_integral (restrict_measure m vz)
                                   (fz d)))
                 <= measure_real_integral (restrict_measure m fd) jz`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["ga"; "pf"; "gs"; "gcnt"; "fdm"; "hs"; "hg"; "vm"; "vh"; "ecnt"; "act";
    "free"; "finv"; "fmeas"; "jint"; "jbd"; "r1e"; "rep"] THEN
  SUBGOAL_THEN `(fd:A->bool) IN measure_sets m` (LABEL_TAC "fds") THENL
   [USE_THEN "fdm" MP_TAC THEN SIMP_TAC[fundamental_domain]; ALL_TAC] THEN
  (* the lemma for the norms *)
  MP_TAC(ISPECL
   [`grp:B group`; `act:B->A->A`; `m:A measure_space`; `gam:B->bool`;
    `fd:A->bool`; `hv:B->bool`; `vz:A->bool`; `es:C->bool`; `tz:B->C->C`;
    `r1:C->bool`; `\(c:C) (z:A). Cx(norm((fz:C->A->complex) c z))`;
    `\z:A. family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))`;
    `jz:A->real`] FUNDAMENTAL_DOMAIN_UNFOLD_FREE_CUTOFF) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "finv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_MEASURABLE_CX_NORM THEN
      REWRITE_TAC[ETA_AX] THEN USE_THEN "fmeas" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN MATCH_MP_TAC USUMS_USUM THEN
      REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
      EXISTS_TAC `(jz:A->real) z` THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "jbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_CX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (CONJUNCTS_THEN2 (LABEL_TAC "b")
   (MP_TAC o SPEC
     `\z:A. if ?a:B. a IN gam /\ (act:B->A->A) a z IN vz
            then family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))
            else Cx(&0)`))) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e") (LABEL_TAC "c")) THEN
  (* the norms and the functions are integrable over vz *)
  SUBGOAL_THEN
   `!d:C. d IN r1
          ==> measure_real_integrable (restrict_measure m vz)
                (\z:A. norm((fz:C->A->complex) d z))`
  (LABEL_TAC "an") THENL
   [X_GEN_TAC `d:C` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC `d:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[measure_integrable] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:C. d IN r1
          ==> measure_integrable (restrict_measure m vz)
                ((fz:C->A->complex) d)`
  (LABEL_TAC "ai") THENL
   [X_GEN_TAC `d:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRABLE_OF_NORM_INTEGRABLE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "fmeas" MATCH_MP_TAC THEN USE_THEN "r1e" MP_TAC THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "an" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "ai" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:C. d IN r1
          ==> &0 <= measure_real_integral (restrict_measure m vz)
                      (\z:A. norm((fz:C->A->complex) d z))`
  (LABEL_TAC "gp") THENL
   [X_GEN_TAC `d:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_LE THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    USE_THEN "an" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the real part of the cut-off sum of the norms *)
  SUBGOAL_THEN
   `measure_real_integrable (restrict_measure m fd)
     (\z:A. Re(if ?a:B. a IN gam /\ (act:B->A->A) a z IN vz
               then family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))
               else Cx(&0))) /\
    Re(measure_integral (restrict_measure m fd)
        (\z:A. if ?a:B. a IN gam /\ (act:B->A->A) a z IN vz
               then family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))
               else Cx(&0))) =
    measure_real_integral (restrict_measure m fd)
     (\z:A. Re(if ?a:B. a IN gam /\ (act:B->A->A) a z IN vz
               then family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))
               else Cx(&0)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "kr") (LABEL_TAC "ke")) THENL
   [MP_TAC(ISPECL
     [`restrict_measure (m:A measure_space) fd`;
      `\z:A. if ?a:B. a IN gam /\ (act:B->A->A) a z IN vz
             then family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))
             else Cx(&0)`; `1`] MEASURE_INTEGRAL_COMPONENT) THEN
    USE_THEN "e" (fun th ->
      REWRITE_TAC[th; DIMINDEX_2; ARITH; GSYM RE_DEF]);
    ALL_TAC] THEN
  X_GEN_TAC `t:C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d:C. d IN t ==> d IN r1` (LABEL_TAC "tr") THENL
   [UNDISCH_TAC `(t:C->bool) SUBSET r1` THEN REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum t (\d:C. measure_real_integral (restrict_measure m vz)
                   (\z:A. norm((fz:C->A->complex) d z)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `d:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NORM_MEASURE_INTEGRAL_LE_INTEGRAL_NORM THEN
    USE_THEN "ai" MATCH_MP_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `Re(family_sum r1
        (\d:C. Cx(measure_real_integral (restrict_measure m vz)
                    (\z:A. norm((fz:C->A->complex) d z)))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r1:C->bool`;
      `\d:C. measure_real_integral (restrict_measure m vz)
               (\z:A. norm((fz:C->A->complex) d z))`;
      `family_sum r1
        (\d:C. Cx(measure_real_integral (restrict_measure m vz)
                    (\z:A. norm((fz:C->A->complex) d z))))`;
      `t:C->bool`] USUMS_CX_PARTIAL_SUM_LE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC USUMS_USUM THEN USE_THEN "b" ACCEPT_TAC;
      USE_THEN "gp" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "c" (SUBST1_TAC o SYM) THEN USE_THEN "ke" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (m:A measure_space) fd`;
    `\z:A. Re(if ?a:B. a IN gam /\ (act:B->A->A) a z IN vz
              then family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))
              else Cx(&0))`;
    `jz:A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE THEN
    USE_THEN "kr" ACCEPT_TAC;
    USE_THEN "jint" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "fds" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RE_CX; REAL_LE_REFL] THEN
    USE_THEN "jbd" (MP_TAC o SPECL [`z:A`; `{}:C->bool`]) THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; SUM_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `((\c:C. Cx(norm((fz:C->A->complex) c z)))
     family_sums (family_sum es (\c:C. Cx(norm(fz c z))))) es`
  ASSUME_TAC THENL
   [MATCH_MP_TAC USUMS_USUM THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    EXISTS_TAC `(jz:A->real) z` THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "jbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`es:C->bool`; `\c:C. norm((fz:C->A->complex) c z)`;
      `family_sum es (\c:C. Cx(norm((fz:C->A->complex) c z)))`;
      `{}:C->bool`] USUMS_CX_PARTIAL_SUM_LE) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; SUM_CLAUSES; NORM_POS_LE];
    MATCH_MP_TAC(ISPECL
     [`es:C->bool`; `\c:C. norm((fz:C->A->complex) c z)`]
     USUMS_CX_RE_LE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "jbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The two lemmas together.                                                  *)

let FUNDAMENTAL_DOMAIN_UNFOLD_FREE_CUTOFF_ALL = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (fd:A->bool) (hv:B->bool) (vz:A->bool) (es:C->bool) (tz:B->C->C)
    (r1:C->bool) (fz:C->A->complex) (kz:A->complex) (jz:A->real).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     hv subgroup_of grp /\ hv SUBSET gam /\
     vz IN measure_sets m /\
     (!a z. a IN gam /\ z IN vz ==> (act a z IN vz <=> a IN hv)) /\
     COUNTABLE es /\ group_action (subgroup_generated grp gam) es tz /\
     (!a c. a IN gam /\ c IN es /\ tz a c = c ==> a = group_id grp) /\
     (!a c z. a IN gam /\ c IN es /\ z IN measure_carrier m
              ==> fz (tz a c) (act a z) = fz c z) /\
     (!c. c IN es ==> measure_measurable m (fz c)) /\
     (!z. z IN fd ==> ((\c. fz c z) family_sums (kz z)) es) /\
     measure_real_integrable (restrict_measure m fd) jz /\
     (!z t. z IN fd /\ FINITE t /\ t SUBSET es
            ==> sum t (\c. norm(fz c z)) <= jz z) /\
     r1 SUBSET es /\
     (!c. c IN es ==> ?!d. d IN r1 /\ ?a. a IN hv /\ c = tz a d)
     ==> (!d. d IN r1 ==> measure_integrable (restrict_measure m vz) (fz d)) /\
         family_summable r1
             (\d. measure_integral (restrict_measure m vz) (fz d)) /\
         (!t. FINITE t /\ t SUBSET r1
              ==> sum t (\d. norm(measure_integral (restrict_measure m vz)
                                    (fz d)))
                  <= measure_real_integral (restrict_measure m fd) jz) /\
         !kz'. (!z. z IN fd
                    ==> kz' z = if ?a. a IN gam /\ act a z IN vz
                                then kz z else Cx(&0))
               ==> measure_integrable (restrict_measure m fd) kz' /\
                   measure_integral (restrict_measure m fd) kz' =
                   family_sum r1
                    (\d. measure_integral (restrict_measure m vz) (fz d))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL FUNDAMENTAL_DOMAIN_UNFOLD_FREE_CUTOFF) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`grp:B group`; `act:B->A->A`; `m:A measure_space`; `gam:B->bool`;
    `fd:A->bool`; `hv:B->bool`; `vz:A->bool`; `es:C->bool`; `tz:B->C->C`;
    `r1:C->bool`; `fz:C->A->complex`; `jz:A->real`]
   FUNDAMENTAL_DOMAIN_UNFOLD_FREE_CUTOFF_BOUND) THEN
  ANTS_TAC THENL
   [POP_ASSUM MP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun bd -> DISCH_THEN(fun cu ->
    ACCEPT_TAC(CONJ (CONJUNCT1 cu) (CONJ (CONJUNCT1(CONJUNCT2 cu))
               (CONJ (CONJUNCT2 bd) (CONJUNCT2(CONJUNCT2 cu))))))));;

(* ------------------------------------------------------------------------- *)
(* The integral over a measurable subgroup s of a group with a left          *)
(* invariant measure is invariant under translation by elements of s; the    *)
(* norm of a continuous map is continuous as a complex function.             *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_RESTRICT_SUBGROUP_TRANSLATE = prove
 (`!(G:A group) (m:A measure_space) s a (h:A->real^N).
        left_invariant_measure G m /\ s subgroup_of G /\
        s IN measure_sets m /\ a IN s
        ==> measure_integral (restrict_measure m s)
              (\x. h(group_mul G a x)) =
            measure_integral (restrict_measure m s) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `s:A->bool`; `s:A->bool`]
    LEFT_INVARIANT_RESTRICT_GROUP_ACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT2) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICT_MEASURE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_mul G (a:A)`; `s:A->bool`;
    `restrict_measure (m:A measure_space) s`; `h:A->real^N`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[o_DEF] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let CONTINUOUS_MAP_CX_NORM = prove
 (`!(top:A topology) (f:A->real^N).
        continuous_map (top,euclidean) f
        ==> continuous_map (top,euclidean) (\x. Cx(norm(f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
  MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* PART 2. The unfolding modulo classes, abstractly.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Regrouping a sum over a set ts along a map th into a set es with an       *)
(* equivalence relation sc: if every class is met by one element of ts of    *)
(* weight 1 or by two elements of weight 1/2, the weighted sum over ts of a  *)
(* function that is constant on classes is its sum over a system r1 of       *)
(* representatives of the classes.                                           *)
(* ------------------------------------------------------------------------- *)

let ORBU_WEIGHTED_FIBRE_SUM_LE = prove
 (`!(ts:P->bool) (th:P->C) (wt:P->real) (es:C->bool) (sc:C->C->bool)
    (r1:C->bool) (u:C->real) b.
        (!p. p IN ts ==> th p IN es /\ &0 <= wt p) /\
        r1 SUBSET es /\
        (!c. c IN es ==> ?!d. d IN r1 /\ sc c d) /\
        (!d. d IN r1
             ==> ?p0. p0 IN ts /\ sc (th p0) d /\
                      (wt p0 = &1 /\
                       (!p. p IN ts /\ sc (th p) d ==> p = p0) \/
                       ?p1. p1 IN ts /\ ~(p1 = p0) /\ sc (th p1) d /\
                            wt p0 = &1 / &2 /\ wt p1 = &1 / &2 /\
                            (!p. p IN ts /\ sc (th p) d
                                 ==> p = p0 \/ p = p1))) /\
        (!c. c IN es ==> &0 <= u c) /\
        (!c d. c IN es /\ d IN es /\ sc c d ==> u c = u d) /\
        (!t'. FINITE t' /\ t' SUBSET r1 ==> sum t' u <= b)
        ==> !t. FINITE t /\ t SUBSET ts
                ==> sum t (\p. wt p * u (th p)) <= b`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC ["tse"; "r1e"; "rep"; "fib"; "upos"; "uinv"; "bd"] THEN
  SUBGOAL_THEN
   `?pr:P->C. (!p. p IN ts ==> pr p IN r1 /\ sc ((th:P->C) p) (pr p)) /\
              (!p d. p IN ts /\ d IN r1 /\ sc (th p) d ==> pr p = d)`
  (X_CHOOSE_THEN `pr:P->C`
    (CONJUNCTS_THEN2 (LABEL_TAC "pr1") (LABEL_TAC "pr2"))) THENL
   [EXISTS_TAC `\p:P. @d:C. d IN r1 /\ sc ((th:P->C) p) d` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!p:P. p IN ts
            ==> (?d:C. d IN r1 /\ sc ((th:P->C) p) d) /\
                (!d d'. d IN r1 /\ sc (th p) d /\ d' IN r1 /\ sc (th p) d'
                        ==> d = d')`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `(th:P->C) p`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:P` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`p:P`; `d:C`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:P`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SELECT_RULE) ASSUME_TAC) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p:P. p IN ts ==> &0 <= wt p * (u:C->real) ((th:P->C) p)`
  (LABEL_TAC "pos") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:P->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`pr:P->C`; `\p:P. (wt:P->real) p * (u:C->real) ((th:P->C) p)`;
    `t:P->bool`] SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (IMAGE (pr:P->C) t) (u:C->real)` THEN CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "bd" MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET]] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:P` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:P) IN ts` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `d:C = (pr:P->C) q` THEN
  SUBGOAL_THEN `(d:C) IN r1 /\ d IN es` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:P. x IN t /\ (pr:P->C) x = d ==> x IN ts /\ sc ((th:P->C) x) d`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  USE_THEN "fib" (MP_TAC o SPEC `d:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:P` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `(u:C->real) ((th:P->C) p0) = u d` ASSUME_TAC THENL
   [USE_THEN "uinv" MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
   (X_CHOOSE_THEN `p1:P` STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {p0:P} (\p. (wt:P->real) p * (u:C->real) ((th:P->C) p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[FINITE_SING] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN ASM_SMT_TAC[];
        REWRITE_TAC[IN_DIFF; IN_SING] THEN GEN_TAC THEN
        DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
        USE_THEN "pos" (MP_TAC o SPEC `p0:P`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      ASM_REWRITE_TAC[SUM_SING] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `(u:C->real) ((th:P->C) p1) = u d` ASSUME_TAC THENL
     [USE_THEN "uinv" MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum {p0:P,p1} (\p. (wt:P->real) p * (u:C->real) ((th:P->C) p))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
        DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o CONJUNCT1) THENL
         [USE_THEN "pos" (MP_TAC o SPEC `p0:P`);
          USE_THEN "pos" (MP_TAC o SPEC `p1:P`)] THEN
        (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]])];
      ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      REAL_ARITH_TAC]]);;

let ORBU_WEIGHTED_FIBRE_USUM = prove
 (`!(ts:P->bool) (th:P->C) (wt:P->real) (es:C->bool) (sc:C->C->bool)
    (r1:C->bool) (v:C->complex).
        (!p. p IN ts ==> th p IN es /\ &0 <= wt p) /\
        r1 SUBSET es /\
        (!c. c IN es ==> ?!d. d IN r1 /\ sc c d) /\
        (!d. d IN r1
             ==> ?p0. p0 IN ts /\ sc (th p0) d /\
                      (wt p0 = &1 /\
                       (!p. p IN ts /\ sc (th p) d ==> p = p0) \/
                       ?p1. p1 IN ts /\ ~(p1 = p0) /\ sc (th p1) d /\
                            wt p0 = &1 / &2 /\ wt p1 = &1 / &2 /\
                            (!p. p IN ts /\ sc (th p) d
                                 ==> p = p0 \/ p = p1))) /\
        (!c d. c IN es /\ d IN es /\ sc c d ==> v c = v d) /\
        family_summable r1 v
        ==> family_sum ts (\p. Cx(wt p) * v (th p)) = family_sum r1 v`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC ["tse"; "r1e"; "rep"; "fib"; "vinv"; "vsm"] THEN
  SUBGOAL_THEN
   `?pr:P->C. (!p. p IN ts ==> pr p IN r1 /\ sc ((th:P->C) p) (pr p)) /\
              (!p d. p IN ts /\ d IN r1 /\ sc (th p) d ==> pr p = d)`
  (X_CHOOSE_THEN `pr:P->C`
    (CONJUNCTS_THEN2 (LABEL_TAC "pr1") (LABEL_TAC "pr2"))) THENL
   [EXISTS_TAC `\p:P. @d:C. d IN r1 /\ sc ((th:P->C) p) d` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!p:P. p IN ts
            ==> (?d:C. d IN r1 /\ sc ((th:P->C) p) d) /\
                (!d d'. d IN r1 /\ sc (th p) d /\ d' IN r1 /\ sc (th p) d'
                        ==> d = d')`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:P` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `(th:P->C) p`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:P` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`p:P`; `d:C`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:P`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SELECT_RULE) ASSUME_TAC) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  (* the weighted family is summable *)
  SUBGOAL_THEN
   `family_summable ts (\p:P. Cx(wt p) * (v:C->complex) ((th:P->C) p))`
  (LABEL_TAC "tsm") THENL
   [USE_THEN "vsm" MP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b:real` THEN
    X_GEN_TAC `t:P->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ts:P->bool`; `th:P->C`; `wt:P->real`; `es:C->bool`;
      `sc:C->C->bool`; `r1:C->bool`; `\c:C. norm((v:C->complex) c)`;
      `b:real`] ORBU_WEIGHTED_FIBRE_SUM_LE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[NORM_POS_LE];
        REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        USE_THEN "vinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `t:P->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= b ==> x <= b`) THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:P` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pr:P->C`; `ts:P->bool`; `r1:C->bool`;
    `\p:P. Cx(wt p) * (v:C->complex) ((th:P->C) p)`] FAMILY_SUMS_PARTITION)
    THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!d:C. d IN r1
          ==> family_sum {x:P | x IN ts /\ (pr:P->C) x = d}
                   (\p. Cx(wt p) * (v:C->complex) ((th:P->C) p)) = v d`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:C) IN es` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:P. x IN ts /\ (pr:P->C) x = d <=> x IN ts /\ sc ((th:P->C) x) d`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "fib" (MP_TAC o SPEC `d:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p0:P` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    SUBGOAL_THEN `(v:C->complex) ((th:P->C) p0) = v d` ASSUME_TAC THENL
     [USE_THEN "vinv" MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `p1:P` STRIP_ASSUME_TAC)) THENL
     [SUBGOAL_THEN `{x:P | x IN ts /\ (pr:P->C) x = d} = {p0}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[FAMILY_SUM_FINITE; FINITE_SING; VSUM_SING] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID];
      SUBGOAL_THEN `(v:C->complex) ((th:P->C) p1) = v d` ASSUME_TAC THENL
       [USE_THEN "vinv" MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `{x:P | x IN ts /\ (pr:P->C) x = d} = {p0,p1}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      SIMP_TAC[FAMILY_SUM_FINITE; FINITE_INSERT; FINITE_EMPTY] THEN
      ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
      REWRITE_TAC[VECTOR_ADD_RID; GSYM COMPLEX_ADD_RDISTRIB; GSYM CX_ADD] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r1:C->bool`; `v:C->complex`] FAMILY_SUMS_UNIQUE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC
     `\i:C. family_sum {x:P | x IN ts /\ (pr:P->C) x = i}
                 (\p. Cx(wt p) * (v:C->complex) ((th:P->C) p))` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The classes: a group gam acts on a set es with a compatible equivalence   *)
(* relation sc; rs represents es modulo gam and sc; for r in rs the group    *)
(* hs r lies in the stabilizer of the class of io r with index 1 (e r = 1)   *)
(* or 2 (e r = 1/2); ts represents the cosets a (hs r). Then every class is  *)
(* met by one (r,a) of ts with e r = 1 or by two with e r = 1/2 (the         *)
(* hypothesis of the two lemmas above for th (r,a) = tw a (io r)).           *)
(* ------------------------------------------------------------------------- *)

let ORBU_CLASS_FIBRES = prove
 (`!(grp:B group) (gam:B->bool) (es:C->bool) (tw:B->C->C) (sc:C->C->bool)
    (rs:D->bool) (io:D->C) (hs:D->B->bool) (e:D->real) (ts:D#B->bool).
     gam subgroup_of grp /\
     group_action (subgroup_generated grp gam) es tw /\
     (!c. c IN es ==> sc c c) /\
     (!c d. c IN es /\ d IN es /\ sc c d ==> sc d c) /\
     (!c d d'. c IN es /\ d IN es /\ d' IN es /\ sc c d /\ sc d d'
               ==> sc c d') /\
     (!a c d. a IN gam /\ c IN es /\ d IN es /\ sc c d
              ==> sc (tw a c) (tw a d)) /\
     (!r. r IN rs ==> io r IN es) /\
     (!c. c IN es ==> ?!r. r IN rs /\ ?a. a IN gam /\ sc c (tw a (io r))) /\
     (!r. r IN rs
          ==> hs r subgroup_of grp /\ hs r SUBSET gam /\
              (!a. a IN hs r ==> sc (tw a (io r)) (io r)) /\
              (e r = &1 /\
               (!a. a IN gam /\ sc (tw a (io r)) (io r) ==> a IN hs r) \/
               e r = &1 / &2 /\
               ?w. w IN gam /\ ~(w IN hs r) /\ sc (tw w (io r)) (io r) /\
                   !a. a IN gam /\ sc (tw a (io r)) (io r)
                       ==> a IN hs r \/
                           group_mul grp (group_inv grp w) a IN hs r)) /\
     (!r a. (r,a) IN ts ==> r IN rs /\ a IN gam) /\
     (!r a. r IN rs /\ a IN gam
            ==> ?!a'. (r,a') IN ts /\
                      group_mul grp (group_inv grp a) a' IN hs r)
     ==> (!p. p IN ts ==> tw (SND p) (io (FST p)) IN es /\ &0 <= e (FST p)) /\
         (!d. d IN es
              ==> ?p0. p0 IN ts /\ sc (tw (SND p0) (io (FST p0))) d /\
                       (e (FST p0) = &1 /\
                        (!p. p IN ts /\ sc (tw (SND p) (io (FST p))) d
                             ==> p = p0) \/
                        ?p1. p1 IN ts /\ ~(p1 = p0) /\
                             sc (tw (SND p1) (io (FST p1))) d /\
                             e (FST p0) = &1 / &2 /\ e (FST p1) = &1 / &2 /\
                             (!p. p IN ts /\ sc (tw (SND p) (io (FST p))) d
                                  ==> p = p0 \/ p = p1)))`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["gs"; "act"; "refl"; "sym"; "trans"; "compat"; "io"; "reps"; "hsr";
    "t1"; "t3"] THEN
  (* the group *)
  SUBGOAL_THEN `!z:B. z IN gam ==> z IN group_carrier grp`
  (LABEL_TAC "gc") THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z w:B. z IN gam /\ w IN gam ==> group_mul grp z w IN gam) /\
    (!z:B. z IN gam ==> group_inv grp z IN gam)`
  (CONJUNCTS_THEN2 (LABEL_TAC "gm") (LABEL_TAC "gi")) THENL
   [ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]; ALL_TAC] THEN
  (* the action *)
  SUBGOAL_THEN
   `(!a c. a IN gam /\ c IN es ==> (tw:B->C->C) a c IN es) /\
    (!c. c IN es ==> (tw:B->C->C) (group_id grp) c = c) /\
    (!a h c. a IN gam /\ h IN gam /\ c IN es
             ==> (tw:B->C->C) (group_mul grp a h) c = tw a (tw h c))`
  (CONJUNCTS_THEN2 (LABEL_TAC "a1")
    (CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "a3"))) THENL
   [USE_THEN "act" MP_TAC THEN
    REWRITE_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the representatives of the classes *)
  SUBGOAL_THEN
   `(!c:C. c IN es
           ==> ?r a. r IN rs /\ a IN gam /\
                     sc c ((tw:B->C->C) a ((io:D->C) r))) /\
    (!c r r' a a'.
        c IN es /\ r IN rs /\ a IN gam /\
        sc c ((tw:B->C->C) a ((io:D->C) r)) /\
        r' IN rs /\ a' IN gam /\ sc c (tw a' (io r'))
        ==> r = r')`
  (CONJUNCTS_THEN2 (LABEL_TAC "re") (LABEL_TAC "ru")) THENL
   [USE_THEN "reps" MP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the subgroups *)
  SUBGOAL_THEN
   `(!r:D. r IN rs ==> (hs:D->B->bool) r subgroup_of grp) /\
    (!r z. r IN rs /\ z IN hs r ==> (z:B) IN gam) /\
    (!r a. r IN rs /\ a IN hs r
           ==> sc ((tw:B->C->C) a ((io:D->C) r)) (io r)) /\
    (!r:D. r IN rs ==> e r = &1 \/ e r = &1 / &2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hsub") (CONJUNCTS_THEN2 (LABEL_TAC "hgam")
    (CONJUNCTS_THEN2 (LABEL_TAC "h10") (LABEL_TAC "e12")))) THENL
   [USE_THEN "hsr" MP_TAC THEN REWRITE_TAC[SUBSET] THEN SMT_TAC[];
    ALL_TAC] THEN
  (* the representatives of the cosets *)
  SUBGOAL_THEN
   `?tr:D->B->B.
      (!r a. r IN rs /\ a IN gam
             ==> (r,tr r a) IN ts /\
                 group_mul grp (group_inv grp a) (tr r a) IN hs r) /\
      (!r a a'. r IN rs /\ a IN gam /\ (r,a') IN ts /\
                group_mul grp (group_inv grp a) a' IN hs r
                ==> tr r a = a')`
  (X_CHOOSE_THEN `tr:D->B->B`
    (CONJUNCTS_THEN2 (LABEL_TAC "ta") (LABEL_TAC "tb"))) THENL
   [EXISTS_TAC
     `\(r:D) (a:B). @a'. (r,a') IN (ts:D#B->bool) /\
                         group_mul grp (group_inv grp a) a' IN hs r` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!(r:D) (a:B). r IN rs /\ a IN gam
         ==> (?a'. (r,a') IN ts /\
                   group_mul grp (group_inv grp a) a' IN hs r) /\
             (!a' a''. (r,a') IN ts /\
                       group_mul grp (group_inv grp a) a' IN hs r /\
                       (r,a'') IN ts /\
                       group_mul grp (group_inv grp a) a'' IN hs r
                       ==> a' = a'')`
    ASSUME_TAC THENL
     [USE_THEN "t3" MP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
      ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`r:D`; `a:B`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SELECT_RULE) ASSUME_TAC) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(r:D) (a:B). r IN rs /\ a IN gam ==> (tr:D->B->B) r a IN gam) /\
    (!(r:D) (a:B). (r,a) IN ts ==> (tr:D->B->B) r a = a)`
  (CONJUNCTS_THEN2 (LABEL_TAC "tg") (LABEL_TAC "tc")) THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      ORBU_USE_THEN "ta" [`r:D`; `a:B`] (MP_TAC o CONJUNCT1) THEN
      USE_THEN "t1" (fun th -> MESON_TAC[th]);
      REPEAT STRIP_TAC THEN USE_THEN "tb" MATCH_MP_TAC THEN
      SUBGOAL_THEN `(r:D) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
       [USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `group_mul grp (group_inv grp a) a = group_id (grp:B group)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* tw (a h) (io r) and tw a (io r) are equivalent if tw h fixes the class *)
  SUBGOAL_THEN
   `!(r:D) (a:B) h.
        r IN rs /\ a IN gam /\ h IN gam /\
        sc ((tw:B->C->C) h ((io:D->C) r)) (io r)
        ==> sc (tw (group_mul grp a h) (io r)) (tw a (io r))`
  (LABEL_TAC "k2") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(io:D->C) r IN es` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tw:B->C->C) h ((io:D->C) r) IN es` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ORBU_USE_THEN "a3" [`a:B`; `h:B`; `(io:D->C) r`] SUBST1_TAC THEN
    USE_THEN "compat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:D) (a:B) a'.
        r IN rs /\ a IN gam /\ a' IN gam /\
        group_mul grp (group_inv grp a) a' IN hs r
        ==> sc ((tw:B->C->C) a' ((io:D->C) r)) (tw a (io r))`
  (LABEL_TAC "k3") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a:B) IN group_carrier grp /\ a' IN group_carrier grp`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(a':B) = group_mul grp a (group_mul grp (group_inv grp a) a')`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    USE_THEN "k2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "hgam" MATCH_MP_TAC THEN EXISTS_TAC `r:D` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "h10" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* equivalent translates of io r differ by an element that fixes the class *)
  SUBGOAL_THEN
   `!(r:D) (a:B) a'.
        r IN rs /\ a IN gam /\ a' IN gam /\
        sc ((tw:B->C->C) a ((io:D->C) r)) (tw a' (io r))
        ==> sc (tw (group_mul grp (group_inv grp a) a') (io r)) (io r)`
  (LABEL_TAC "k1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:B) IN group_carrier grp /\ group_inv grp a IN gam /\
      (io:D->C) r IN es`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tw:B->C->C) a ((io:D->C) r) IN es /\ tw a' (io r) IN es /\
      group_mul grp (group_inv grp a) a' IN gam`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tw:B->C->C) (group_inv grp a) (tw a ((io:D->C) r)) = io r /\
      tw (group_inv grp a) (tw a' (io r)) =
      tw (group_mul grp (group_inv grp a) a') (io r)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ORBU_USE_THEN "a3" [`group_inv grp a:B`; `a:B`; `(io:D->C) r`]
         (SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN
         `group_mul grp (group_inv grp a) a = group_id (grp:B group)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_REWRITE_TAC[];
          USE_THEN "a2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ORBU_USE_THEN "a3" [`group_inv grp a:B`; `a':B`; `(io:D->C) r`]
         (SUBST1_TAC o SYM) THEN
        REFL_TAC];
      ALL_TAC] THEN
    USE_THEN "sym" MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `(tw:B->C->C) (group_mul grp (group_inv grp a) a') ((io:D->C) r) IN es`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "compat"
     (MP_TAC o SPECL [`group_inv grp a:B`; `(tw:B->C->C) a ((io:D->C) r)`;
                      `(tw:B->C->C) a' ((io:D->C) r)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the two clauses *)
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`r:D`; `a:B`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r:D) IN rs /\ (a:B) IN gam` STRIP_ASSUME_TAC THENL
     [USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      USE_THEN "e12" (MP_TAC o SPEC `r:D`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  X_GEN_TAC `d:C` THEN DISCH_TAC THEN
  ORBU_USE_THEN "re" [`d:C`] MP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `r:D` (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(io:D->C) r IN es /\ (tw:B->C->C) a (io r) IN es`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:D,(tr:D->B->B) r a) IN ts /\ tr r a IN gam /\
    group_mul grp (group_inv grp a) (tr r a) IN hs r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a0:B = (tr:D->B->B) r a` THEN
  SUBGOAL_THEN `(tw:B->C->C) a0 ((io:D->C) r) IN es` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(sc:C->C->bool) ((tw:B->C->C) a0 ((io:D->C) r)) (d:C)`
  ASSUME_TAC THENL
   [USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC `(tw:B->C->C) a ((io:D->C) r)` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "k3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* every element of ts over the class of d *)
  SUBGOAL_THEN
   `!(r':D) (a':B).
        (r',a') IN ts /\ sc ((tw:B->C->C) a' ((io:D->C) r')) (d:C)
        ==> r' = r /\ a' IN gam /\
            sc (tw (group_mul grp (group_inv grp a0) a') (io r)) (io r)`
  (LABEL_TAC "ov") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r':D) IN rs /\ (a':B) IN gam` STRIP_ASSUME_TAC THENL
     [USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tw:B->C->C) a' ((io:D->C) r') IN es` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `r':D = r` SUBST_ALL_TAC THENL
     [USE_THEN "ru" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`d:C`; `a':B`; `a:B`] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "k1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "trans" MATCH_MP_TAC THEN EXISTS_TAC `d:C` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a0:B) IN group_carrier grp` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(tr:D->B->B) r a0 = a0` ASSUME_TAC THENL
   [USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(r:D,a0:B)` THEN ASM_REWRITE_TAC[FST; SND] THEN
  USE_THEN "hsr" (MP_TAC o SPEC `r:D`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))) THENL
   [(* index 1 *)
    DISJ1_TAC THEN ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`r':D`; `a':B`] THEN DISCH_TAC THEN
    USE_THEN "ov" (MP_TAC o SPECL [`r':D`; `a':B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(tr:D->B->B) r a0 = a'` MP_TAC THENL
     [USE_THEN "tb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* index 2 *)
  DISJ2_TAC THEN
  SUBGOAL_THEN
   `(w:B) IN group_carrier grp /\ group_mul grp a0 w IN gam /\
    group_mul grp a0 w IN group_carrier grp`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:D,(tr:D->B->B) r (group_mul grp a0 w)) IN ts /\
    tr r (group_mul grp a0 w) IN gam /\
    group_mul grp (group_inv grp (group_mul grp a0 w))
                  (tr r (group_mul grp a0 w)) IN hs r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a1:B = (tr:D->B->B) r (group_mul grp a0 w)` THEN
  SUBGOAL_THEN `(a1:B) IN group_carrier grp` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(tw:B->C->C) a1 ((io:D->C) r) IN es /\
    tw (group_mul grp a0 w) (io r) IN es`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(r:D,a1:B)` THEN
  ASM_REWRITE_TAC[FST; SND; PAIR_EQ; FORALL_PAIR_THM] THEN
  REPEAT CONJ_TAC THENL
   [(* a1 is not a0 *)
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((w:B) IN hs (r:D))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `w:B = group_inv grp
             (group_mul grp (group_inv grp (group_mul grp a0 w)) a0)`
    SUBST1_TAC THENL
     [GROUP_TAC;
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_SIMP_TAC[]];
    (* tw a1 (io r) is in the class of d *)
    USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC `(tw:B->C->C) a0 ((io:D->C) r)` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "trans" MATCH_MP_TAC THEN
    EXISTS_TAC `(tw:B->C->C) (group_mul grp a0 w) ((io:D->C) r)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "k3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "k2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* nothing else *)
    MAP_EVERY X_GEN_TAC [`r':D`; `a':B`] THEN DISCH_TAC THEN
    USE_THEN "ov" (MP_TAC o SPECL [`r':D`; `a':B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a':B) IN group_carrier grp` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul grp (group_inv grp a0) a':B` o
      check (fun th -> is_forall(concl th) &&
                       is_imp(snd(dest_forall(concl th))) &&
                       is_disj(rand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [DISJ1_TAC THEN
      SUBGOAL_THEN `(tr:D->B->B) r a0 = a'` MP_TAC THENL
       [USE_THEN "tb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      DISJ2_TAC THEN
      SUBGOAL_THEN `(tr:D->B->B) r (group_mul grp a0 w) = a'` MP_TAC THENL
       [USE_THEN "tb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `group_mul grp (group_inv grp (group_mul grp a0 w)) a' =
          group_mul grp (group_inv grp w)
                        (group_mul grp (group_inv grp a0) (a':B))`
        SUBST1_TAC THENL [GROUP_TAC; FIRST_ASSUM ACCEPT_TAC];
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The unfolding modulo classes. In the setting of the lemma above, for a    *)
(* family gf c of functions on a measure space with an action of gam, with   *)
(* gf (tw a c) (a x) = gf c x and gf c = gf d for equivalent c, d, whose     *)
(* sums over pairwise inequivalent elements are dominated on a fundamental   *)
(* domain fd of gam by an integrable function jb, and fundamental domains ds *)
(* r of the groups hs r: the integral over fd of the sum of the gf c over a  *)
(* system of representatives of the classes is the sum over r in rs of e r   *)
(* times the integral of gf (io r) over ds r.                                *)
(* ------------------------------------------------------------------------- *)

let ORBU_UNFOLD_CLASSES = prove
 (`!(grp:B group) (act:B->A->A) (m:A measure_space) (gam:B->bool)
    (fd:A->bool) (es:C->bool) (tw:B->C->C) (sc:C->C->bool)
    (gf:C->A->complex) (jb:A->real) (rs:D->bool) (io:D->C)
    (hs:D->B->bool) (ds:D->A->bool) (e:D->real).
     group_action grp (measure_carrier m) act /\
     (!z. z IN group_carrier grp
          ==> pushforward_measure (act z) (measure_carrier m) m = m) /\
     gam subgroup_of grp /\ COUNTABLE gam /\
     fundamental_domain gam act m fd /\
     group_action (subgroup_generated grp gam) es tw /\
     (!c. c IN es ==> sc c c) /\
     (!c d. c IN es /\ d IN es /\ sc c d ==> sc d c) /\
     (!c d d'. c IN es /\ d IN es /\ d' IN es /\ sc c d /\ sc d d'
               ==> sc c d') /\
     (!a c d. a IN gam /\ c IN es /\ d IN es /\ sc c d
              ==> sc (tw a c) (tw a d)) /\
     (!a c x. a IN gam /\ c IN es /\ x IN measure_carrier m
              ==> gf (tw a c) (act a x) = gf c x) /\
     (!c d x. c IN es /\ d IN es /\ sc c d /\ x IN measure_carrier m
              ==> gf c x = gf d x) /\
     (!c. c IN es ==> measure_measurable m (gf c)) /\
     measure_real_integrable (restrict_measure m fd) jb /\
     (!x t. x IN fd /\ FINITE t /\ t SUBSET es /\
            (!c d. c IN t /\ d IN t /\ sc c d ==> c = d)
            ==> sum t (\c. norm(gf c x)) <= jb x) /\
     COUNTABLE rs /\
     (!r. r IN rs ==> io r IN es) /\
     (!c. c IN es ==> ?!r. r IN rs /\ ?a. a IN gam /\ sc c (tw a (io r))) /\
     (!r. r IN rs
          ==> hs r subgroup_of grp /\ hs r SUBSET gam /\
              (!a. a IN hs r ==> sc (tw a (io r)) (io r)) /\
              (e r = &1 /\
               (!a. a IN gam /\ sc (tw a (io r)) (io r) ==> a IN hs r) \/
               e r = &1 / &2 /\
               ?w. w IN gam /\ ~(w IN hs r) /\ sc (tw w (io r)) (io r) /\
                   !a. a IN gam /\ sc (tw a (io r)) (io r)
                       ==> a IN hs r \/
                           group_mul grp (group_inv grp w) a IN hs r)) /\
     (!r. r IN rs ==> fundamental_domain (hs r) act m (ds r))
     ==> family_summable rs
          (\r. measure_integral (restrict_measure m (ds r)) (gf (io r))) /\
         !r1. r1 SUBSET es /\ (!c. c IN es ==> ?!d. d IN r1 /\ sc c d)
              ==> measure_integral (restrict_measure m fd)
                    (\x. family_sum r1 (\c. gf c x)) =
                  family_sum rs
                   (\r. Cx(e r) *
                        measure_integral (restrict_measure m (ds r))
                          (gf (io r)))`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["ga"; "pf"; "gs"; "gcnt"; "fdm"; "act"; "refl"; "sym"; "trans";
    "compat"; "ginv"; "gsc"; "gmeas"; "jint"; "jbd"; "rcnt"; "io"; "reps";
    "hsr"; "dom"] THEN
  (* the measure space *)
  SUBGOAL_THEN `(fd:A->bool) IN measure_sets m` (LABEL_TAC "fds") THENL
   [USE_THEN "fdm" MP_TAC THEN SIMP_TAC[fundamental_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN fd ==> x IN measure_carrier m`
  (LABEL_TAC "fdc") THENL
   [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
  (* the group and the action *)
  SUBGOAL_THEN `!z:B. z IN gam ==> z IN group_carrier grp`
  (LABEL_TAC "gc") THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id (grp:B group) IN gam /\
    (!z w:B. z IN gam /\ w IN gam ==> group_mul grp z w IN gam)`
  (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "gm")) THENL
   [ASM_SMT_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a c. a IN gam /\ c IN es ==> (tw:B->C->C) a c IN es) /\
    (!c. c IN es ==> (tw:B->C->C) (group_id grp) c = c) /\
    (!a h c. a IN gam /\ h IN gam /\ c IN es
             ==> (tw:B->C->C) (group_mul grp a h) c = tw a (tw h c))`
  (CONJUNCTS_THEN2 (LABEL_TAC "a1")
    (CONJUNCTS_THEN2 (LABEL_TAC "a2") (LABEL_TAC "a3"))) THENL
   [USE_THEN "act" MP_TAC THEN
    REWRITE_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!r:D. r IN rs ==> (hs:D->B->bool) r subgroup_of grp /\ hs r SUBSET gam) /\
    (!r z. r IN rs /\ z IN hs r ==> (z:B) IN gam) /\
    (!r a. r IN rs /\ a IN hs r
           ==> sc ((tw:B->C->C) a ((io:D->C) r)) (io r)) /\
    (!r:D. r IN rs ==> e r = &1 \/ e r = &1 / &2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hsub") (CONJUNCTS_THEN2 (LABEL_TAC "hgam")
    (CONJUNCTS_THEN2 (LABEL_TAC "h10") (LABEL_TAC "e12")))) THENL
   [USE_THEN "hsr" MP_TAC THEN REWRITE_TAC[SUBSET] THEN SMT_TAC[];
    ALL_TAC] THEN
  (* representatives of the cosets *)
  MP_TAC(ISPECL [`grp:B group`; `gam:B->bool`; `rs:D->bool`;
                 `hs:D->B->bool`] LEFT_COSET_REPRESENTATIVES_FAMILY) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ts:D#B->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "t1")
     (CONJUNCTS_THEN2 (LABEL_TAC "t2") (LABEL_TAC "t3")))) THEN
  (* the classes met by ts *)
  MP_TAC(ISPECL
   [`grp:B group`; `gam:B->bool`; `es:C->bool`; `tw:B->C->C`;
    `sc:C->C->bool`; `rs:D->bool`; `io:D->C`; `hs:D->B->bool`; `e:D->real`;
    `ts:D#B->bool`] ORBU_CLASS_FIBRES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fe") (LABEL_TAC "fq")) THEN
  SUBGOAL_THEN
   `!(r:D) (a:B). (r,a) IN ts
          ==> r IN rs /\ a IN gam /\ (io:D->C) r IN es /\
              (tw:B->C->C) a (io r) IN es /\ &0 <= e r`
  (LABEL_TAC "tm") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "t1" (MP_TAC o SPECL [`r:D`; `a:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "fe" (MP_TAC o SPEC `(r:D,a:B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* some system of representatives of the classes *)
  MP_TAC(ISPECL [`es:C->bool`; `sc:C->C->bool`; `{}:C->bool`]
    EQUIVALENCE_REPRESENTATIVES_EXTEND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:C->bool`
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "r0e") (LABEL_TAC "r0r")))) THEN
  (* distinct representatives are inequivalent *)
  SUBGOAL_THEN
   `!r1:C->bool.
        r1 SUBSET es /\ (!c. c IN es ==> ?!d. d IN r1 /\ sc c d)
        ==> !c d. c IN r1 /\ d IN r1 /\ sc c d ==> c = d`
  (LABEL_TAC "ruq") THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET; EXISTS_UNIQUE_THM] THEN
    USE_THEN "refl" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  (* the weighted sums over ts are dominated by jb on fd *)
  SUBGOAL_THEN
   `!(x:A) t. x IN fd /\ FINITE t /\ t SUBSET ts
          ==> sum t (\p:D#B. e (FST p) *
                             norm((gf:C->A->complex)
                                   ((tw:B->C->C) (SND p) ((io:D->C) (FST p)))
                                   x)) <= jb x`
  (LABEL_TAC "pb") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ts:D#B->bool`; `\p:D#B. (tw:B->C->C) (SND p) ((io:D->C) (FST p))`;
      `\p:D#B. (e:D->real) (FST p)`; `es:C->bool`; `sc:C->C->bool`;
      `r0:C->bool`; `\c:C. norm((gf:C->A->complex) c x)`;
      `(jb:A->real) x`] ORBU_WEIGHTED_FIBRE_SUM_LE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `d:C` THEN DISCH_TAC THEN
        USE_THEN "fq" MATCH_MP_TAC THEN
        USE_THEN "r0e" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[NORM_POS_LE];
        REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        USE_THEN "gsc" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        X_GEN_TAC `t':C->bool` THEN STRIP_TAC THEN
        USE_THEN "jbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[SUBSET];
          USE_THEN "ruq" (MP_TAC o SPEC `r0:C->bool`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          UNDISCH_TAC `(t':C->bool) SUBSET r0` THEN
          REWRITE_TAC[SUBSET] THEN MESON_TAC[]]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the summands for the cosets *)
  SUBGOAL_THEN
   `!(r:D) (a:B) (h:B) (x:A).
        r IN rs /\ a IN gam /\ h IN hs r /\ x IN measure_carrier m
        ==> (gf:C->A->complex) ((tw:B->C->C) (group_mul grp a h) ((io:D->C) r))
                               x =
            gf (tw a (io r)) x`
  (LABEL_TAC "ci") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:B) IN gam /\ (io:D->C) r IN es` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hgam" MATCH_MP_TAC THEN EXISTS_TAC `r:D` THEN
        ASM_REWRITE_TAC[];
        USE_THEN "io" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(tw:B->C->C) h ((io:D->C) r) IN es /\ tw a (io r) IN es`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ORBU_USE_THEN "a3" [`a:B`; `h:B`; `(io:D->C) r`] SUBST1_TAC THEN
    USE_THEN "gsc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "compat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "h10" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:D) (z:B) (a:B) (x:A).
        r IN rs /\ z IN gam /\ a IN gam /\ x IN measure_carrier m
        ==> (gf:C->A->complex) ((tw:B->C->C) (group_mul grp z a) ((io:D->C) r))
                               ((act:B->A->A) z x) =
            gf (tw a (io r)) x`
  (LABEL_TAC "ce") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(io:D->C) r IN es` ASSUME_TAC THENL
     [USE_THEN "io" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(tw:B->C->C) a ((io:D->C) r) IN es` ASSUME_TAC THENL
     [USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ORBU_USE_THEN "a3" [`z:B`; `a:B`; `(io:D->C) r`] SUBST1_TAC THEN
    USE_THEN "ginv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:D) (a:B).
        r IN rs /\ a IN gam
        ==> measure_measurable m
             (\x:A. Cx(e r) *
                    (gf:C->A->complex) ((tw:B->C->C) a ((io:D->C) r)) x)`
  (LABEL_TAC "cm") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "gmeas" MATCH_MP_TAC THEN
    USE_THEN "a1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "io" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`grp:B group`; `act:B->A->A`; `m:A measure_space`; `gam:B->bool`;
    `fd:A->bool`; `rs:D->bool`; `hs:D->B->bool`; `ts:D#B->bool`;
    `ds:D->A->bool`;
    `\(r:D) (a:B) (x:A).
        Cx(e r) * (gf:C->A->complex) ((tw:B->C->C) a ((io:D->C) r)) x`]
   FUNDAMENTAL_DOMAIN_UNFOLD_COSETS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `r:D` THEN DISCH_TAC THEN
      ORBU_USE_THEN "hsub" [`r:D`] STRIP_ASSUME_TAC THEN
      ORBU_USE_THEN "dom" [`r:D`] ASSUME_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ci" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ce" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      (* the bound *)
      EXISTS_TAC
       `measure_real_integral (restrict_measure m fd) (jb:A->real)` THEN
      X_GEN_TAC `t:D#B->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_POS_MONO THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL
         [`m:A measure_space`;
          `\(p:D#B) (x:A).
             Cx(e (FST p)) *
             (gf:C->A->complex) ((tw:B->C->C) (SND p) ((io:D->C) (FST p))) x`;
          `t:D#B->bool`] MEASURE_MEASURABLE_SUM_NORM) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
        MAP_EVERY X_GEN_TAC [`r:D`; `a:B`] THEN DISCH_TAC THEN
        USE_THEN "cm" MATCH_MP_TAC THEN
        USE_THEN "t1" MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
        USE_THEN "fds" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE];
          USE_THEN "pb" (MP_TAC o SPECL [`x:A`; `t:D#B->bool`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= b ==> x <= b`) THEN
          MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
          MAP_EVERY X_GEN_TAC [`r:D`; `a:B`] THEN DISCH_TAC THEN
          REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL] THEN
          USE_THEN "tm" (MP_TAC o SPECL [`r:D`; `a:B`]) THEN
          ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; SIMP_TAC[]]]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "us")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "eq")))) THEN
  (* the terms *)
  SUBGOAL_THEN
   `!r:D. r IN rs
          ==> measure_integral (restrict_measure m (ds r))
               (\x:A. Cx(e r) *
                      (gf:C->A->complex)
                        ((tw:B->C->C) (group_id grp) ((io:D->C) r)) x) =
              Cx(e r) *
              measure_integral (restrict_measure m (ds r)) (gf (io r))`
  (LABEL_TAC "vq") THENL
   [X_GEN_TAC `r:D` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(tw:B->C->C) (group_id grp) ((io:D->C) r) = io r`
    SUBST1_TAC THENL
     [USE_THEN "a2" MATCH_MP_TAC THEN USE_THEN "io" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `family_summable rs
     (\r:D. Cx(e r) *
            measure_integral (restrict_measure m (ds r))
              ((gf:C->A->complex) ((io:D->C) r)))`
  (LABEL_TAC "us2") THENL
   [MATCH_MP_TAC USUMMABLE_EQ THEN
    EXISTS_TAC
     `\r:D. measure_integral (restrict_measure m (ds r))
             (\x:A. Cx(e r) *
                    (gf:C->A->complex)
                      ((tw:B->C->C) (group_id grp) ((io:D->C) r)) x)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "us2" MP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `&2 * b` THEN
    X_GEN_TAC `t:D->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:D->bool`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &2 * y ==> y <= b ==> x <= &2 * b`) THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:D` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    USE_THEN "e12" (MP_TAC o SPEC `r:D`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(ISPEC
     `measure_integral (restrict_measure m ((ds:D->A->bool) r))
        ((gf:C->A->complex) ((io:D->C) r))` NORM_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `r1:C->bool` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure m fd)
     (\x:A. family_sum ts
             (\p:D#B. Cx(e (FST p)) *
                      (gf:C->A->complex)
                        ((tw:B->C->C) (SND p) ((io:D->C) (FST p))) x))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`restrict_measure (m:A measure_space) fd`;
      `\x:A. family_sum r1 (\c:C. (gf:C->A->complex) c x)`;
      `\x:A. family_sum ts
              (\p:D#B. Cx(e (FST p)) *
                       (gf:C->A->complex)
                         ((tw:B->C->C) (SND p) ((io:D->C) (FST p))) x)`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    USE_THEN "fds" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ts:D#B->bool`; `\p:D#B. (tw:B->C->C) (SND p) ((io:D->C) (FST p))`;
      `\p:D#B. (e:D->real) (FST p)`; `es:C->bool`; `sc:C->C->bool`;
      `r1:C->bool`; `\c:C. (gf:C->A->complex) c x`]
     ORBU_WEIGHTED_FIBRE_USUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `d:C` THEN DISCH_TAC THEN
      USE_THEN "fq" MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
      REPEAT STRIP_TAC THEN USE_THEN "gsc" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
      EXISTS_TAC `(jb:A->real) x` THEN
      X_GEN_TAC `t:C->bool` THEN STRIP_TAC THEN
      USE_THEN "jbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET];
        USE_THEN "ruq" (MP_TAC o SPEC `r1:C->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(t:C->bool) SUBSET r1` THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[]]];
    USE_THEN "eq" SUBST1_TAC THEN MATCH_MP_TAC USUM_EQ THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 3. The adelic setting: scalar matrices, the adelic groups, the       *)
(* kernel as an unordered sum, joint continuity of the summands, the         *)
(* central step, and the general unfolding theorem ORBU_UNFOLD_GENERAL.      *)
(* Matrix products are written with the group operations of                  *)
(* general_linear_group (ORBU_GL_MUL, ORBU_GL_INV convert).                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Scalar matrices. The first two lemmas are copies of                       *)
(* CONTINUOUS_MAP_RING_MATRIX_SCALAR and                                     *)
(* CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR of FLT/ltheckechar.ml, which      *)
(* is not under the needs lines of this file (62 more files). (The inverse   *)
(* of a scalar matrix: ORBI_MATRIX_INV_SCALAR of                             *)
(* FLT/cbd_orb_integrable.ml.)                                               *)
(* ------------------------------------------------------------------------- *)

let ORBU_CONTINUOUS_MAP_RING_MATRIX_SCALAR = prove
 (`!(r:A ring) (top:A topology) (top':B topology) (h:B->A).
        topspace top = ring_carrier r /\
        (!x. x IN topspace top' ==> ring_unit r (h x)) /\
        continuous_map (top',top) h /\
        continuous_map (top',top) (\x. ring_inv r (h x))
        ==> continuous_map (top',general_linear_topology r top)
              (\x. ring_matrix_scalar r (h x):A^N^N)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
    ASM_CASES_TAC `i:num = j` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0; ETA_AX];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:B. if (i:num) = j then ring_inv r ((h:B->A) x) else ring_0 r` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ORBI_MATRIX_INV_SCALAR;
                   RING_MATRIX_SCALAR_COMPONENT];
      ASM_CASES_TAC `i:num = j` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0]]]);;

let ORBU_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (idele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (ring_matrix_scalar (adele_ring k):
              orbu_adele->orbu_adele^N^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
    `idele_topology (k:A ring)`; `\x:orbu_adele. x`]
   ORBU_CONTINUOUS_MAP_RING_MATRIX_SCALAR) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               CONTINUOUS_MAP_IDELE_INCLUSION; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring (k:A ring)) =
    (\x. x) o group_inv (unit_group(adele_ring k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
  SIMP_TAC[topological_group]);;

(* Scalar matrices in the group GL_N(r): a central subgroup, the image of    *)
(* the units.                                                                *)

let ORBU_SCALAR_FACTS = prove
 (`!(r:A ring).
     (!c. ring_unit r c
          ==> ring_matrix_scalar r c:A^N^N IN
              group_carrier(general_linear_group r)) /\
     ring_matrix_scalar r (ring_1 r):A^N^N =
     group_id(general_linear_group r) /\
     (!c d. ring_unit r c /\ ring_unit r d
            ==> ring_matrix_scalar r (ring_mul r c d):A^N^N =
                group_mul (general_linear_group r)
                  (ring_matrix_scalar r c) (ring_matrix_scalar r d)) /\
     (!c. ring_unit r c
          ==> ring_matrix_scalar r (ring_inv r c):A^N^N =
              group_inv (general_linear_group r) (ring_matrix_scalar r c)) /\
     (!c (x:A^N^N).
        ring_unit r c /\ x IN group_carrier(general_linear_group r)
        ==> group_mul (general_linear_group r) (ring_matrix_scalar r c) x =
            group_mul (general_linear_group r) x (ring_matrix_scalar r c)) /\
     (!c d. ring_matrix_scalar r c:A^N^N = ring_matrix_scalar r d <=>
            c = d)`,
  GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  REWRITE_TAC[ORBU_GL_ID; ORBU_GL_MUL; ORBU_GL_INV; RING_MATRIX_SCALAR_1] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER];
    SIMP_TAC[ORBI_MATRIX_INV_SCALAR];
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL; RING_UNIT_IN_CARRIER];
    REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:A^N^N. m$1$1`) THEN
    REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_GE_1; LE_REFL]]);;

(* Composition of continuous maps written with a bound variable.             *)

let ORBU_CONTINUOUS_MAP_COMPOSE = prove
 (`!(t2:B topology) (fa:A->B) (fb:B->C) (t1:A topology) (t3:C topology) fc.
        continuous_map (t1,t2) fa /\ continuous_map (t2,t3) fb /\
        (!x. fc x = fb(fa x))
        ==> continuous_map (t1,t3) fc`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(fc:A->C) = (fb:B->C) o (fa:A->B)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `t2:B topology` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic groups of a number field.                                      *)
(* ------------------------------------------------------------------------- *)

let ORBU_ADELE_FACTS = prove
 (`!(k:A ring).
     number_field k
     ==> haar_measure (general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group) (general_linear_topology
         (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology)
           (@m:(orbu_adele^2^2)measure_space. haar_measure
             (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
                 /\
         second_countable (general_linear_topology (adele_ring (k:A ring))
           (adele_topology k):(orbu_adele^2^2)topology) /\
         topological_group (general_linear_group(adele_ring
           (k:A ring)):(orbu_adele^2^2)group)
             (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k):(orbu_adele^2^2)topology) /\
         group_monomorphism ((general_linear_group (k:A ring):(A^2^2)group),
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group))
             (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) /\
         ring_homomorphism (k,adele_ring (k:A ring)) (adele_map k) /\
         continuous_map (idele_topology (k:A ring),(general_linear_topology
           (adele_ring (k:A ring)) (adele_topology
             k):(orbu_adele^2^2)topology)) (ring_matrix_scalar
               (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GL2_ADELE_RING THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ORBU_CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel over a set e0 of rational matrices is the unordered sum of its *)
(* summands over the adelic images of e0.                                    *)
(* ------------------------------------------------------------------------- *)

let ORBU_KERNEL_USUMS = prove
 (`!(k:A ring) (e0:A^2^2->bool) (f:orbu_adele^2^2->complex) x y.
     number_field k /\
     (?c. compact_in (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology) c /\ !x. ~(x IN c) ==> f x
         = Cx(&0)) /\
     e0 SUBSET group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     x IN group_carrier (general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group) /\ y IN group_carrier
         (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
     ==> ((\m. f(group_mul (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group)
              (group_mul (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  (group_inv (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group) x) m) y))
          family_sums (adelic_kernel_on k e0 f x y))
          (IMAGE (ring_matrix_map (adele_map
  (k:A ring)):A^2^2->orbu_adele^2^2) e0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `cs:orbu_adele^2^2->bool` STRIP_ASSUME_TAC)
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!q q':A^2^2. q IN e0 /\ q' IN e0 /\ (ring_matrix_map
     (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) q =
       (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) q' ==> q
         = q'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `adele_ring (k:A ring)`; `adele_map (k:A ring)`]
     RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP] THEN
    UNDISCH_TAC `(e0:A^2^2->bool) SUBSET group_carrier
      (general_linear_group (k:A ring):(A^2^2)group)` THEN
    REWRITE_TAC[SUBSET; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun inj -> REWRITE_TAC[MATCH_MP
   (ISPECL [`(ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)`;
     `e0:A^2^2->bool`] FAMILY_SUMS_REINDEX) inj]) THEN
  REWRITE_TAC[o_DEF; adelic_kernel_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ORBU_GL_INV; ORBU_GL_MUL] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC USUMS_FINITE_SUPPORT THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_VEC_0] THEN
    UNDISCH_TAC `(e0:A^2^2->bool) SUBSET group_carrier
      (general_linear_group (k:A ring):(A^2^2)group)` THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{q:A^2^2 | q IN group_carrier (general_linear_group
       (k:A ring):(A^2^2)group) /\
                 ring_matrix_mul (adele_ring (k:A ring))
                  (ring_matrix_mul (adele_ring (k:A ring))
                     (ring_matrix_inv (adele_ring (k:A ring)) x)
                       ((ring_matrix_map (adele_map
                         (k:A ring)):A^2^2->orbu_adele^2^2) q)) y IN
                 (cs:orbu_adele^2^2->bool)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADELE_GL2_GLOBAL_POINTS_COMPACT_FINITE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Joint continuity of the summands in the matrix and the idele.             *)
(* ------------------------------------------------------------------------- *)

let ORBU_SUMMAND_CONTINUOUS = prove
 (`!(k:A ring) chi (f:orbu_adele^2^2->complex) sgm m.
     number_field k /\
     continuous_map (idele_topology (k:A ring),euclidean) chi /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology),euclidean) f /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology),(general_linear_topology
         (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology))
           sgm /\
     m IN group_carrier (general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group)
     ==> continuous_map (prod_topology (general_linear_topology
       (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology)
         (idele_topology (k:A ring)),euclidean)
           (\p. chi (SND p) *
                f(group_mul (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                   (group_mul (general_linear_group(adele_ring
                     (k:A ring)):(orbu_adele^2^2)group)
                       (group_inv (general_linear_group(adele_ring
                         (k:A ring)):(orbu_adele^2^2)group) (FST p)) m)
                   (sgm(group_mul (general_linear_group(adele_ring
                     (k:A ring)):(orbu_adele^2^2)group)
                       ((ring_matrix_scalar (adele_ring
                         (k:A ring)):orbu_adele->orbu_adele^2^2) (SND p))
                           (FST p)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBU_ADELE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `pt = prod_topology (general_linear_topology
    (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology)
      (idele_topology (k:A ring))` THEN
  SUBGOAL_THEN
   `continuous_map (pt,(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):(orbu_adele^2^2)topology))
       (FST:orbu_adele^2^2#orbu_adele->orbu_adele^2^2) /\
    continuous_map (pt,idele_topology (k:A ring))
      (SND:orbu_adele^2^2#orbu_adele->orbu_adele)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pt" THEN REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (pt,(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):(orbu_adele^2^2)topology))
     (\p:orbu_adele^2^2#orbu_adele. (ring_matrix_scalar
       (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) (SND p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`idele_topology (k:A ring)`; `SND:orbu_adele^2^2#orbu_adele->orbu_adele`;
       `(ring_matrix_scalar (adele_ring (k:A
         ring)):orbu_adele->orbu_adele^2^2)`]
    ORBU_CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (pt,(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):(orbu_adele^2^2)topology))
     (\p:orbu_adele^2^2#orbu_adele. group_mul
       (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
         ((ring_matrix_scalar (adele_ring (k:A
           ring)):orbu_adele->orbu_adele^2^2) (SND p)) (FST p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (pt,(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):(orbu_adele^2^2)topology))
     (\p:orbu_adele^2^2#orbu_adele.
        (sgm:orbu_adele^2^2->orbu_adele^2^2)
        (group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) (SND p)) (FST p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`(general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology)`;
      `\p:orbu_adele^2^2#orbu_adele. group_mul
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
          ((ring_matrix_scalar (adele_ring (k:A
            ring)):orbu_adele->orbu_adele^2^2) (SND p)) (FST p)`;
      `sgm:orbu_adele^2^2->orbu_adele^2^2`]
    ORBU_CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (pt,(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):(orbu_adele^2^2)topology))
     (\p:orbu_adele^2^2#orbu_adele. group_inv
       (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
         (FST p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (pt,(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):(orbu_adele^2^2)topology))
     (\p:orbu_adele^2^2#orbu_adele.
        group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            (group_inv (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group) (FST p)) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (pt,(general_linear_topology (adele_ring (k:A ring))
     (adele_topology k):(orbu_adele^2^2)topology))
     (\p:orbu_adele^2^2#orbu_adele.
        group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
          (group_mul (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group)
              (group_inv (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group) (FST p)) m)
          ((sgm:orbu_adele^2^2->orbu_adele^2^2)
           (group_mul (general_linear_group(adele_ring
             (k:A ring)):(orbu_adele^2^2)group)
               ((ring_matrix_scalar (adele_ring
                 (k:A ring)):orbu_adele->orbu_adele^2^2) (SND p)) (FST p))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`idele_topology (k:A ring)`; `SND:orbu_adele^2^2#orbu_adele->orbu_adele`;
      `chi:orbu_adele->complex`]
    ORBU_CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL
     [`(general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology)`;
      `\p:orbu_adele^2^2#orbu_adele.
        group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
          (group_mul (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group)
              (group_inv (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group) (FST p)) m)
          ((sgm:orbu_adele^2^2->orbu_adele^2^2)
           (group_mul (general_linear_group(adele_ring
             (k:A ring)):(orbu_adele^2^2)group)
               ((ring_matrix_scalar (adele_ring
                 (k:A ring)):orbu_adele->orbu_adele^2^2) (SND p)) (FST p)))`;
      `f:orbu_adele^2^2->complex`]
    ORBU_CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The central step, for a fixed matrix x: the integral over a fundamental   *)
(* domain omega of the principal ideles of the kernel, with the character    *)
(* cut off to (principal ideles) v, is the sum over representatives d of the *)
(* adelic images of e0 modulo the scalars of the principal ideles in v of    *)
(* the integrals over v; with integrability, summability and the bound of    *)
(* the partial sums of the norms by the integral over omega of the kernel of *)
(* the norms. The twist sgm of the matrices goes with the map sgz of the     *)
(* ideles (sgm of a scalar matrix is the scalar matrix of sgz).              *)
(* ------------------------------------------------------------------------- *)

let ORBU_CENTRE_STEP = prove
 (`!(k:A ring) nuz omega chi (f:orbu_adele^2^2->complex) v (e0:A^2^2->bool)
    sgm sgz x r1.
     number_field k /\
     haar_measure (unit_group(adele_ring (k:A ring)))
       (idele_topology (k:A ring)) nuz /\
     fundamental_domain (principal_ideles (k:A ring))
       (ring_mul (adele_ring (k:A ring))) nuz omega /\
     continuous_map (idele_topology (k:A ring),euclidean) chi /\
     (!a z. a IN principal_ideles (k:A ring) /\ ring_unit
       (adele_ring (k:A ring)) z
            ==> chi(ring_mul (adele_ring (k:A ring)) a z) = chi z) /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology),euclidean) f /\
     (?c. compact_in (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology) c /\ !x. ~(x IN c) ==> f x
         = Cx(&0)) /\
     v subgroup_of unit_group(adele_ring (k:A ring)) /\ open_in
       (idele_topology (k:A ring)) v /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology),(general_linear_topology
         (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology))
           sgm /\
     group_homomorphism ((general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group),(general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group)) sgm /\
     group_homomorphism (unit_group(adele_ring (k:A ring)),
       unit_group(adele_ring (k:A ring))) sgz /\
     (!z. ring_unit (adele_ring (k:A ring)) z ==>
       sgm((ring_matrix_scalar (adele_ring (k:A
         ring)):orbu_adele->orbu_adele^2^2) z) =
           (ring_matrix_scalar (adele_ring (k:A
             ring)):orbu_adele->orbu_adele^2^2) (sgz z)) /\
     (!z. z IN principal_ideles (k:A ring) /\
       ~(z = ring_1 (adele_ring (k:A ring)))
          ==> ~(sgz z = ring_1 (adele_ring (k:A ring)))) /\
     (!a. a IN principal_ideles (k:A ring) /\ a IN v ==> sgz a IN
       principal_ideles (k:A ring) /\ sgz a IN v) /\
     (!b. b IN principal_ideles (k:A ring) /\ b IN v
          ==> ?a. a IN principal_ideles (k:A ring) /\ a IN v /\ sgz a = b) /\
     e0 SUBSET group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     (!a c. a IN principal_ideles (k:A ring) /\ c IN e0
            ==> ?c'. c' IN e0 /\ group_mul (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)
                (group_inv (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                    ((ring_matrix_scalar (adele_ring
                      (k:A ring)):orbu_adele->orbu_adele^2^2)
                        ((sgz:orbu_adele->orbu_adele) (a))))
                          ((ring_matrix_map (adele_map
                            (k:A ring)):A^2^2->orbu_adele^2^2) c) =
                              (ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) c')
                              /\
     x IN group_carrier (general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group) /\
     measure_integrable (restrict_measure nuz omega)
       (\z. Cx(norm((chi:orbu_adele->complex) z)) * adelic_kernel_on (k:A ring)
         (e0:A^2^2->bool) (\y. Cx(norm((f:orbu_adele^2^2->complex) y))) x
           ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
             (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group)
                 ((ring_matrix_scalar (adele_ring
                   (k:A ring)):orbu_adele->orbu_adele^2^2) z) x))) /\
     r1 SUBSET IMAGE (ring_matrix_map (adele_map
       (k:A ring)):A^2^2->orbu_adele^2^2) e0 /\
     (!c. c IN IMAGE (ring_matrix_map (adele_map
       (k:A ring)):A^2^2->orbu_adele^2^2) e0
          ==> ?!d. d IN r1 /\
                   ?b. b IN principal_ideles (k:A ring) /\ b IN v /\
                       c = group_mul (general_linear_group(adele_ring
                         (k:A ring)):(orbu_adele^2^2)group)
                           ((ring_matrix_scalar
                             (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) b) d)
     ==> (!d. d IN r1
              ==> measure_integrable (restrict_measure nuz v)
                    (\z. (chi:orbu_adele->complex) z *
                      (f:orbu_adele^2^2->complex)(group_mul
                        (general_linear_group(adele_ring
                          (k:A ring)):(orbu_adele^2^2)group)
                            (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x) (d))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))) /\
         family_summable r1
          (\d. measure_integral (restrict_measure nuz v)
            (\z. (chi:orbu_adele->complex) z *
              (f:orbu_adele^2^2->complex)(group_mul
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                    (group_mul (general_linear_group(adele_ring
                      (k:A ring)):(orbu_adele^2^2)group)
                        (group_inv (general_linear_group(adele_ring
                          (k:A ring)):(orbu_adele^2^2)group) x) (d))
                            ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))) /\
         (!t. FINITE t /\ t SUBSET r1
              ==> sum t (\d. norm(measure_integral (restrict_measure nuz v)
                                   (\z. (chi:orbu_adele->complex) z *
                              (f:orbu_adele^2^2->complex)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x) (d))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))))
                  <= Re(measure_integral (restrict_measure nuz omega)
                         (\z. Cx(norm((chi:orbu_adele->complex) z)) *
                           adelic_kernel_on (k:A ring) (e0:A^2^2->bool)
                             (\y. Cx(norm((f:orbu_adele^2^2->complex) y))) x
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))) /\
         !chi'. (!z. ring_unit (adele_ring (k:A ring)) z
                     ==> chi' z = if z IN group_setmul
                       (unit_group(adele_ring (k:A ring)))
                         (principal_ideles (k:A ring)) v
                                  then chi z else Cx(&0))
                ==> measure_integral (restrict_measure nuz omega)
                      (\z. chi' z * adelic_kernel_on (k:A ring)
                        (e0:A^2^2->bool) (f:orbu_adele^2^2->complex) x
                          ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                            (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))) =
                    family_sum r1
                     (\d. measure_integral (restrict_measure nuz v)
                            (\z. (chi:orbu_adele->complex) z *
                              (f:orbu_adele^2^2->complex)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x) (d))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x)))))`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["nf"; "hz"; "fo"; "chc"; "chi"; "fc"; "fs"; "vs"; "vo"; "sc"; "sh";
    "zh"; "sz"; "zi"; "p2"; "p3"; "es"; "st"; "x"; "kn"; "r1e"; "rep"] THEN
  (* the adelic groups, scalar matrices, the measure of the ideles *)
  MP_TAC(SPEC `k:A ring` ORBU_ADELE_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["hg"; "sct"; "tg"; "mono"; "ah"; "scc"] THEN
  MP_TAC(ISPEC `adele_ring (k:A ring)` (INST_TYPE [`:2`,`:N`]
    ORBU_SCALAR_FACTS)) THEN
  ORBU_LABEL_CONJ_TAC ["s1"; "s2"; "s3"; "s4"; "s5"; "s6"] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `idele_topology
    (k:A ring)`; `nuz:(orbu_adele)measure_space`]
    HAAR_MEASURE_SECOND_COUNTABLE_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "zsf" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "zcg" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "zop" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "zli" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!z. z IN measure_carrier (nuz:(orbu_adele)measure_space) <=>
        ring_unit (adele_ring (k:A ring)) z`
  (LABEL_TAC "zu") THENL
   [USE_THEN "zcg" (fun th -> REWRITE_TAC[th; UNIT_GROUP; IN_ELIM_THM]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN omega ==> ring_unit (adele_ring (k:A ring)) z`
    (LABEL_TAC "ou") THENL
   [USE_THEN "zu" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "fo" MP_TAC THEN REWRITE_TAC[fundamental_domain] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  (* the subgroups of the ideles, in terms of the ring *)
  SUBGOAL_THEN
   `(!z. z IN v ==> ring_unit (adele_ring (k:A ring)) z) /\ ring_1
     (adele_ring (k:A ring)) IN v /\
    (!z. z IN v ==> ring_inv (adele_ring (k:A ring)) z IN v) /\
    (!z w. z IN v /\ w IN v ==> ring_mul (adele_ring (k:A ring)) z w IN v)`
  (ORBU_LABELS_TAC ["v1"; "v2"; "v3"; "v4"]) THENL
   [USE_THEN "vs" MP_TAC THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN principal_ideles (k:A ring) ==> ring_unit (adele_ring (k:A ring))
     z) /\ ring_1 (adele_ring (k:A ring)) IN principal_ideles (k:A ring) /\
    (!z. z IN principal_ideles (k:A ring) ==> ring_inv (adele_ring (k:A ring))
      z IN principal_ideles (k:A ring)) /\
    (!z w. z IN principal_ideles (k:A ring) /\ w IN principal_ideles (k:A ring)
      ==> ring_mul (adele_ring (k:A ring)) z w IN principal_ideles (k:A ring))`
  (ORBU_LABELS_TAC ["q1"; "q2"; "q3"; "q4"]) THENL
   [MP_TAC(SPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. ring_unit (adele_ring (k:A ring)) z ==> ring_unit
     (adele_ring (k:A ring)) ((sgz:orbu_adele->orbu_adele) z)) /\
    (sgz:orbu_adele->orbu_adele) (ring_1 (adele_ring (k:A ring))) = ring_1
      (adele_ring (k:A ring)) /\
    (!z. ring_unit (adele_ring (k:A ring)) z
         ==> (sgz:orbu_adele->orbu_adele)(ring_inv (adele_ring (k:A ring)) z) =
           ring_inv (adele_ring (k:A ring)) (sgz z)) /\
    (!z w. ring_unit (adele_ring (k:A ring)) z /\ ring_unit
      (adele_ring (k:A ring)) w
           ==> (sgz:orbu_adele->orbu_adele)(ring_mul (adele_ring (k:A ring)) z
             w) =
               ring_mul (adele_ring (k:A ring)) (sgz z) (sgz w))`
  (ORBU_LABELS_TAC ["z1"; "z2"; "z3"; "z4"]) THENL
   [USE_THEN "zh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier (general_linear_group(adele_ring
     (k:A ring)):(orbu_adele^2^2)group) ==>
       (sgm:orbu_adele^2^2->orbu_adele^2^2) y IN group_carrier
         (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group))
           /\
    (!y w. y IN group_carrier (general_linear_group(adele_ring
      (k:A ring)):(orbu_adele^2^2)group) /\ w IN group_carrier
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
           ==> (sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
             (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group) y w) =
               group_mul (general_linear_group(adele_ring
                 (k:A ring)):(orbu_adele^2^2)group) (sgm y) (sgm w))`
  (ORBU_LABELS_TAC ["m1"; "m2"]) THENL
   [USE_THEN "sh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN IMAGE (ring_matrix_map (adele_map
     (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) ==> c IN group_carrier
       (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
  (LABEL_TAC "ec") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN USE_THEN "mono" MP_TAC THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    USE_THEN "es" MP_TAC THEN REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. ring_unit (adele_ring (k:A ring)) z
        ==> group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x IN group_carrier
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group) /\
            (sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
              (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  ((ring_matrix_scalar (adele_ring
                    (k:A ring)):orbu_adele->orbu_adele^2^2) z) x) IN
                      group_carrier (general_linear_group(adele_ring
                        (k:A ring)):(orbu_adele^2^2)group)`
  (LABEL_TAC "yz") THENL
   [X_GEN_TAC `z:orbu_adele` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "m1" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  (* the two forms of the relation between the representatives *)
  SUBGOAL_THEN
   `!c d:orbu_adele^2^2.
        (?a. a IN principal_ideles (k:A ring) INTER v /\ c = group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            (group_inv (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)
                ((ring_matrix_scalar (adele_ring
                  (k:A ring)):orbu_adele->orbu_adele^2^2)
                    ((sgz:orbu_adele->orbu_adele) (a)))) d) <=>
        (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) b) d)`
  (LABEL_TAC "rel") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTER] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:orbu_adele` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_inv (adele_ring (k:A ring))
        ((sgz:orbu_adele->orbu_adele) a)` THEN
      SUBGOAL_THEN `(sgz:orbu_adele->orbu_adele) a IN principal_ideles
        (k:A ring) /\ sgz a IN v` STRIP_ASSUME_TAC THENL
       [USE_THEN "p2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
        ((sgz:orbu_adele->orbu_adele) a)` ASSUME_TAC THENL
       [USE_THEN "v1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "v3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ORBU_USE_THEN "s4" [`(sgz:orbu_adele->orbu_adele) a`] SUBST1_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(X_CHOOSE_THEN `b:orbu_adele` STRIP_ASSUME_TAC) THEN
      USE_THEN "p3" (MP_TAC o SPEC `b:orbu_adele`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:orbu_adele` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_inv (adele_ring (k:A ring)) (a:orbu_adele)` THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a /\ ring_unit
        (adele_ring (k:A ring)) b`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "v1" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "v3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ORBU_USE_THEN "z3" [`a:orbu_adele`] SUBST1_TAC THEN
        UNDISCH_THEN `(sgz:orbu_adele->orbu_adele) a = b` SUBST1_TAC THEN
        ORBU_USE_THEN "s4" [`b:orbu_adele`] SUBST1_TAC THEN
        SUBGOAL_THEN
         `group_inv (general_linear_group(adele_ring
           (k:A ring)):(orbu_adele^2^2)group)
             (group_inv (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group)
                 ((ring_matrix_scalar (adele_ring
                   (k:A ring)):orbu_adele->orbu_adele^2^2) b)) =
                     (ring_matrix_scalar (adele_ring
                       (k:A ring)):orbu_adele->orbu_adele^2^2) b`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_INV_INV THEN USE_THEN "s1" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]]];
    ALL_TAC] THEN
  (* the lemma *)
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `ring_mul (adele_ring (k:A ring))`;
     `nuz:(orbu_adele)measure_space`;
    `principal_ideles (k:A ring)`; `omega:orbu_adele->bool`; `principal_ideles
      (k:A ring) INTER v`; `v:orbu_adele->bool`;
    `IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
      (e0:A^2^2->bool)`;
    `\(a:orbu_adele) (c:orbu_adele^2^2). group_mul
      (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
        (group_inv (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2)
                ((sgz:orbu_adele->orbu_adele) (a)))) c`;
    `r1:orbu_adele^2^2->bool`;
    `\(c:orbu_adele^2^2) (z:orbu_adele). (chi:orbu_adele->complex) z *
      (f:orbu_adele^2^2->complex)(group_mul (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group) (group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            (group_inv (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group) x) (c))
                ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                  (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group)
                      ((ring_matrix_scalar (adele_ring
                        (k:A ring)):orbu_adele->orbu_adele^2^2) z) x)))`;
    `\z:orbu_adele. (chi:orbu_adele->complex) z * adelic_kernel_on (k:A ring)
      (e0:A^2^2->bool) (f:orbu_adele^2^2->complex) x
        ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x))`;
    `\z:orbu_adele. Re(Cx(norm((chi:orbu_adele->complex) z)) * adelic_kernel_on
      (k:A ring) (e0:A^2^2->bool) (\y. Cx(norm((f:orbu_adele^2^2->complex) y)))
        x ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x)))`]
   FUNDAMENTAL_DOMAIN_UNFOLD_FREE_CUTOFF_ALL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(* 1: the ideles act on themselves *)
      USE_THEN "zcg" SUBST1_TAC THEN
      REWRITE_TAC[GSYM ORBU_UG_MUL; GROUP_ACTION_GROUP_TRANSLATION];
      (* 2: invariance of the measure *)
      USE_THEN "zli" MP_TAC THEN REWRITE_TAC[left_invariant_measure] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[CONJUNCT1 th] THEN MP_TAC(CONJUNCT2 th)) THEN
      REWRITE_TAC[ORBU_UG_MUL];
      (* 3, 4, 5 *)
      MATCH_MP_TAC PRINCIPAL_IDELES_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC COUNTABLE_PRINCIPAL_IDELES THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      (* 6, 7, 8 *)
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN CONJ_TAC THENL
       [MATCH_MP_TAC PRINCIPAL_IDELES_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[INTER_SUBSET];
      USE_THEN "zop" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      (* 9: a z in v iff a in v *)
      MAP_EVERY X_GEN_TAC [`a:orbu_adele`; `z:orbu_adele`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a /\ ring_unit
        (adele_ring (k:A ring)) z`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "q1" MATCH_MP_TAC; USE_THEN "v1" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `a = ring_mul (adele_ring (k:A ring))
           (ring_mul (adele_ring (k:A ring)) a z)
             (ring_inv (adele_ring (k:A ring)) z)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RINV;
                       RING_MUL_RID; RING_UNIT_IN_CARRIER];
          USE_THEN "v4" MATCH_MP_TAC THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            USE_THEN "v3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
        USE_THEN "v4" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      (* 10: countably many matrices *)
      MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
        THEN CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_GL2_NUMBER_FIELD THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      (* 11: the action on the matrices *)
      REWRITE_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
      MP_TAC(SPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
      REWRITE_TAC[ORBU_UG_ID; ORBU_UG_MUL] THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`a:orbu_adele`; `c:orbu_adele^2^2`] THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC)) THEN
        USE_THEN "st" (MP_TAC o SPECL [`a:orbu_adele`; `q:A^2^2`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        X_GEN_TAC `c:orbu_adele^2^2` THEN DISCH_TAC THEN
        USE_THEN "z2" SUBST1_TAC THEN USE_THEN "s2" SUBST1_TAC THEN
        REWRITE_TAC[GROUP_INV_ID] THEN MATCH_MP_TAC GROUP_MUL_LID THEN
        USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`a:orbu_adele`; `b:orbu_adele`;
          `c:orbu_adele^2^2`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a /\ ring_unit
          (adele_ring (k:A ring)) b`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "q1" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_unit (adele_ring (k:A ring)) ((sgz:orbu_adele->orbu_adele) a) /\
           ring_unit (adele_ring (k:A ring)) ((sgz:orbu_adele->orbu_adele) b)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "z1" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        ORBU_USE_THEN "z4" [`a:orbu_adele`; `b:orbu_adele`] SUBST1_TAC THEN
        ORBU_USE_THEN "s3" [`(sgz:orbu_adele->orbu_adele) a`;
          `(sgz:orbu_adele->orbu_adele) b`] SUBST1_TAC THEN
        SUBGOAL_THEN
         `(ring_matrix_scalar (adele_ring (k:A
           ring)):orbu_adele->orbu_adele^2^2) ((sgz:orbu_adele->orbu_adele) a)
             IN group_carrier (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group) /\
          (ring_matrix_scalar (adele_ring (k:A
            ring)):orbu_adele->orbu_adele^2^2) ((sgz:orbu_adele->orbu_adele) b)
              IN group_carrier (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group) /\
          (c:orbu_adele^2^2) IN group_carrier
            (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)`
        STRIP_ASSUME_TAC THENL
         [REPEAT CONJ_TAC THENL
           [USE_THEN "s1" MATCH_MP_TAC; USE_THEN "s1" MATCH_MP_TAC;
            USE_THEN "ec" MATCH_MP_TAC] THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        ORBU_USE_THEN "s5" [`(sgz:orbu_adele->orbu_adele) a`;
          `(ring_matrix_scalar (adele_ring (k:A
            ring)):orbu_adele->orbu_adele^2^2)
              ((sgz:orbu_adele->orbu_adele) b)`] MP_TAC THEN
        ABBREV_TAC `sa = (ring_matrix_scalar
          (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
            ((sgz:orbu_adele->orbu_adele) a)` THEN
        ABBREV_TAC `sb = (ring_matrix_scalar
          (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
            ((sgz:orbu_adele->orbu_adele) b)` THEN
        ABBREV_TAC `gl = (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)` THEN
        GROUP_TAC];
      (* 12: the action is free *)
      MAP_EVERY X_GEN_TAC [`a:orbu_adele`; `c:orbu_adele^2^2`] THEN STRIP_TAC
        THEN
      REWRITE_TAC[ORBU_UG_ID] THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a` ASSUME_TAC THENL
       [USE_THEN "q1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
         ((sgz:orbu_adele->orbu_adele) a) IN group_carrier
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             /\
        (c:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "s1" MATCH_MP_TAC THEN USE_THEN "z1" MATCH_MP_TAC;
          USE_THEN "ec" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      ORBU_USE_THEN "zi" [`a:orbu_adele`] MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "s6" (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
      USE_THEN "s2" SUBST1_TAC THEN
      UNDISCH_TAC `group_mul (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group) (group_inv
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2)
                ((sgz:orbu_adele->orbu_adele) (a)))) c = c` THEN
      ABBREV_TAC `sa = (ring_matrix_scalar (adele_ring
        (k:A ring)):orbu_adele->orbu_adele^2^2)
          ((sgz:orbu_adele->orbu_adele) a)` THEN
      ABBREV_TAC `gl = (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group)` THEN
      GROUP_TAC;
      (* 13: invariance of the summands *)
      MAP_EVERY X_GEN_TAC [`a:orbu_adele`; `c:orbu_adele^2^2`; `z:orbu_adele`]
        THEN
      USE_THEN "zu" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a` ASSUME_TAC THENL
       [USE_THEN "q1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
        ((sgz:orbu_adele->orbu_adele) a)` ASSUME_TAC THENL
       [USE_THEN "z1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      BINOP_TAC THENL
       [USE_THEN "chi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      AP_TERM_TAC THEN
      SUBGOAL_THEN
       `(ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
         a IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):(orbu_adele^2^2)group) /\
        (ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
          z IN group_carrier (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group) /\
        (ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
          ((sgz:orbu_adele->orbu_adele) a) IN group_carrier
            (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
              /\
        (c:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group) /\
        group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x IN group_carrier
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group) /\
        (sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x) IN group_carrier
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ORBU_USE_THEN "yz" [`z:orbu_adele`] (ACCEPT_TAC o CONJUNCT1);
          ORBU_USE_THEN "yz" [`z:orbu_adele`] (ACCEPT_TAC o CONJUNCT2)];
        ALL_TAC] THEN
      ORBU_USE_THEN "s3" [`a:orbu_adele`; `z:orbu_adele`] SUBST1_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group) (group_mul
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             ((ring_matrix_scalar (adele_ring
               (k:A ring)):orbu_adele->orbu_adele^2^2) a)
                 ((ring_matrix_scalar (adele_ring
                   (k:A ring)):orbu_adele->orbu_adele^2^2) z)) x =
        group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) a)
                (group_mul (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                    ((ring_matrix_scalar (adele_ring
                      (k:A ring)):orbu_adele->orbu_adele^2^2) z) x)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ORBU_USE_THEN "m2" [`(ring_matrix_scalar
        (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) a`; `group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x`]
       SUBST1_TAC THEN
      ORBU_USE_THEN "sz" [`a:orbu_adele`] SUBST1_TAC THEN
      ORBU_USE_THEN "s5" [`(sgz:orbu_adele->orbu_adele) a`; `c:orbu_adele^2^2`]
        MP_TAC THEN
      ABBREV_TAC `sa = (ring_matrix_scalar (adele_ring
        (k:A ring)):orbu_adele->orbu_adele^2^2)
          ((sgz:orbu_adele->orbu_adele) a)` THEN
      ABBREV_TAC `yz = (sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
          ((ring_matrix_scalar (adele_ring (k:A
            ring)):orbu_adele->orbu_adele^2^2) z) x)` THEN
      ABBREV_TAC `gl = (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group)` THEN
      GROUP_TAC;
      (* 14: measurability of the summands *)
      X_GEN_TAC `c:orbu_adele^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_CONTINUOUS_MAP_OPEN_SETS THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN REPEAT CONJ_TAC THENL
       [USE_THEN "zcg" SUBST1_TAC THEN
        MP_TAC(SPEC `k:A ring` TOPSPACE_IDELE_TOPOLOGY) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[UNIT_GROUP];
        USE_THEN "zop" ACCEPT_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(ISPECL
       [`prod_topology (general_linear_topology (adele_ring (k:A ring))
         (adele_topology k):(orbu_adele^2^2)topology)
           (idele_topology (k:A ring))`;
        `\z:orbu_adele. (x:orbu_adele^2^2),z`;
        `\p:orbu_adele^2^2#orbu_adele.
           (chi:orbu_adele->complex) (SND p) *
           (f:orbu_adele^2^2->complex)(group_mul
             (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group)
                (group_mul (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                    (group_inv (general_linear_group(adele_ring
                      (k:A ring)):(orbu_adele^2^2)group) (FST p)) c)
                ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                  (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group)
                      ((ring_matrix_scalar (adele_ring
                        (k:A ring)):orbu_adele->orbu_adele^2^2) (SND p))
                          (FST p))))`]
      ORBU_CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
       [REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                    CONTINUOUS_MAP_ID; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC ORBU_SUMMAND_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      (* 15: the kernel is the sum of the summands *)
      X_GEN_TAC `z:orbu_adele` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) z` ASSUME_TAC THENL
       [USE_THEN "ou" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
      MATCH_MP_TAC ORBU_KERNEL_USUMS THEN ASM_REWRITE_TAC[] THEN
      ORBU_USE_THEN "yz" [`z:orbu_adele`] (ACCEPT_TAC o CONJUNCT2);
      (* 16: the dominating function *)
      USE_THEN "kn" MP_TAC THEN REWRITE_TAC[measure_integrable] THEN
      DISCH_THEN(MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF];
      (* 17: the bound *)
      MAP_EVERY X_GEN_TAC [`z:orbu_adele`; `t:orbu_adele^2^2->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) z` ASSUME_TAC THENL
       [USE_THEN "ou" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; SUM_LMUL; RE_MUL_CX] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MP_TAC(ISPECL
       [`IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         (e0:A^2^2->bool)`;
        `\c:orbu_adele^2^2.
           norm((f:orbu_adele^2^2->complex)(group_mul
             (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group)
                     (group_mul (general_linear_group(adele_ring
                       (k:A ring)):(orbu_adele^2^2)group)
                         (group_inv (general_linear_group(adele_ring
                           (k:A ring)):(orbu_adele^2^2)group) x) c)
                             ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))`;
        `adelic_kernel_on (k:A ring) (e0:A^2^2->bool)
           (\y. Cx(norm((f:orbu_adele^2^2->complex) y))) x
             ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
               (general_linear_group(adele_ring
                 (k:A ring)):(orbu_adele^2^2)group)
                   ((ring_matrix_scalar (adele_ring
                     (k:A ring)):orbu_adele->orbu_adele^2^2) z) x))`;
        `t:orbu_adele^2^2->bool`] USUMS_CX_PARTIAL_SUM_LE) THEN
      REWRITE_TAC[NORM_POS_LE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `e0:A^2^2->bool`; `\y:orbu_adele^2^2.
         Cx(norm((f:orbu_adele^2^2->complex) y))`;
        `x:orbu_adele^2^2`; `(sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x)`]
                ORBU_KERNEL_USUMS) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "fs" (X_CHOOSE_THEN `cs:orbu_adele^2^2->bool`
          STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `cs:orbu_adele^2^2->bool` THEN
        ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
        ORBU_USE_THEN "yz" [`z:orbu_adele`] (ACCEPT_TAC o CONJUNCT2)];
      (* 18, 19 *)
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rel" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* the conclusions *)
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3") (LABEL_TAC "c4")))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "c2" ACCEPT_TAC;
    MP_TAC(ISPECL
     [`restrict_measure (nuz:(orbu_adele)measure_space) omega`;
      `\z:orbu_adele. Cx(norm((chi:orbu_adele->complex) z)) * adelic_kernel_on
        (k:A ring) (e0:A^2^2->bool) (\y. Cx(norm((f:orbu_adele^2^2->complex)
          y))) x ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
            (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
              ((ring_matrix_scalar (adele_ring
                (k:A ring)):orbu_adele->orbu_adele^2^2) z) x))`; `1`]
                  MEASURE_INTEGRAL_COMPONENT) THEN
    USE_THEN "kn" (fun th ->
      REWRITE_TAC[th; DIMINDEX_2; ARITH; GSYM RE_DEF]) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN USE_THEN "c3" ACCEPT_TAC;
    X_GEN_TAC `chi':orbu_adele->complex` THEN DISCH_THEN(LABEL_TAC "cut") THEN
    USE_THEN "c4" (MP_TAC o SPEC `\z:orbu_adele. (chi':orbu_adele->complex) z *
      adelic_kernel_on (k:A ring) (e0:A^2^2->bool) (f:orbu_adele^2^2->complex)
        x ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x))`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
    X_GEN_TAC `z:orbu_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) z` ASSUME_TAC THENL
     [USE_THEN "ou" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ORBU_USE_THEN "cut" [`z:orbu_adele`] SUBST1_TAC THEN
    SUBGOAL_THEN
     `z IN group_setmul (unit_group(adele_ring (k:A ring)))
       (principal_ideles (k:A ring)) v <=>
      ?a. a IN principal_ideles (k:A ring) /\ ring_mul (adele_ring (k:A ring))
        a z IN v`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_GROUP_SETMUL; ORBU_UG_MUL] THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `a:orbu_adele` (X_CHOOSE_THEN `b:orbu_adele`
          STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `ring_inv (adele_ring (k:A ring)) (a:orbu_adele)` THEN
        SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a /\ ring_unit
          (adele_ring (k:A ring)) b`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "q1" MATCH_MP_TAC; USE_THEN "v1" MATCH_MP_TAC] THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        CONJ_TAC THENL
         [USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          UNDISCH_THEN `z = ring_mul (adele_ring (k:A ring)) a b` SUBST1_TAC
            THEN
          ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_LID;
                       RING_UNIT_IN_CARRIER; RING_INV]];
        DISCH_THEN(X_CHOOSE_THEN `a:orbu_adele` STRIP_ASSUME_TAC) THEN
        MAP_EVERY EXISTS_TAC
         [`ring_inv (adele_ring (k:A ring)) (a:orbu_adele)`; `ring_mul
           (adele_ring (k:A ring)) a z`] THEN
        SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a` ASSUME_TAC THENL
         [USE_THEN "q1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_LID;
                       RING_UNIT_IN_CARRIER; RING_INV]]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The rational points of GL2 and of the ideles inside the adelic groups.    *)
(* (Equal integrands on the carrier have equal integrals: ORBI_INTEGRAL_EQ   *)
(* of FLT/cbd_orb_integrable.ml.)                                            *)
(* ------------------------------------------------------------------------- *)

let ORBU_RATIONAL_POINTS = prove
 (`!(k:A ring).
     number_field k
     ==> (!q. q IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
       ==> (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) q IN
         group_carrier (general_linear_group(adele_ring
           (k:A ring)):(orbu_adele^2^2)group)) /\
         (!p q. p IN group_carrier (general_linear_group
           (k:A ring):(A^2^2)group) /\ q IN group_carrier
             (general_linear_group (k:A ring):(A^2^2)group)
                ==> (ring_matrix_map (adele_map
                  (k:A ring)):A^2^2->orbu_adele^2^2)(group_mul
                    (general_linear_group (k:A ring):(A^2^2)group) p q) =
                    group_mul (general_linear_group(adele_ring
                      (k:A ring)):(orbu_adele^2^2)group)
                        ((ring_matrix_map (adele_map
                          (k:A ring)):A^2^2->orbu_adele^2^2) p)
                            ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) q))
                              /\
         (!p. p IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
              ==> (ring_matrix_map (adele_map
                (k:A ring)):A^2^2->orbu_adele^2^2)(group_inv
                  (general_linear_group (k:A ring):(A^2^2)group) p) = group_inv
                    (general_linear_group(adele_ring
                      (k:A ring)):(orbu_adele^2^2)group)
                        ((ring_matrix_map (adele_map
                          (k:A ring)):A^2^2->orbu_adele^2^2) p)) /\
         (!p q. p IN group_carrier (general_linear_group
           (k:A ring):(A^2^2)group) /\ q IN group_carrier
             (general_linear_group (k:A ring):(A^2^2)group)
                ==> ((ring_matrix_map (adele_map
                  (k:A ring)):A^2^2->orbu_adele^2^2) p =
                    (ring_matrix_map (adele_map
                      (k:A ring)):A^2^2->orbu_adele^2^2) q <=> p = q)) /\
         (!b. ring_unit k b
              ==> ring_unit (adele_ring (k:A ring)) (adele_map k b) /\
                  adele_map k b IN principal_ideles (k:A ring) /\
                  (ring_matrix_scalar (adele_ring
                    (k:A ring)):orbu_adele->orbu_adele^2^2) (adele_map k b) =
                      (ring_matrix_map (adele_map
                        (k:A ring)):A^2^2->orbu_adele^2^2)
                          ((ring_matrix_scalar (k:A ring):A->A^2^2) b) /\
                  adele_map k (ring_inv k b) =
                  ring_inv (adele_ring (k:A ring)) (adele_map k b)) /\
         (!a. a IN principal_ideles (k:A ring) ==> ?b. ring_unit k b /\ a =
           adele_map k b) /\
         adele_map k (ring_1 k) = ring_1 (adele_ring (k:A ring))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` ORBU_ADELE_FACTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_monomorphism]) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_INV th)) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[principal_ideles; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_1 th))]);;

(* Unique existence under equivalent conditions.                             *)

let ORBU_EXISTS_UNIQUE_CONG = prove
 (`!(P:A->bool) Q Q'.
        (!r. P r ==> (Q r <=> Q' r))
        ==> ((?!r. P r /\ Q r) <=> (?!r. P r /\ Q' r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The general unfolding theorem. For a number field k, a set e0 of rational *)
(* matrices stable under the scalars and under the twisted conjugation       *)
(* p, c -> p c sg0(p)^-1, a continuous homomorphism sgm of GL2 of the adeles *)
(* that is sg0 on the rational points and sgz on the scalars, and an open    *)
(* subgroup v of the ideles: if the kernel over e0 at (x, sgm(z x)) is       *)
(* integrable as ORB_ELL_INTEGRABLE says, then the integral over s0 and      *)
(* omega of the kernel, the character cut off to (principal ideles) v, is    *)
(* the sum over representatives r of e0 modulo twisted conjugation and the   *)
(* scalars of v of e r times the integral over a fundamental domain ds r of  *)
(* hs r in the slab of x -> INT over v of chi(z) f(x^-1 r sgm(z x)) dz. Here *)
(* hs r has index 1 (e r = 1) or 2 (e r = 1/2) in the stabilizer of r modulo *)
(* the scalars of v.                                                         *)
(* ------------------------------------------------------------------------- *)

let ORBU_UNFOLD_GENERAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega chi (f:orbu_adele^2^2->complex) v
    (e0:A^2^2->bool) sgm sgz (sg0:A^2^2->A^2^2)
    (rs:A^2^2->bool) (hs:A^2^2->A^2^2->bool) ds (e:A^2^2->real).
     number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
     continuous_map (idele_topology (k:A ring),euclidean) chi /\
     (!a z. a IN principal_ideles (k:A ring) /\ ring_unit
       (adele_ring (k:A ring)) z
            ==> chi(ring_mul (adele_ring (k:A ring)) a z) = chi z) /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology),euclidean) f /\
     (?c. compact_in (general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology) c /\ !x. ~(x IN c) ==> f x
         = Cx(&0)) /\
     v subgroup_of unit_group(adele_ring (k:A ring)) /\ open_in
       (idele_topology (k:A ring)) v /\
     continuous_map ((general_linear_topology (adele_ring (k:A ring))
       (adele_topology k):(orbu_adele^2^2)topology),(general_linear_topology
         (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology))
           sgm /\
     group_homomorphism ((general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group),(general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group)) sgm /\
     group_homomorphism (unit_group(adele_ring (k:A ring)),
       unit_group(adele_ring (k:A ring))) sgz /\
     (!z. ring_unit (adele_ring (k:A ring)) z ==>
       sgm((ring_matrix_scalar (adele_ring (k:A
         ring)):orbu_adele->orbu_adele^2^2) z) =
           (ring_matrix_scalar (adele_ring (k:A
             ring)):orbu_adele->orbu_adele^2^2) (sgz z)) /\
     (!z. z IN principal_ideles (k:A ring) /\
       ~(z = ring_1 (adele_ring (k:A ring)))
          ==> ~(sgz z = ring_1 (adele_ring (k:A ring)))) /\
     (!a. a IN principal_ideles (k:A ring) ==> sgz a IN principal_ideles
       (k:A ring)) /\
     (!a. a IN principal_ideles (k:A ring) /\ a IN v ==> sgz a IN
       principal_ideles (k:A ring) /\ sgz a IN v) /\
     (!b. b IN principal_ideles (k:A ring) /\ b IN v
          ==> ?a. a IN principal_ideles (k:A ring) /\ a IN v /\ sgz a = b) /\
     group_homomorphism ((general_linear_group (k:A ring):(A^2^2)group),
       (general_linear_group (k:A ring):(A^2^2)group)) sg0 /\
     (!q. q IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) ==>
       sgm((ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) q) =
         (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
           (sg0 q)) /\
     e0 SUBSET group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     (!a c. ring_unit k a /\ c IN e0 ==> group_mul
       (general_linear_group (k:A ring):(A^2^2)group)
         ((ring_matrix_scalar (k:A ring):A->A^2^2) a) c IN e0) /\
     (!p c. p IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
       /\ c IN e0 ==> group_mul (general_linear_group (k:A ring):(A^2^2)group)
         (group_mul (general_linear_group (k:A ring):(A^2^2)group) (p) (c))
           (group_inv (general_linear_group (k:A ring):(A^2^2)group)
             ((sg0:A^2^2->A^2^2) (p))) IN e0) /\
     (!chi1 f1.
        continuous_map (idele_topology (k:A ring),euclidean) chi1 /\
        (!a z. a IN principal_ideles (k:A ring) /\ ring_unit
          (adele_ring (k:A ring)) z
               ==> chi1(ring_mul (adele_ring (k:A ring)) a z) = chi1 z) /\
        continuous_map ((general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):(orbu_adele^2^2)topology),euclidean) f1 /\
        (?c. compact_in (general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):(orbu_adele^2^2)topology) c /\ !x. ~(x IN c) ==>
            f1 x = Cx(&0))
        ==> (!x. x IN group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
                 ==> measure_integrable (restrict_measure nuz omega)
                       (\z. chi1 z *
                            adelic_kernel_on k e0 f1 x
                              (sgm(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x)))) /\
            measure_integrable (restrict_measure
              (@m:(orbu_adele^2^2)measure_space. haar_measure
                (general_linear_group(adele_ring (k:A ring)))
                  (general_linear_topology (adele_ring k) (adele_topology k))
                    m) s0)
              (\x. measure_integral (restrict_measure nuz omega)
                     (\z. chi1 z *
                          adelic_kernel_on k e0 f1 x
                            (sgm(group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))) /\
     rs SUBSET e0 /\
     (!c. c IN e0 ==> ?!r. r IN rs /\ (?a p. ring_unit k a /\ adele_map k a IN
       v /\ p IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
         /\ c = group_mul (general_linear_group (k:A ring):(A^2^2)group)
           ((ring_matrix_scalar (k:A ring):A->A^2^2) a)
             (group_mul (general_linear_group (k:A ring):(A^2^2)group)
               (group_mul (general_linear_group (k:A ring):(A^2^2)group)
                 (group_inv (general_linear_group (k:A ring):(A^2^2)group) p)
                   (r)) ((sg0:A^2^2->A^2^2) p)))) /\
     (!r. r IN rs
          ==> hs r subgroup_of (general_linear_group (k:A ring):(A^2^2)group)
            /\
              ds r SUBSET det_norm_slab (k:A ring) alpha beta /\
              fundamental_domain (IMAGE (ring_matrix_map
                (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) (hs r))
                  (group_mul (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group))
                (restrict_measure (@m:(orbu_adele^2^2)measure_space.
                  haar_measure (general_linear_group(adele_ring (k:A ring)))
                    (general_linear_topology (adele_ring k) (adele_topology k))
                      m) (det_norm_slab (k:A ring) alpha beta)) (ds r) /\
              (!t. t IN hs r ==> (?b. ring_unit k b /\ adele_map k b IN v /\
                group_mul (general_linear_group (k:A ring):(A^2^2)group)
                  (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t)
                    (r)) (group_inv (general_linear_group
                      (k:A ring):(A^2^2)group) ((sg0:A^2^2->A^2^2) (t))) =
                        group_mul (general_linear_group
                          (k:A ring):(A^2^2)group)
                            ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r)))
                              /\
              (e r = &1 /\
               (!t. t IN group_carrier (general_linear_group
                 (k:A ring):(A^2^2)group) /\
                   (?b. ring_unit k b /\ adele_map k b IN v /\ group_mul
                     (general_linear_group (k:A ring):(A^2^2)group)
                       (group_mul (general_linear_group
                         (k:A ring):(A^2^2)group) (t) (r))
                           (group_inv (general_linear_group
                             (k:A ring):(A^2^2)group) ((sg0:A^2^2->A^2^2) (t)))
                              = group_mul (general_linear_group
                              (k:A ring):(A^2^2)group)
                              ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r))
                              ==> t IN hs r) \/
               e r = &1 / &2 /\
               ?w. w IN group_carrier (general_linear_group
                 (k:A ring):(A^2^2)group) /\ ~(w IN hs r) /\
                   (?b. ring_unit k b /\ adele_map k b IN v /\ group_mul
                     (general_linear_group (k:A ring):(A^2^2)group)
                       (group_mul (general_linear_group
                         (k:A ring):(A^2^2)group) (w) (r))
                           (group_inv (general_linear_group
                             (k:A ring):(A^2^2)group) ((sg0:A^2^2->A^2^2) (w)))
                              = group_mul (general_linear_group
                              (k:A ring):(A^2^2)group)
                              ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r))
                              /\
                   !t. t IN group_carrier (general_linear_group
                     (k:A ring):(A^2^2)group) /\
                       (?b. ring_unit k b /\ adele_map k b IN v /\ group_mul
                         (general_linear_group (k:A ring):(A^2^2)group)
                           (group_mul (general_linear_group
                             (k:A ring):(A^2^2)group) (t) (r))
                              (group_inv (general_linear_group
                              (k:A ring):(A^2^2)group)
                              ((sg0:A^2^2->A^2^2) (t))) = group_mul
                              (general_linear_group (k:A ring):(A^2^2)group)
                              ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r))
                       ==> t IN hs r \/
                           group_mul (general_linear_group
                             (k:A ring):(A^2^2)group)
                              (group_inv (general_linear_group
                              (k:A ring):(A^2^2)group) w) t IN hs r))
     ==> family_summable rs (\r. measure_integral (restrict_measure
       (@m:(orbu_adele^2^2)measure_space. haar_measure
         (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
             (ds r)) (\x. measure_integral (restrict_measure nuz v)
               (\z. (chi:orbu_adele->complex) z *
                 (f:orbu_adele^2^2->complex)(group_mul
                   (general_linear_group(adele_ring
                     (k:A ring)):(orbu_adele^2^2)group)
                       (group_mul (general_linear_group(adele_ring
                         (k:A ring)):(orbu_adele^2^2)group)
                           (group_inv (general_linear_group(adele_ring
                             (k:A ring)):(orbu_adele^2^2)group) x)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) r))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x)))))) /\
         !chi'. (!z. ring_unit (adele_ring (k:A ring)) z
                     ==> chi' z = if z IN group_setmul
                       (unit_group(adele_ring (k:A ring)))
                         (principal_ideles (k:A ring)) v
                                  then chi z else Cx(&0))
                ==> measure_integral (restrict_measure
                  (@m:(orbu_adele^2^2)measure_space. haar_measure
                    (general_linear_group(adele_ring (k:A ring)))
                      (general_linear_topology (adele_ring k)
                        (adele_topology k)) m) s0)
                      (\x. measure_integral (restrict_measure nuz omega)
                             (\z. chi' z * adelic_kernel_on (k:A ring)
                              (e0:A^2^2->bool) (f:orbu_adele^2^2->complex) x
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x)))) =
                    family_sum rs (\r. Cx(e r) * measure_integral
                      (restrict_measure (@m:(orbu_adele^2^2)measure_space.
                        haar_measure (general_linear_group(adele_ring
                          (k:A ring))) (general_linear_topology (adele_ring k)
                            (adele_topology k)) m) (ds r))
                              (\x. measure_integral (restrict_measure nuz v)
                              (\z. (chi:orbu_adele->complex) z *
                              (f:orbu_adele^2^2->complex)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) r))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))))`,
  REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["nf"; "md"; "chc"; "chi"; "fc"; "fs"; "vs"; "vo"; "sc"; "sh"; "zh"; "sz";
    "zi"; "p1"; "p2"; "p3"; "g0"; "gr"; "es"; "e2"; "e3"; "bd"; "rse";
    "rep"; "hsr"] THEN
  USE_THEN "md" MP_TAC THEN REWRITE_TAC[cbd_measure_data] THEN
  ORBU_LABEL_CONJ_TAC ["sl"; "hz"; "fo"] THEN
  (* ---- the groups and the measures ---- *)
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:orbu_adele^2^2->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["gsub"; "gcnt"; "hli"; "slm"; "fds"] THEN
  MP_TAC(SPEC `k:A ring` ORBU_ADELE_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["hg"; "sct"; "tg"; "mono"; "ah"; "scc"] THEN
  MP_TAC(SPEC `k:A ring` ORBU_RATIONAL_POINTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["r1"; "r2"; "r3"; "r4"; "r5"; "r6"; "r7"] THEN
  MP_TAC(ISPEC `adele_ring (k:A ring)` (INST_TYPE [`:2`,`:N`]
    ORBU_SCALAR_FACTS)) THEN
  ORBU_LABEL_CONJ_TAC ["s1"; "s2"; "s3"; "s4"; "s5"; "s6"] THEN
  MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:2`,`:N`] ORBU_SCALAR_FACTS)) THEN
  ORBU_LABEL_CONJ_TAC ["k1"; "k2"; "k3"; "k4"; "k5"; "k6"] THEN
  MP_TAC(ISPECL [`(general_linear_group(adele_ring
    (k:A ring)):(orbu_adele^2^2)group)`; `(general_linear_topology
      (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology)`;
        `(@m:(orbu_adele^2^2)measure_space. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring k) (adele_topology k)) m)`]
    HAAR_MEASURE_SECOND_COUNTABLE_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "hsf" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "hop" (el 3 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `idele_topology
    (k:A ring)`; `nuz:(orbu_adele)measure_space`]
    HAAR_MEASURE_SECOND_COUNTABLE_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "zsf" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "zcg" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "zop" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "zli" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(v:orbu_adele->bool) IN measure_sets nuz` (LABEL_TAC "vm")
    THENL
   [USE_THEN "zop" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (restrict_measure (nuz:(orbu_adele)measure_space) v) = v /\
    measure_carrier (restrict_measure (@m:(orbu_adele^2^2)measure_space.
      haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring k) (adele_topology k)) m)
          (det_norm_slab (k:A ring) alpha beta)) = det_norm_slab (k:A ring)
            alpha beta`
  (CONJUNCTS_THEN2 (LABEL_TAC "vc") (LABEL_TAC "slc")) THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN det_norm_slab (k:A ring) alpha beta ==> x IN group_carrier
     (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)) /\
    (s0:orbu_adele^2^2->bool) SUBSET det_norm_slab (k:A ring) alpha beta /\
    (s0:orbu_adele^2^2->bool) IN measure_sets
      (@m:(orbu_adele^2^2)measure_space. haar_measure
        (general_linear_group(adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)`
  (ORBU_LABELS_TAC ["hcs"; "s0s"; "s0m"]) THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "sl" MP_TAC THEN REWRITE_TAC[is_slab_fundamental_domain] THEN
      SIMP_TAC[];
      USE_THEN "fds" MP_TAC THEN REWRITE_TAC[fundamental_domain] THEN
      USE_THEN "slm" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN (s0:orbu_adele^2^2->bool) ==> x IN group_carrier
    (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
  (LABEL_TAC "s0c") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "hcs" MATCH_MP_TAC THEN
    USE_THEN "s0s" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `restrict_measure (restrict_measure (@m:(orbu_adele^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
       (general_linear_topology (adele_ring k) (adele_topology k)) m)
         (det_norm_slab (k:A ring) alpha beta)) (s0:orbu_adele^2^2->bool) =
    restrict_measure (@m:(orbu_adele^2^2)measure_space. haar_measure
      (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s0`
  (LABEL_TAC "rm0") THENL
   [MATCH_MP_TAC RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* ---- the subgroups of the ideles and the twists ---- *)
  SUBGOAL_THEN
   `(!z. z IN v ==> ring_unit (adele_ring (k:A ring)) z) /\ ring_1
     (adele_ring (k:A ring)) IN v /\
    (!z. z IN v ==> ring_inv (adele_ring (k:A ring)) z IN v) /\
    (!z w. z IN v /\ w IN v ==> ring_mul (adele_ring (k:A ring)) z w IN v)`
  (ORBU_LABELS_TAC ["v1"; "v2"; "v3"; "v4"]) THENL
   [USE_THEN "vs" MP_TAC THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN principal_ideles (k:A ring) ==> ring_unit (adele_ring (k:A ring))
     z) /\ ring_1 (adele_ring (k:A ring)) IN principal_ideles (k:A ring) /\
    (!z. z IN principal_ideles (k:A ring) ==> ring_inv (adele_ring (k:A ring))
      z IN principal_ideles (k:A ring)) /\
    (!z w. z IN principal_ideles (k:A ring) /\ w IN principal_ideles (k:A ring)
      ==> ring_mul (adele_ring (k:A ring)) z w IN principal_ideles (k:A ring))`
  (ORBU_LABELS_TAC ["q1"; "q2"; "q3"; "q4"]) THENL
   [MP_TAC(SPEC `k:A ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier (general_linear_group(adele_ring
     (k:A ring)):(orbu_adele^2^2)group) ==>
       (sgm:orbu_adele^2^2->orbu_adele^2^2) y IN group_carrier
         (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group))
           /\
    (sgm:orbu_adele^2^2->orbu_adele^2^2) (group_id
      (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)) =
        group_id (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group) /\
    (!y w. y IN group_carrier (general_linear_group(adele_ring
      (k:A ring)):(orbu_adele^2^2)group) /\ w IN group_carrier
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
           ==> (sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
             (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group) y w) =
               group_mul (general_linear_group(adele_ring
                 (k:A ring)):(orbu_adele^2^2)group) (sgm y) (sgm w))`
  (ORBU_LABELS_TAC ["m1"; "m0"; "m2"]) THENL
   [USE_THEN "sh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q. q IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) ==>
     (sg0:A^2^2->A^2^2) q IN group_carrier (general_linear_group
       (k:A ring):(A^2^2)group)) /\
    (!q. q IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
         ==> (sg0:A^2^2->A^2^2)(group_inv (general_linear_group
           (k:A ring):(A^2^2)group) q) = group_inv
             (general_linear_group (k:A ring):(A^2^2)group) (sg0 q))`
  (ORBU_LABELS_TAC ["o1"; "o3"]) THENL
   [USE_THEN "g0" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN e0 ==> (c:A^2^2) IN group_carrier
     (general_linear_group (k:A ring):(A^2^2)group)) /\
    (!r. r IN rs ==> (r:A^2^2) IN e0) /\
    (!c. c IN IMAGE (ring_matrix_map (adele_map
      (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) ==> c IN
        group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)) /\
    (!a. a IN IMAGE (ring_matrix_map (adele_map
      (k:A ring)):A^2^2->orbu_adele^2^2) (group_carrier
        (general_linear_group (k:A ring):(A^2^2)group)) ==> a IN group_carrier
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group))`
  (ORBU_LABELS_TAC ["ek"; "re"; "ec"; "gamc"]) THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN
    USE_THEN "es" MP_TAC THEN USE_THEN "rse" MP_TAC THEN
    USE_THEN "r1" MP_TAC THEN REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ring_matrix_map (adele_map
    (k:A ring)):A^2^2->orbu_adele^2^2) (group_carrier
      (general_linear_group (k:A ring):(A^2^2)group)) subgroup_of
        subgroup_generated (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            (IMAGE (ring_matrix_map (adele_map
              (k:A ring)):A^2^2->orbu_adele^2^2)
                (group_carrier (general_linear_group
                  (k:A ring):(A^2^2)group)))` (LABEL_TAC "gs2") THENL
   [USE_THEN "gsub" (fun th ->
      REWRITE_TAC[MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ th]) THEN
    REWRITE_TAC[SUBSET_REFL] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* ---- the dictionary between rational and adelic matrices ---- *)
  SUBGOAL_THEN
   `!t r. t IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     r IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
          ==> group_mul (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group)
              (group_mul (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  ((ring_matrix_map (adele_map
                    (k:A ring)):A^2^2->orbu_adele^2^2) t)
                      ((ring_matrix_map (adele_map
                        (k:A ring)):A^2^2->orbu_adele^2^2) r))
                          (group_inv (general_linear_group(adele_ring
                            (k:A ring)):(orbu_adele^2^2)group)
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
                              t))) = (ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
                              (group_mul (general_linear_group
                              (k:A ring):(A^2^2)group)
                              (group_mul (general_linear_group
                              (k:A ring):(A^2^2)group) (t) (r))
                              (group_inv (general_linear_group
                              (k:A ring):(A^2^2)group)
                              ((sg0:A^2^2->A^2^2) (t))))`
  (LABEL_TAC "tw0") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(sg0:A^2^2->A^2^2) t IN group_carrier (general_linear_group
       (k:A ring):(A^2^2)group) /\
      group_inv (general_linear_group (k:A ring):(A^2^2)group)
        ((sg0:A^2^2->A^2^2) t) IN group_carrier
          (general_linear_group (k:A ring):(A^2^2)group) /\
      group_mul (general_linear_group (k:A ring):(A^2^2)group) t r IN
        group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "o1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[GROUP_INV];
        MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ORBU_USE_THEN "gr" [`t:A^2^2`] SUBST1_TAC THEN
    ORBU_USE_THEN "r2"
     [`group_mul (general_linear_group (k:A ring):(A^2^2)group) t r`;
       `group_inv (general_linear_group (k:A ring):(A^2^2)group)
         ((sg0:A^2^2->A^2^2) t)`] SUBST1_TAC THEN
    ORBU_USE_THEN "r2" [`t:A^2^2`; `r:A^2^2`] SUBST1_TAC THEN
    ORBU_USE_THEN "r3" [`(sg0:A^2^2->A^2^2) t`] SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. c IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     d IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
          ==> ((?b. b IN principal_ideles (k:A ring) /\ b IN v /\
            (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) c =
              group_mul (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  ((ring_matrix_scalar (adele_ring
                    (k:A ring)):orbu_adele->orbu_adele^2^2) b)
                      ((ring_matrix_map (adele_map
                        (k:A ring)):A^2^2->orbu_adele^2^2) d)) <=>
                          (?b. ring_unit k b /\ adele_map k b IN v /\ c =
                            group_mul (general_linear_group
                              (k:A ring):(A^2^2)group)
                              ((ring_matrix_scalar (k:A ring):A->A^2^2) b)
                              (d)))`
  (LABEL_TAC "sc0") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `b:orbu_adele` STRIP_ASSUME_TAC) THEN
      USE_THEN "r6" (MP_TAC o SPEC `b:orbu_adele`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b0:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      EXISTS_TAC `b0:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(ring_matrix_scalar (k:A ring):A->A^2^2) b0 IN group_carrier
         (general_linear_group (k:A ring):(A^2^2)group) /\
        group_mul (general_linear_group (k:A ring):(A^2^2)group)
          ((ring_matrix_scalar (k:A ring):A->A^2^2) b0) d IN group_carrier
            (general_linear_group (k:A ring):(A^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [USE_THEN "k1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      ORBU_USE_THEN "r4" [`c:A^2^2`; `group_mul
        (general_linear_group (k:A ring):(A^2^2)group)
          ((ring_matrix_scalar (k:A ring):A->A^2^2) b0) d`]
       (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
      ORBU_USE_THEN "r2" [`(ring_matrix_scalar (k:A ring):A->A^2^2) b0`;
        `d:A^2^2`] SUBST1_TAC THEN
      ORBU_USE_THEN "r5" [`b0:A`]
       (fun th -> SUBST1_TAC(SYM(el 2 (CONJUNCTS th)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `adele_map (k:A ring) b0` THEN
      SUBGOAL_THEN `(ring_matrix_scalar (k:A ring):A->A^2^2) b0 IN
        group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
          ASSUME_TAC THENL
       [USE_THEN "k1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ORBU_USE_THEN "r5" [`b0:A`] (fun th ->
        REWRITE_TAC[el 1 (CONJUNCTS th); el 2 (CONJUNCTS th)]) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_THEN `c = group_mul (general_linear_group
        (k:A ring):(A^2^2)group) ((ring_matrix_scalar (k:A ring):A->A^2^2) b0)
          d` SUBST1_TAC THEN
      USE_THEN "r2" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r t. r IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     t IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
          ==> ((?b. b IN principal_ideles (k:A ring) /\ b IN v /\ group_mul
            (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
              (group_mul (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  ((ring_matrix_map (adele_map
                    (k:A ring)):A^2^2->orbu_adele^2^2) t)
                      ((ring_matrix_map (adele_map
                        (k:A ring)):A^2^2->orbu_adele^2^2) r))
                          (group_inv (general_linear_group(adele_ring
                            (k:A ring)):(orbu_adele^2^2)group)
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
                              t))) = group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) b)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) r))
                              <=> (?b. ring_unit k b /\ adele_map k b IN v /\
                              group_mul (general_linear_group
                              (k:A ring):(A^2^2)group)
                              (group_mul (general_linear_group
                              (k:A ring):(A^2^2)group) (t) (r))
                              (group_inv (general_linear_group
                              (k:A ring):(A^2^2)group)
                              ((sg0:A^2^2->A^2^2) (t))) = group_mul
                              (general_linear_group (k:A ring):(A^2^2)group)
                              ((ring_matrix_scalar (k:A ring):A->A^2^2) b)
                              (r)))`
  (LABEL_TAC "stb") THENL
   [REPEAT STRIP_TAC THEN
    ORBU_USE_THEN "tw0" [`t:A^2^2`; `r:A^2^2`] SUBST1_TAC THEN
    USE_THEN "sc0" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GROUP_INV THEN USE_THEN "o1" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* ---- the hypotheses of the central step ---- *)
  SUBGOAL_THEN
   `!a c. a IN principal_ideles (k:A ring) /\ c IN (e0:A^2^2->bool)
          ==> ?c'. c' IN e0 /\ group_mul (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group)
              (group_inv (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  ((ring_matrix_scalar (adele_ring
                    (k:A ring)):orbu_adele->orbu_adele^2^2)
                      ((sgz:orbu_adele->orbu_adele) (a))))
                        ((ring_matrix_map (adele_map
                          (k:A ring)):A^2^2->orbu_adele^2^2) c) =
                            (ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) c'`
  (LABEL_TAC "st") THENL
   [MAP_EVERY X_GEN_TAC [`a:orbu_adele`; `c:A^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sgz:orbu_adele->orbu_adele) a IN principal_ideles
      (k:A ring)` ASSUME_TAC THENL
     [USE_THEN "p1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "r6" (MP_TAC o SPEC `(sgz:orbu_adele->orbu_adele) a`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `ring_unit (k:A ring) (ring_inv k b0) /\
      ring_unit (adele_ring (k:A ring)) (adele_map k b0) /\
      (c:A^2^2) IN group_carrier (general_linear_group
        (k:A ring):(A^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
        ORBU_USE_THEN "r5" [`b0:A`] (ACCEPT_TAC o CONJUNCT1);
        USE_THEN "ek" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_matrix_scalar (k:A ring):A->A^2^2) (ring_inv k b0) IN
      group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
    ASSUME_TAC THENL
     [USE_THEN "k1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXISTS_TAC `group_mul (general_linear_group (k:A ring):(A^2^2)group)
      ((ring_matrix_scalar (k:A ring):A->A^2^2) (ring_inv k b0)) c` THEN
        CONJ_TAC THENL
     [USE_THEN "e2" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ORBU_USE_THEN "r2" [`(ring_matrix_scalar (k:A ring):A->A^2^2)
      (ring_inv k b0)`; `c:A^2^2`] SUBST1_TAC THEN
    ORBU_USE_THEN "r5" [`ring_inv (k:A ring) b0`]
     (fun th -> SUBST1_TAC(SYM(el 2 (CONJUNCTS th)))) THEN
    ORBU_USE_THEN "r5" [`b0:A`]
     (fun th -> SUBST1_TAC(el 3 (CONJUNCTS th))) THEN
    ORBU_USE_THEN "s4" [`adele_map (k:A ring) b0`] SUBST1_TAC THEN
    REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier (general_linear_group(adele_ring
     (k:A ring)):(orbu_adele^2^2)group)
         ==> measure_integrable (restrict_measure nuz omega)
           (\z. Cx(norm((chi:orbu_adele->complex) z)) * adelic_kernel_on
             (k:A ring) (e0:A^2^2->bool) (\y.
               Cx(norm((f:orbu_adele^2^2->complex) y))) x
                 ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                   (general_linear_group(adele_ring
                     (k:A ring)):(orbu_adele^2^2)group)
                       ((ring_matrix_scalar (adele_ring
                         (k:A ring)):orbu_adele->orbu_adele^2^2) z) x)))) /\
    measure_integrable (restrict_measure (@m:(orbu_adele^2^2)measure_space.
      haar_measure (general_linear_group(adele_ring (k:A ring)))
        (general_linear_topology (adele_ring k) (adele_topology k)) m) s0)
      (\x. measure_integral (restrict_measure nuz omega)
        (\z. Cx(norm((chi:orbu_adele->complex) z)) * adelic_kernel_on
          (k:A ring) (e0:A^2^2->bool) (\y. Cx(norm((f:orbu_adele^2^2->complex)
            y))) x ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
              (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  ((ring_matrix_scalar (adele_ring
                    (k:A ring)):orbu_adele->orbu_adele^2^2) z) x))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "kn") (LABEL_TAC "kni")) THENL
   [USE_THEN "bd" (MP_TAC o SPECL
     [`\z:orbu_adele. Cx(norm((chi:orbu_adele->complex) z))`;
       `\y:orbu_adele^2^2. Cx(norm((f:orbu_adele^2^2->complex) y))`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CX_NORM THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`a:orbu_adele`; `z:orbu_adele`] THEN STRIP_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN USE_THEN "chi" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_CX_NORM THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fs" (X_CHOOSE_THEN `cs:orbu_adele^2^2->bool`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `cs:orbu_adele^2^2->bool` THEN
      ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]];
    ALL_TAC] THEN
  (* ---- the central step at every x and every system r1 ---- *)
  SUBGOAL_THEN
   `!x r1. x IN group_carrier (general_linear_group(adele_ring
     (k:A ring)):(orbu_adele^2^2)group) /\ r1 SUBSET IMAGE
       (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         (e0:A^2^2->bool) /\
           (!c. c IN IMAGE (ring_matrix_map (adele_map
             (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) ==> ?!d. d IN
               r1 /\ (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c =
                 group_mul (general_linear_group(adele_ring
                   (k:A ring)):(orbu_adele^2^2)group)
                     ((ring_matrix_scalar (adele_ring
                       (k:A ring)):orbu_adele->orbu_adele^2^2) b) (d)))
           ==> (!d. d IN r1 ==> measure_integrable (restrict_measure nuz v)
             (\z. (chi:orbu_adele->complex) z *
               (f:orbu_adele^2^2->complex)(group_mul
                 (general_linear_group(adele_ring
                   (k:A ring)):(orbu_adele^2^2)group)
                     (group_mul (general_linear_group(adele_ring
                       (k:A ring)):(orbu_adele^2^2)group)
                         (group_inv (general_linear_group(adele_ring
                           (k:A ring)):(orbu_adele^2^2)group) x) (d))
                             ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))) /\
                              family_summable r1 (\d. measure_integral
                              (restrict_measure nuz v)
                              (\z. (chi:orbu_adele->complex) z *
                              (f:orbu_adele^2^2->complex)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x) (d))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))) /\
                              (!t. FINITE t /\ t SUBSET r1 ==> sum t
                              (\d. norm(measure_integral
                              (restrict_measure nuz v)
                              (\z. (chi:orbu_adele->complex) z *
                              (f:orbu_adele^2^2->complex)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x) (d))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x)))))) <=
                              Re(measure_integral (restrict_measure nuz omega)
                              (\z. Cx(norm((chi:orbu_adele->complex) z)) *
                              adelic_kernel_on (k:A ring) (e0:A^2^2->bool)
                              (\y. Cx(norm((f:orbu_adele^2^2->complex) y))) x
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))) /\
                              (!chi'. (!z. ring_unit (adele_ring (k:A ring)) z
                              ==> chi' z = if z IN group_setmul
                              (unit_group(adele_ring (k:A ring)))
                              (principal_ideles (k:A ring)) v then chi z else
                              Cx(&0)) ==> measure_integral
                              (restrict_measure nuz omega)
                              (\z. chi' z * adelic_kernel_on (k:A ring)
                              (e0:A^2^2->bool) (f:orbu_adele^2^2->complex) x
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))) =
                                  family_sum
                              r1 (\d. measure_integral (restrict_measure nuz v)
                              (\z. (chi:orbu_adele->complex) z *
                              (f:orbu_adele^2^2->complex)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x) (d))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))))`
  (LABEL_TAC "cs") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `nuz:(orbu_adele)measure_space`; `omega:orbu_adele->bool`;
      `(chi:orbu_adele->complex)`; `(f:orbu_adele^2^2->complex)`;
        `v:orbu_adele->bool`; `e0:A^2^2->bool`;
          `(sgm:orbu_adele^2^2->orbu_adele^2^2)`;
            `(sgz:orbu_adele->orbu_adele)`;
      `x:orbu_adele^2^2`; `r1:orbu_adele^2^2->bool`] ORBU_CENTRE_STEP) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "nf" ACCEPT_TAC; USE_THEN "hz" ACCEPT_TAC;
      USE_THEN "fo" ACCEPT_TAC; USE_THEN "chc" ACCEPT_TAC;
      USE_THEN "chi" ACCEPT_TAC; USE_THEN "fc" ACCEPT_TAC;
      USE_THEN "fs" ACCEPT_TAC; USE_THEN "vs" ACCEPT_TAC;
      USE_THEN "vo" ACCEPT_TAC; USE_THEN "sc" ACCEPT_TAC;
      USE_THEN "sh" ACCEPT_TAC; USE_THEN "zh" ACCEPT_TAC;
      USE_THEN "sz" ACCEPT_TAC; USE_THEN "zi" ACCEPT_TAC;
      USE_THEN "p2" ACCEPT_TAC; USE_THEN "p3" ACCEPT_TAC;
      USE_THEN "es" ACCEPT_TAC; USE_THEN "st" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* ---- the slab and the action of the rational points ---- *)
  SUBGOAL_THEN
   `!a x. a IN IMAGE (ring_matrix_map (adele_map
     (k:A ring)):A^2^2->orbu_adele^2^2) (group_carrier
       (general_linear_group (k:A ring):(A^2^2)group)) /\ x IN det_norm_slab
         (k:A ring) alpha beta ==> group_mul
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             a x IN det_norm_slab (k:A ring) alpha beta`
  (LABEL_TAC "slst") THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN X_GEN_TAC `x:orbu_adele^2^2` THEN
    REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(ring_matrix_map (adele_map
      (k:A ring)):A^2^2->orbu_adele^2^2) q IN group_carrier
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
          ASSUME_TAC THENL
     [USE_THEN "r1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ORBU_GL_MUL] THEN
    ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL; IDELE_NORM_DET_GLOBAL_POINTS;
                 REAL_MUL_LID] THEN
    REWRITE_TAC[GSYM ORBU_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`;
     `(@m:(orbu_adele^2^2)measure_space. haar_measure
       (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring k) (adele_topology k)) m)`;
           `IMAGE (ring_matrix_map (adele_map
             (k:A ring)):A^2^2->orbu_adele^2^2)
               (group_carrier (general_linear_group (k:A ring):(A^2^2)group))`;
                 `det_norm_slab (k:A ring) alpha beta`]
   LEFT_INVARIANT_RESTRICT_GROUP_ACTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hli" ACCEPT_TAC; USE_THEN "gsub" ACCEPT_TAC;
      USE_THEN "slm" ACCEPT_TAC; USE_THEN "slst" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (LABEL_TAC "pf")) THEN
  (* ---- the relation "equal up to a scalar of v" on the adelic images ---- *)
  SUBGOAL_THEN `!c. c IN IMAGE (ring_matrix_map
    (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) ==>
      (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
          ((ring_matrix_scalar (adele_ring (k:A
            ring)):orbu_adele->orbu_adele^2^2) b) (c))` (LABEL_TAC "eqr") THENL
   [X_GEN_TAC `c:orbu_adele^2^2` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_1 (adele_ring (k:A ring))` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "q2" ACCEPT_TAC;
      USE_THEN "v2" ACCEPT_TAC;
      USE_THEN "s2" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_LID THEN USE_THEN "ec" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. c IN IMAGE (ring_matrix_map (adele_map
     (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) /\ d IN IMAGE
       (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         (e0:A^2^2->bool) /\ (?b. b IN principal_ideles (k:A ring) /\ b IN v /\
           c = group_mul (general_linear_group(adele_ring
             (k:A ring)):(orbu_adele^2^2)group)
               ((ring_matrix_scalar (adele_ring
                 (k:A ring)):orbu_adele->orbu_adele^2^2) b) (d)) ==>
                   (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ d =
                     group_mul (general_linear_group(adele_ring
                       (k:A ring)):(orbu_adele^2^2)group)
                         ((ring_matrix_scalar
                           (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
                             b) (c))`
  (LABEL_TAC "eqs") THENL
   [MAP_EVERY X_GEN_TAC [`c:orbu_adele^2^2`; `d:orbu_adele^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:orbu_adele` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) b` ASSUME_TAC THENL
     [USE_THEN "v1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) b
       IN group_carrier (general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group) /\
      (d:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "s1" MATCH_MP_TAC; USE_THEN "ec" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_inv (adele_ring (k:A ring)) (b:orbu_adele)` THEN REPEAT
      CONJ_TAC THENL
     [USE_THEN "q3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "v3" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_THEN `c = group_mul (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group) ((ring_matrix_scalar
          (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) b) d` SUBST1_TAC
            THEN
      ORBU_USE_THEN "s4" [`b:orbu_adele`] SUBST1_TAC THEN
      ABBREV_TAC `sb = (ring_matrix_scalar (adele_ring
        (k:A ring)):orbu_adele->orbu_adele^2^2) b` THEN ABBREV_TAC `gl =
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
            THEN
      GROUP_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d d'. c IN IMAGE (ring_matrix_map (adele_map
     (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) /\ d IN IMAGE
       (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         (e0:A^2^2->bool) /\ d' IN IMAGE (ring_matrix_map
           (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) /\
             (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
               (general_linear_group(adele_ring
                 (k:A ring)):(orbu_adele^2^2)group)
                   ((ring_matrix_scalar (adele_ring
                     (k:A ring)):orbu_adele->orbu_adele^2^2) b) (d)) /\
                       (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ d =
                         group_mul (general_linear_group(adele_ring
                           (k:A ring)):(orbu_adele^2^2)group)
                             ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) b) (d'))
             ==> (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c =
               group_mul (general_linear_group(adele_ring
                 (k:A ring)):(orbu_adele^2^2)group)
                   ((ring_matrix_scalar (adele_ring
                     (k:A ring)):orbu_adele->orbu_adele^2^2) b) (d'))`
  (LABEL_TAC "eqt") THENL
   [MAP_EVERY X_GEN_TAC [`c:orbu_adele^2^2`; `d:orbu_adele^2^2`;
     `d':orbu_adele^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `b1:orbu_adele` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `b2:orbu_adele` STRIP_ASSUME_TAC))))) THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) b1 /\ ring_unit
      (adele_ring (k:A ring)) b2`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "v1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul (adele_ring (k:A ring)) b1 b2` THEN REPEAT CONJ_TAC
      THENL
     [USE_THEN "q4" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "v4" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_THEN `c = group_mul (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group) ((ring_matrix_scalar
          (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) b1) d` SUBST1_TAC
            THEN
      UNDISCH_THEN `d = group_mul (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group) ((ring_matrix_scalar
          (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) b2) d'`
            SUBST1_TAC THEN
      ORBU_USE_THEN "s3" [`b1:orbu_adele`; `b2:orbu_adele`] SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c d. a IN IMAGE (ring_matrix_map (adele_map
     (k:A ring)):A^2^2->orbu_adele^2^2) (group_carrier
       (general_linear_group (k:A ring):(A^2^2)group)) /\ c IN IMAGE
         (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
           (e0:A^2^2->bool) /\ d IN IMAGE (ring_matrix_map
             (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) /\
               (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
                 (general_linear_group(adele_ring
                   (k:A ring)):(orbu_adele^2^2)group)
                     ((ring_matrix_scalar (adele_ring
                       (k:A ring)):orbu_adele->orbu_adele^2^2) b) (d))
            ==> (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ group_mul
              (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  (group_mul (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group) (a) (c))
                      (group_inv (general_linear_group(adele_ring
                        (k:A ring)):(orbu_adele^2^2)group)
                          ((sgm:orbu_adele^2^2->orbu_adele^2^2) (a))) =
                            group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) b)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) (a) (d))
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2) (a)))))`
  (LABEL_TAC "eqc") THENL
   [MAP_EVERY X_GEN_TAC [`a:orbu_adele^2^2`; `c:orbu_adele^2^2`;
     `d:orbu_adele^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:orbu_adele` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `b:orbu_adele` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) b` ASSUME_TAC THENL
     [USE_THEN "v1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(a:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group) /\
      (ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) b
        IN group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group) /\
      (d:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "gamc" MATCH_MP_TAC; USE_THEN "s1" MATCH_MP_TAC;
        USE_THEN "ec" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(sgm:orbu_adele^2^2->orbu_adele^2^2) a IN group_carrier
      (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
        ASSUME_TAC THENL
     [USE_THEN "m1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_THEN `c = group_mul (general_linear_group(adele_ring
      (k:A ring)):(orbu_adele^2^2)group) ((ring_matrix_scalar
        (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) b) d` SUBST1_TAC
          THEN
    ORBU_USE_THEN "s5" [`b:orbu_adele`; `a:orbu_adele^2^2`] MP_TAC THEN
    ABBREV_TAC `sb = (ring_matrix_scalar (adele_ring
      (k:A ring)):orbu_adele->orbu_adele^2^2) b` THEN ABBREV_TAC `sa =
        (sgm:orbu_adele^2^2->orbu_adele^2^2) a` THEN
    ABBREV_TAC `gl = (general_linear_group(adele_ring
      (k:A ring)):(orbu_adele^2^2)group)` THEN GROUP_TAC;
    ALL_TAC] THEN
  (* ---- the representatives, in adelic terms ---- *)
  SUBGOAL_THEN
   `!q r. q IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     r IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
          ==> ((?a. a IN IMAGE (ring_matrix_map
            (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
              (group_carrier (general_linear_group (k:A ring):(A^2^2)group)) /\
                (?b. b IN principal_ideles (k:A ring) /\ b IN v /\
                  (ring_matrix_map (adele_map
                    (k:A ring)):A^2^2->orbu_adele^2^2) q = group_mul
                      (general_linear_group(adele_ring
                        (k:A ring)):(orbu_adele^2^2)group)
                          ((ring_matrix_scalar
                            (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
                              b) (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) (a)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) r))
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2) (a))))))
                              <=>
               (?a p. ring_unit k a /\ adele_map k a IN v /\ p IN group_carrier
                 (general_linear_group (k:A ring):(A^2^2)group) /\ q =
                   group_mul (general_linear_group (k:A ring):(A^2^2)group)
                     ((ring_matrix_scalar (k:A ring):A->A^2^2) a)
                       (group_mul (general_linear_group
                         (k:A ring):(A^2^2)group)
                           (group_mul (general_linear_group
                             (k:A ring):(A^2^2)group)
                              (group_inv (general_linear_group
                              (k:A ring):(A^2^2)group) p) (r))
                              ((sg0:A^2^2->A^2^2) p))))`
  (LABEL_TAC "rq") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:A^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ORBU_USE_THEN "tw0" [`t:A^2^2`; `r:A^2^2`] SUBST1_TAC THEN
      SUBGOAL_THEN
       `(sg0:A^2^2->A^2^2) t IN group_carrier
         (general_linear_group (k:A ring):(A^2^2)group) /\ group_mul
           (general_linear_group (k:A ring):(A^2^2)group)
             (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t) (r))
               (group_inv (general_linear_group (k:A ring):(A^2^2)group)
                 ((sg0:A^2^2->A^2^2) (t))) IN group_carrier
                   (general_linear_group (k:A ring):(A^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [USE_THEN "o1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC]];
        ALL_TAC] THEN
      ORBU_USE_THEN "sc0" [`q:A^2^2`; `group_mul
        (general_linear_group (k:A ring):(A^2^2)group)
          (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t) (r))
            (group_inv (general_linear_group (k:A ring):(A^2^2)group)
              ((sg0:A^2^2->A^2^2) (t)))`] SUBST1_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`b0:A`; `group_inv
        (general_linear_group (k:A ring):(A^2^2)group) (t:A^2^2)`] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
        ORBU_USE_THEN "o3" [`t:A^2^2`] SUBST1_TAC THEN
        SUBGOAL_THEN `group_inv (general_linear_group (k:A ring):(A^2^2)group)
          (group_inv (general_linear_group (k:A ring):(A^2^2)group) (t:A^2^2))
            = t`
        SUBST1_TAC THENL
         [MATCH_MP_TAC GROUP_INV_INV THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]];
      DISCH_THEN(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `p:A^2^2`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `group_inv (general_linear_group (k:A ring):(A^2^2)group)
        (p:A^2^2)` THEN
      SUBGOAL_THEN
       `group_inv (general_linear_group (k:A ring):(A^2^2)group) (p:A^2^2) IN
         group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
        (sg0:A^2^2->A^2^2) p IN group_carrier
          (general_linear_group (k:A ring):(A^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "o1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ORBU_USE_THEN "tw0" [`group_inv (general_linear_group
        (k:A ring):(A^2^2)group) (p:A^2^2)`; `r:A^2^2`]
       SUBST1_TAC THEN
      ORBU_USE_THEN "o3" [`p:A^2^2`] SUBST1_TAC THEN
      SUBGOAL_THEN `group_inv (general_linear_group (k:A ring):(A^2^2)group)
        (group_inv (general_linear_group (k:A ring):(A^2^2)group)
          ((sg0:A^2^2->A^2^2) p)) = sg0 p`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_INV_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group (k:A ring):(A^2^2)group)
         (group_mul (general_linear_group (k:A ring):(A^2^2)group)
           (group_inv (general_linear_group (k:A ring):(A^2^2)group) p) r)
             ((sg0:A^2^2->A^2^2) p) IN
        group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      ORBU_USE_THEN "sc0"
       [`q:A^2^2`;
        `group_mul (general_linear_group (k:A ring):(A^2^2)group)
          (group_mul (general_linear_group (k:A ring):(A^2^2)group)
            (group_inv (general_linear_group (k:A ring):(A^2^2)group) p) r)
              ((sg0:A^2^2->A^2^2) p)`]
       SUBST1_TAC THEN
      EXISTS_TAC `a0:A` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* ---- further facts on the measures and the summands ---- *)
  SUBGOAL_THEN `!z. ring_unit (adele_ring (k:A ring)) z ==> ring_unit
    (adele_ring (k:A ring)) ((sgz:orbu_adele->orbu_adele) z)`
  (LABEL_TAC "z1") THENL
   [USE_THEN "zh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(general_linear_group(adele_ring
    (k:A ring)):(orbu_adele^2^2)group)`; `(general_linear_topology
      (adele_ring (k:A ring)) (adele_topology k):(orbu_adele^2^2)topology)`;
        `(@m:(orbu_adele^2^2)measure_space. haar_measure
          (general_linear_group(adele_ring (k:A ring)))
            (general_linear_topology (adele_ring k) (adele_topology k)) m)`]
    HAAR_MEASURE_SECOND_COUNTABLE_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "hg" ACCEPT_TAC; USE_THEN "sct" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hct" o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `idele_topology
    (k:A ring)`; `nuz:(orbu_adele)measure_space`]
    HAAR_MEASURE_SECOND_COUNTABLE_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hz" ACCEPT_TAC;
      MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
      USE_THEN "nf" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "zct" o el 1 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!c x. c IN IMAGE (ring_matrix_map (adele_map
     (k:A ring)):A^2^2->orbu_adele^2^2) (e0:A^2^2->bool) /\ x IN group_carrier
       (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
          ==> measure_integrable (restrict_measure nuz v)
            (\z. (chi:orbu_adele->complex) z *
              (f:orbu_adele^2^2->complex)(group_mul
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                    (group_mul (general_linear_group(adele_ring
                      (k:A ring)):(orbu_adele^2^2)group)
                        (group_inv (general_linear_group(adele_ring
                          (k:A ring)):(orbu_adele^2^2)group) x) (c))
                            ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))`
  (LABEL_TAC "fzi") THENL
   [MAP_EVERY X_GEN_TAC [`c:orbu_adele^2^2`; `x:orbu_adele^2^2`] THEN STRIP_TAC
     THEN
    MP_TAC(ISPECL
     [`IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
       (e0:A^2^2->bool)`; `\(c:orbu_adele^2^2) (d:orbu_adele^2^2).
         (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             ((ring_matrix_scalar (adele_ring
               (k:A ring)):orbu_adele->orbu_adele^2^2) b) (d))`;
      `{c:orbu_adele^2^2}`] EQUIVALENCE_REPRESENTATIVES_EXTEND) THEN
    REWRITE_TAC[SING_SUBSET; IN_SING] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "eqr" ACCEPT_TAC; USE_THEN "eqs" ACCEPT_TAC;
        USE_THEN "eqt" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        MESON_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:orbu_adele^2^2->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "cs" (MP_TAC o SPECL [`x:orbu_adele^2^2`;
      `u:orbu_adele^2^2->bool`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c:orbu_adele^2^2` o CONJUNCT1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN rs
        ==> restrict_measure (restrict_measure
          (@m:(orbu_adele^2^2)measure_space. haar_measure
            (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
                (det_norm_slab (k:A ring) alpha beta))
                  ((ds:A^2^2->orbu_adele^2^2->bool) r) =
            restrict_measure (@m:(orbu_adele^2^2)measure_space. haar_measure
              (general_linear_group(adele_ring (k:A ring)))
                (general_linear_topology (adele_ring k) (adele_topology k)) m)
                  (ds r)`
  (LABEL_TAC "rmd") THENL
   [X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
    USE_THEN "hsr" (MP_TAC o SPEC `r:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
      ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
    MATCH_MP_TAC RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
      USE_THEN "slm" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      USE_THEN "slm" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* ---- the unfolding modulo classes ---- *)
  MP_TAC(ISPECL
   [`subgroup_generated (general_linear_group(adele_ring
     (k:A ring)):(orbu_adele^2^2)group) (IMAGE
       (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         (group_carrier (general_linear_group (k:A ring):(A^2^2)group)))`;
           `group_mul (general_linear_group(adele_ring
             (k:A ring)):(orbu_adele^2^2)group)`; `restrict_measure
               (@m:(orbu_adele^2^2)measure_space. haar_measure
                 (general_linear_group(adele_ring (k:A ring)))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                     m) (det_norm_slab (k:A ring) alpha beta)`; `IMAGE
                       (ring_matrix_map (adele_map
                         (k:A ring)):A^2^2->orbu_adele^2^2)
                           (group_carrier (general_linear_group
                             (k:A ring):(A^2^2)group))`;
                              `s0:orbu_adele^2^2->bool`;
    `IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
      (e0:A^2^2->bool)`;
    `\(a:orbu_adele^2^2) (c:orbu_adele^2^2). group_mul
      (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
        (group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group) (a) (c))
            (group_inv (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)
                ((sgm:orbu_adele^2^2->orbu_adele^2^2) (a)))`;
    `\(c:orbu_adele^2^2) (d:orbu_adele^2^2).
      (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
          ((ring_matrix_scalar (adele_ring (k:A
            ring)):orbu_adele->orbu_adele^2^2) b) (d))`;
    `\(c:orbu_adele^2^2) (x:orbu_adele^2^2). measure_integral
      (restrict_measure nuz v) (\z. (chi:orbu_adele->complex) z *
        (f:orbu_adele^2^2->complex)(group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            (group_mul (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)
                (group_inv (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group) x) (c))
                    ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                      (general_linear_group(adele_ring
                        (k:A ring)):(orbu_adele^2^2)group)
                          ((ring_matrix_scalar
                            (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
                              z) x))))`;
    `\x:orbu_adele^2^2. Re(measure_integral (restrict_measure nuz omega)
      (\z. Cx(norm((chi:orbu_adele->complex) z)) * adelic_kernel_on (k:A ring)
        (e0:A^2^2->bool) (\y. Cx(norm((f:orbu_adele^2^2->complex) y))) x
          ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
            (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
              ((ring_matrix_scalar (adele_ring
                (k:A ring)):orbu_adele->orbu_adele^2^2) z) x))))`;
    `rs:A^2^2->bool`; `(ring_matrix_map (adele_map
      (k:A ring)):A^2^2->orbu_adele^2^2)`;
    `\r:A^2^2. IMAGE (ring_matrix_map (adele_map
      (k:A ring)):A^2^2->orbu_adele^2^2) ((hs:A^2^2->A^2^2->bool) r)`;
    `ds:A^2^2->orbu_adele^2^2->bool`; `e:A^2^2->real`]
   ORBU_UNFOLD_CLASSES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(* 1 to 5: the action on the slab, the rational points *)
      USE_THEN "ga" ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      USE_THEN "gs2" ACCEPT_TAC;
      USE_THEN "gcnt" ACCEPT_TAC;
      USE_THEN "fds" ACCEPT_TAC;
      (* 6: the twisted conjugation acts on the adelic images *)
      REWRITE_TAC[group_action; CONJUNCT2 SUBGROUP_GENERATED] THEN
      USE_THEN "gs2" (fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `t:A^2^2` THEN DISCH_TAC THEN X_GEN_TAC `q:A^2^2` THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `(q:A^2^2) IN group_carrier
          (general_linear_group (k:A ring):(A^2^2)group)` ASSUME_TAC THENL
         [USE_THEN "ek" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        ORBU_USE_THEN "tw0" [`t:A^2^2`; `q:A^2^2`] SUBST1_TAC THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "e3" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `c:orbu_adele^2^2` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(c:orbu_adele^2^2) IN group_carrier
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
            ASSUME_TAC THENL
         [USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        USE_THEN "m0" SUBST1_TAC THEN
        ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
        MAP_EVERY X_GEN_TAC
         [`a:orbu_adele^2^2`; `b:orbu_adele^2^2`; `c:orbu_adele^2^2`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         `(a:orbu_adele^2^2) IN group_carrier
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             /\
          (b:orbu_adele^2^2) IN group_carrier
            (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
              /\
          (c:orbu_adele^2^2) IN group_carrier
            (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)`
        STRIP_ASSUME_TAC THENL
         [REPEAT CONJ_TAC THENL
           [USE_THEN "gamc" MATCH_MP_TAC; USE_THEN "gamc" MATCH_MP_TAC;
            USE_THEN "ec" MATCH_MP_TAC] THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(sgm:orbu_adele^2^2->orbu_adele^2^2) a IN group_carrier
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             /\ (sgm:orbu_adele^2^2->orbu_adele^2^2) b IN group_carrier
               (general_linear_group(adele_ring
                 (k:A ring)):(orbu_adele^2^2)group)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "m1" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        ORBU_USE_THEN "m2" [`a:orbu_adele^2^2`; `b:orbu_adele^2^2`] SUBST1_TAC
          THEN
        ABBREV_TAC `sa = (sgm:orbu_adele^2^2->orbu_adele^2^2) a` THEN
          ABBREV_TAC `sb = (sgm:orbu_adele^2^2->orbu_adele^2^2) b` THEN
        ABBREV_TAC `gl = (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)` THEN GROUP_TAC];
      (* 7 to 10: the relation *)
      USE_THEN "eqr" ACCEPT_TAC;
      USE_THEN "eqs" ACCEPT_TAC;
      USE_THEN "eqt" ACCEPT_TAC;
      USE_THEN "eqc" ACCEPT_TAC;
      (* 11: invariance of the functions under the rational points *)
      MAP_EVERY X_GEN_TAC [`a:orbu_adele^2^2`; `c:orbu_adele^2^2`;
        `x:orbu_adele^2^2`] THEN
      USE_THEN "slc" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      MATCH_MP_TAC ORBI_INTEGRAL_EQ THEN
      USE_THEN "vc" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `z:orbu_adele` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) z` ASSUME_TAC THENL
       [USE_THEN "v1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
        ((sgz:orbu_adele->orbu_adele) z)` ASSUME_TAC THENL
       [USE_THEN "z1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `(a:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group) /\
        (c:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group) /\
        (x:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group) /\
        (ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
          z IN group_carrier (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group) /\
        (ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
          ((sgz:orbu_adele->orbu_adele) z) IN group_carrier
            (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "gamc" MATCH_MP_TAC; USE_THEN "ec" MATCH_MP_TAC;
          USE_THEN "hcs" MATCH_MP_TAC; USE_THEN "s1" MATCH_MP_TAC;
          USE_THEN "s1" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group) a x IN group_carrier
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             /\
        (sgm:orbu_adele^2^2->orbu_adele^2^2) a IN group_carrier
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            /\ (sgm:orbu_adele^2^2->orbu_adele^2^2) x IN group_carrier
              (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "m1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "m1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      ORBU_USE_THEN "m2" [`(ring_matrix_scalar
        (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) z`; `group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group) a
            x`] SUBST1_TAC THEN
      ORBU_USE_THEN "m2" [`a:orbu_adele^2^2`; `x:orbu_adele^2^2`] SUBST1_TAC
        THEN
      ORBU_USE_THEN "m2" [`(ring_matrix_scalar
        (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) z`;
          `x:orbu_adele^2^2`] SUBST1_TAC THEN
      ORBU_USE_THEN "sz" [`z:orbu_adele`] SUBST1_TAC THEN
      ORBU_USE_THEN "s5" [`(sgz:orbu_adele->orbu_adele) z`;
        `(sgm:orbu_adele^2^2->orbu_adele^2^2) a`] MP_TAC THEN
      ABBREV_TAC `su = (ring_matrix_scalar (adele_ring
        (k:A ring)):orbu_adele->orbu_adele^2^2)
          ((sgz:orbu_adele->orbu_adele) z)` THEN
      ABBREV_TAC `sa = (sgm:orbu_adele^2^2->orbu_adele^2^2) a` THEN ABBREV_TAC
        `sx = (sgm:orbu_adele^2^2->orbu_adele^2^2) x` THEN
      ABBREV_TAC `gl = (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group)` THEN GROUP_TAC;
      (* 12: equal functions for equivalent matrices *)
      MAP_EVERY X_GEN_TAC [`c:orbu_adele^2^2`; `d:orbu_adele^2^2`;
        `x:orbu_adele^2^2`] THEN
      USE_THEN "slc" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:orbu_adele` STRIP_ASSUME_TAC)
         ASSUME_TAC))) THEN
      USE_THEN "p3" (MP_TAC o SPEC `b:orbu_adele`) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:orbu_adele` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) a /\ ring_unit
        (adele_ring (k:A ring)) ((sgz:orbu_adele->orbu_adele) a)`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [USE_THEN "v1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "z1" MATCH_ACCEPT_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(x:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group) /\
        (d:orbu_adele^2^2) IN group_carrier (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group) /\
        (ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
          a IN group_carrier (general_linear_group(adele_ring
            (k:A ring)):(orbu_adele^2^2)group) /\
        (ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
          ((sgz:orbu_adele->orbu_adele) a) IN group_carrier
            (general_linear_group(adele_ring
              (k:A ring)):(orbu_adele^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "hcs" MATCH_MP_TAC; USE_THEN "ec" MATCH_MP_TAC;
          USE_THEN "s1" MATCH_MP_TAC; USE_THEN "s1" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`unit_group(adele_ring (k:A ring))`; `nuz:(orbu_adele)measure_space`;
         `v:orbu_adele->bool`; `a:orbu_adele`;
        `\z:orbu_adele. (chi:orbu_adele->complex) z *
          (f:orbu_adele^2^2->complex)(group_mul
            (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
              (group_mul (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  (group_inv (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group) x) (d))
                      ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                        (general_linear_group(adele_ring
                          (k:A ring)):(orbu_adele^2^2)group)
                            ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x)))`]
       MEASURE_INTEGRAL_RESTRICT_SUBGROUP_TRANSLATE) THEN
      REWRITE_TAC[ORBU_UG_MUL] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "zli" ACCEPT_TAC; USE_THEN "vs" ACCEPT_TAC;
          USE_THEN "vm" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC ORBI_INTEGRAL_EQ THEN
      USE_THEN "vc" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `z:orbu_adele` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) z` ASSUME_TAC THENL
       [USE_THEN "v1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      BINOP_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "chi" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      AP_TERM_TAC THEN
      UNDISCH_THEN `c = group_mul (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group) ((ring_matrix_scalar
          (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) b) d` SUBST1_TAC
            THEN
      UNDISCH_THEN `(sgz:orbu_adele->orbu_adele) a = b` (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(ring_matrix_scalar (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2)
         z IN group_carrier (general_linear_group(adele_ring
           (k:A ring)):(orbu_adele^2^2)group) /\
        group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x IN group_carrier
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group) /\
        (sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x) IN group_carrier
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC(TAUT
         `p /\ (p ==> q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "s1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "m1" MATCH_ACCEPT_TAC];
        ALL_TAC] THEN
      ORBU_USE_THEN "s3" [`a:orbu_adele`; `z:orbu_adele`] SUBST1_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group(adele_ring
         (k:A ring)):(orbu_adele^2^2)group) (group_mul
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             ((ring_matrix_scalar (adele_ring
               (k:A ring)):orbu_adele->orbu_adele^2^2) a)
                 ((ring_matrix_scalar (adele_ring
                   (k:A ring)):orbu_adele->orbu_adele^2^2) z)) x =
        group_mul (general_linear_group(adele_ring
          (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) a)
                (group_mul (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                    ((ring_matrix_scalar (adele_ring
                      (k:A ring)):orbu_adele->orbu_adele^2^2) z) x)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      ORBU_USE_THEN "m2" [`(ring_matrix_scalar
        (adele_ring (k:A ring)):orbu_adele->orbu_adele^2^2) a`; `group_mul
          (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
            ((ring_matrix_scalar (adele_ring
              (k:A ring)):orbu_adele->orbu_adele^2^2) z) x`]
       SUBST1_TAC THEN
      ORBU_USE_THEN "sz" [`a:orbu_adele`] SUBST1_TAC THEN
      ORBU_USE_THEN "s5" [`(sgz:orbu_adele->orbu_adele) a`; `d:orbu_adele^2^2`]
        MP_TAC THEN
      ABBREV_TAC `su = (ring_matrix_scalar (adele_ring
        (k:A ring)):orbu_adele->orbu_adele^2^2)
          ((sgz:orbu_adele->orbu_adele) a)` THEN ABBREV_TAC `yz =
            (sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
              (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  ((ring_matrix_scalar (adele_ring
                    (k:A ring)):orbu_adele->orbu_adele^2^2) z) x)` THEN
      ABBREV_TAC `gl = (general_linear_group(adele_ring
        (k:A ring)):(orbu_adele^2^2)group)` THEN GROUP_TAC;
      (* 13: the functions are measurable on the slab (Tonelli) *)
      X_GEN_TAC `c:orbu_adele^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:orbu_adele^2^2) IN group_carrier
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
          ASSUME_TAC THENL
       [USE_THEN "ec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`restrict_measure (@m:(orbu_adele^2^2)measure_space. haar_measure
         (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
             (det_norm_slab (k:A ring) alpha beta)`; `restrict_measure
               (nuz:(orbu_adele)measure_space) v`;
        `\p:orbu_adele^2^2#orbu_adele.
           (chi:orbu_adele->complex) (SND p) *
           (f:orbu_adele^2^2->complex)(group_mul
             (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group)
                (group_mul (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group)
                    (group_inv (general_linear_group(adele_ring
                      (k:A ring)):(orbu_adele^2^2)group) (FST p)) c)
                ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                  (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group)
                      ((ring_matrix_scalar (adele_ring
                        (k:A ring)):orbu_adele->orbu_adele^2^2) (SND p))
                          (FST p))))`]
       MEASURE_MEASURABLE_SECTION_INTEGRAL) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN CONJ_TAC THENL
         [USE_THEN "hsf" ACCEPT_TAC; USE_THEN "slm" ACCEPT_TAC];
        MATCH_MP_TAC SIGMA_FINITE_MEASURE_RESTRICT THEN CONJ_TAC THENL
         [USE_THEN "zsf" ACCEPT_TAC; USE_THEN "vm" ACCEPT_TAC];
        MATCH_MP_TAC MEASURE_MEASURABLE_PROD_RESTRICT_CONTINUOUS THEN
        MAP_EVERY EXISTS_TAC [`(general_linear_topology (adele_ring (k:A ring))
          (adele_topology k):(orbu_adele^2^2)topology)`; `idele_topology
            (k:A ring)`] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "sct" ACCEPT_TAC;
          MATCH_MP_TAC SECOND_COUNTABLE_IDELE_TOPOLOGY THEN
          USE_THEN "nf" ACCEPT_TAC;
          USE_THEN "hsf" ACCEPT_TAC; USE_THEN "zsf" ACCEPT_TAC;
          USE_THEN "hct" ACCEPT_TAC; USE_THEN "zct" ACCEPT_TAC;
          USE_THEN "hop" ACCEPT_TAC; USE_THEN "zop" ACCEPT_TAC;
          USE_THEN "slm" ACCEPT_TAC; USE_THEN "vm" ACCEPT_TAC;
          MATCH_MP_TAC ORBU_SUMMAND_CONTINUOUS THEN REPEAT CONJ_TAC THENL
           [USE_THEN "nf" ACCEPT_TAC; USE_THEN "chc" ACCEPT_TAC;
            USE_THEN "fc" ACCEPT_TAC; USE_THEN "sc" ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC]];
        X_GEN_TAC `x:orbu_adele^2^2` THEN
        USE_THEN "slc" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
        USE_THEN "fzi" MATCH_MP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "hcs" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
      (* 14: the dominating function is integrable over s0 *)
      USE_THEN "rm0" SUBST1_TAC THEN USE_THEN "kni" MP_TAC THEN
      REWRITE_TAC[measure_integrable] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF];
      (* 15: it dominates the sums over inequivalent matrices *)
      MAP_EVERY X_GEN_TAC [`x:orbu_adele^2^2`; `t:orbu_adele^2^2->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         (e0:A^2^2->bool)`; `\(c:orbu_adele^2^2) (d:orbu_adele^2^2).
           (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
             (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group)
                 ((ring_matrix_scalar (adele_ring
                   (k:A ring)):orbu_adele->orbu_adele^2^2) b) (d))`;
        `t:orbu_adele^2^2->bool`] EQUIVALENCE_REPRESENTATIVES_EXTEND) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "eqr" ACCEPT_TAC; USE_THEN "eqs" ACCEPT_TAC;
          USE_THEN "eqt" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:orbu_adele^2^2->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "cs" (MP_TAC o SPECL [`x:orbu_adele^2^2`;
        `u:orbu_adele^2^2->bool`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "s0c" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `t:orbu_adele^2^2->bool` o el 2 o CONJUNCTS)
        THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
      (* 16, 17: the representatives *)
      MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
        THEN CONJ_TAC THENL
       [MATCH_MP_TAC COUNTABLE_GL2_NUMBER_FIELD THEN USE_THEN "nf" ACCEPT_TAC;
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e0:A^2^2->bool` THEN
        CONJ_TAC THENL [USE_THEN "rse" ACCEPT_TAC; USE_THEN "es" ACCEPT_TAC]];
      X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "re" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      (* 18: every class has one representative *)
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\r:A^2^2. r IN rs`; `\r:A^2^2. (?a p. ring_unit k a /\ adele_map k a
         IN v /\ p IN group_carrier (general_linear_group
           (k:A ring):(A^2^2)group) /\ q = group_mul
             (general_linear_group (k:A ring):(A^2^2)group)
               ((ring_matrix_scalar (k:A ring):A->A^2^2) a)
                 (group_mul (general_linear_group (k:A ring):(A^2^2)group)
                   (group_mul (general_linear_group (k:A ring):(A^2^2)group)
                     (group_inv (general_linear_group (k:A ring):(A^2^2)group)
                       p) (r)) ((sg0:A^2^2->A^2^2) p)))`;
        `\r:A^2^2. ?a. a IN IMAGE (ring_matrix_map
          (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
            (group_carrier (general_linear_group (k:A ring):(A^2^2)group)) /\
              (?b. b IN principal_ideles (k:A ring) /\ b IN v /\
                (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
                  q = group_mul (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group)
                      ((ring_matrix_scalar (adele_ring
                        (k:A ring)):orbu_adele->orbu_adele^2^2) b)
                          (group_mul (general_linear_group(adele_ring
                            (k:A ring)):(orbu_adele^2^2)group)
                              (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) (a)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) r))
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2) (a)))))`]
       ORBU_EXISTS_UNIQUE_CONG) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "rq" MATCH_MP_TAC THEN CONJ_TAC THEN
        USE_THEN "ek" MATCH_MP_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "re" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
        USE_THEN "rep" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      (* 19: the groups hs r inside the stabilizers of the classes *)
      X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
      USE_THEN "hsr" (MP_TAC o SPEC `r:A^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        LABEL_TAC "h1" (el 0 (CONJUNCTS th)) THEN
        LABEL_TAC "h4" (el 3 (CONJUNCTS th)) THEN
        LABEL_TAC "h5" (el 4 (CONJUNCTS th))) THEN
      SUBGOAL_THEN `(r:A^2^2) IN group_carrier
        (general_linear_group (k:A ring):(A^2^2)group)` ASSUME_TAC THENL
       [USE_THEN "ek" MATCH_MP_TAC THEN USE_THEN "re" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!t. t IN (hs:A^2^2->A^2^2->bool) r ==> t IN group_carrier
         (general_linear_group (k:A ring):(A^2^2)group)`
      (LABEL_TAC "h0") THENL
       [USE_THEN "h1" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         ((hs:A^2^2->A^2^2->bool) r) SUBSET IMAGE
           (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
             (group_carrier (general_linear_group (k:A ring):(A^2^2)group))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[SUBSET] THEN
        USE_THEN "h0" ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN CONJ_TAC THENL
       [USE_THEN "gsub" (fun th -> REWRITE_TAC
         [MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ th]) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
          EXISTS_TAC `(general_linear_group (k:A ring):(A^2^2)group)` THEN
            CONJ_TAC THENL
           [MATCH_MP_TAC GROUP_MONOMORPHISM_IMP_HOMOMORPHISM THEN
            USE_THEN "mono" ACCEPT_TAC;
            USE_THEN "h1" ACCEPT_TAC];
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `t:A^2^2` THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `(t:A^2^2) IN group_carrier
          (general_linear_group (k:A ring):(A^2^2)group)` ASSUME_TAC THENL
         [USE_THEN "h0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        ORBU_USE_THEN "stb" [`r:A^2^2`; `t:A^2^2`] SUBST1_TAC THEN
        USE_THEN "h4" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "h5" (DISJ_CASES_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c1"))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:A^2^2`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2"))))))) THENL
       [DISJ1_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `t:A^2^2` THEN
        DISCH_TAC THEN
        ORBU_USE_THEN "stb" [`r:A^2^2`; `t:A^2^2`] SUBST1_TAC THEN
        DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        USE_THEN "c1" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `(ring_matrix_map (adele_map
        (k:A ring)):A^2^2->orbu_adele^2^2) w` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `t:A^2^2` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(t:A^2^2) IN group_carrier
          (general_linear_group (k:A ring):(A^2^2)group)` ASSUME_TAC THENL
         [USE_THEN "h0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `(w:A^2^2) = t` SUBST_ALL_TAC THENL
         [ORBU_USE_THEN "r4" [`w:A^2^2`; `t:A^2^2`]
           (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
          FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
        ORBU_USE_THEN "stb" [`r:A^2^2`; `w:A^2^2`] SUBST1_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `t:A^2^2` THEN
      DISCH_TAC THEN
      ORBU_USE_THEN "stb" [`r:A^2^2`; `t:A^2^2`] SUBST1_TAC THEN
      DISCH_TAC THEN USE_THEN "c2" (MP_TAC o SPEC `t:A^2^2`) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN DISJ_CASES_TAC THENL
       [DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN
        SUBGOAL_THEN `group_inv (general_linear_group (k:A ring):(A^2^2)group)
          (w:A^2^2) IN group_carrier (general_linear_group
            (k:A ring):(A^2^2)group)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        ORBU_USE_THEN "r3" [`w:A^2^2`] (SUBST1_TAC o SYM) THEN
        ORBU_USE_THEN "r2" [`group_inv (general_linear_group
          (k:A ring):(A^2^2)group) (w:A^2^2)`; `t:A^2^2`]
         (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
      (* 20: the given fundamental domains *)
      X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
      USE_THEN "hsr" (MP_TAC o SPEC `r:A^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS)];
    ALL_TAC] THEN
  (* ---- the assembly ---- *)
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "u2")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC USUMMABLE_EQ THEN
    EXISTS_TAC
     `\r:A^2^2. measure_integral (restrict_measure
       (restrict_measure (@m:(orbu_adele^2^2)measure_space. haar_measure
         (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
             (det_norm_slab (k:A ring) alpha beta)) (ds r))
                  (\x. measure_integral (restrict_measure nuz v)
                    (\z. (chi:orbu_adele->complex) z *
                      (f:orbu_adele^2^2->complex)(group_mul
                        (general_linear_group(adele_ring
                          (k:A ring)):(orbu_adele^2^2)group)
                            (group_mul (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              (group_inv (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group) x)
                              ((ring_matrix_map
                              (adele_map (k:A ring)):A^2^2->orbu_adele^2^2) r))
                              ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                              (general_linear_group(adele_ring
                              (k:A ring)):(orbu_adele^2^2)group)
                              ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x)))))`
                              THEN
    CONJ_TAC THENL
     [X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ORBU_USE_THEN "rmd" [`r:A^2^2`] SUBST1_TAC THEN REFL_TAC;
      USE_THEN "u1" ACCEPT_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `chi':orbu_adele->complex` THEN DISCH_THEN(LABEL_TAC "cut") THEN
  MP_TAC(ISPECL
   [`IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
     (e0:A^2^2->bool)`; `\(c:orbu_adele^2^2) (d:orbu_adele^2^2).
       (?b. b IN principal_ideles (k:A ring) /\ b IN v /\ c = group_mul
         (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
           ((ring_matrix_scalar (adele_ring (k:A
             ring)):orbu_adele->orbu_adele^2^2) b) (d))`;
    `{}:orbu_adele^2^2->bool`] EQUIVALENCE_REPRESENTATIVES_EXTEND) THEN
  REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "eqr" ACCEPT_TAC; USE_THEN "eqs" ACCEPT_TAC;
      USE_THEN "eqt" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:orbu_adele^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  USE_THEN "u2" (MP_TAC o SPEC `u:orbu_adele^2^2->bool`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rm0" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "u3") THEN
  TRANS_TAC EQ_TRANS
   `measure_integral (restrict_measure (@m:(orbu_adele^2^2)measure_space.
     haar_measure (general_linear_group(adele_ring (k:A ring)))
       (general_linear_topology (adele_ring k) (adele_topology k)) m) s0)
      (\x. family_sum u (\c. measure_integral (restrict_measure nuz v)
        (\z. (chi:orbu_adele->complex) z *
          (f:orbu_adele^2^2->complex)(group_mul
            (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
              (group_mul (general_linear_group(adele_ring
                (k:A ring)):(orbu_adele^2^2)group)
                  (group_inv (general_linear_group(adele_ring
                    (k:A ring)):(orbu_adele^2^2)group) x) (c))
                      ((sgm:orbu_adele^2^2->orbu_adele^2^2)(group_mul
                        (general_linear_group(adele_ring
                          (k:A ring)):(orbu_adele^2^2)group)
                            ((ring_matrix_scalar
                              (adele_ring (k:A
                              ring)):orbu_adele->orbu_adele^2^2) z) x))))))`
                              THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ORBI_INTEGRAL_EQ THEN
    USE_THEN "s0m" (fun th ->
      REWRITE_TAC[MATCH_MP RESTRICT_MEASURE th]) THEN
    X_GEN_TAC `x:orbu_adele^2^2` THEN DISCH_TAC THEN
    USE_THEN "cs" (MP_TAC o SPECL [`x:orbu_adele^2^2`;
      `u:orbu_adele^2^2->bool`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "s0c" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `chi':orbu_adele->complex` o el 3 o CONJUNCTS)
      THEN
    ANTS_TAC THENL [USE_THEN "cut" ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    USE_THEN "u3" SUBST1_TAC THEN MATCH_MP_TAC USUM_EQ THEN
    X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN ORBU_USE_THEN "rmd" [`r:A^2^2`] SUBST1_TAC THEN
    REFL_TAC]);;

(* ========================================================================= *)
(* PART 4. The lower side: fundamental domains of subgroups of the rational  *)
(* points in the slab (ORB_SLAB_DOMAIN_SUBGROUP), the stabilizers of the     *)
(* classes of elliptic elements, ORB_UNFOLD_LOWER_OPEN and ORB_UNFOLD_LOWER. *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Scalar multiples of elliptic elements are elliptic (any commutative       *)
(* ring), and -1 is not 1 in characteristic 0.                               *)
(* ------------------------------------------------------------------------- *)

let ORBU_ELLIPTIC_CELL_SCALAR = prove
 (`!(k:A ring) u (c:A^2^2).
        ring_unit k u /\ c IN gl2_elliptic_cell k
        ==> group_mul (general_linear_group (k:A ring):(A^2^2)group)
          ((ring_matrix_scalar (k:A ring):A->A^2^2) u) c IN gl2_elliptic_cell
            k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `ring_matrix k (c:A^2^2) /\ (u:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(c:A^2^2) IN group_carrier
       (general_linear_group (k:A ring):(A^2^2)group)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul (general_linear_group (k:A ring):(A^2^2)group)
    ((ring_matrix_scalar (k:A ring):A->A^2^2) u) c IN group_carrier
      (general_linear_group (k:A ring):(A^2^2)group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CONTRAPOS_THM] THEN REWRITE_TAC[ORBU_GL_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_SCALAR_MUL;
               DIMINDEX_2] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A^2^2`] RING_MATRIX_DET) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_matrix_trace k (c:A^2^2)`,`t:A`) THEN
  SPEC_TAC(`ring_matrix_det k (c:A^2^2)`,`d:A`) THEN
  SPEC_TAC(`ring_inv k (u:A)`,`w:A`) THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`ring_mul k w (x:A)`; `ring_mul k w (y:A)`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN RING_TAC);;

let ORBU_NEG_1_NE_1 = prove
 (`!k:A ring. ring_char k = 0 ==> ~(ring_neg k (ring_1 k) = ring_1 k)`,
  GEN_TAC THEN REWRITE_TAC[RING_CHAR_EQ_0] THEN
  DISCH_THEN(MP_TAC o SPEC `1 + 1`) THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
  REWRITE_TAC[ARITH; CONTRAPOS_THM] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The rational points act on the slab and preserve the restricted Haar      *)
(* measure; subgroups of the rational points have fundamental domains.       *)
(* ------------------------------------------------------------------------- *)

let ORBU_SLAB_ACTION_FACTS = prove
 (`!(k:A ring) alpha beta s0.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0
     ==> group_action (subgroup_generated (general_linear_group(adele_ring
       (k:A ring)):(orbu_adele^2^2)group) (IMAGE
         (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
           (group_carrier (general_linear_group (k:A ring):(A^2^2)group))))
             (measure_carrier (restrict_measure
               (@m:(orbu_adele^2^2)measure_space. haar_measure
                 (general_linear_group(adele_ring (k:A ring)))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                     m) (det_norm_slab (k:A ring) alpha beta)))
                       (group_mul (general_linear_group(adele_ring
                         (k:A ring)):(orbu_adele^2^2)group)) /\
         (!z. z IN group_carrier (subgroup_generated
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             (IMAGE (ring_matrix_map (adele_map
               (k:A ring)):A^2^2->orbu_adele^2^2)
                 (group_carrier (general_linear_group
                   (k:A ring):(A^2^2)group))))
              ==> pushforward_measure (group_mul
                (general_linear_group(adele_ring
                  (k:A ring)):(orbu_adele^2^2)group) z)
                    (measure_carrier (restrict_measure
                      (@m:(orbu_adele^2^2)measure_space. haar_measure
                        (general_linear_group(adele_ring (k:A ring)))
                          (general_linear_topology (adele_ring k)
                            (adele_topology k)) m)
                              (det_norm_slab (k:A ring) alpha beta)))
                              (restrict_measure
                              (@m:(orbu_adele^2^2)measure_space. haar_measure
                              (general_linear_group(adele_ring (k:A ring)))
                              (general_linear_topology (adele_ring k)
                              (adele_topology k)) m)
                              (det_norm_slab (k:A ring) alpha beta)) =
                              restrict_measure
                              (@m:(orbu_adele^2^2)measure_space. haar_measure
                              (general_linear_group(adele_ring (k:A ring)))
                              (general_linear_topology (adele_ring k)
                              (adele_topology k)) m)
                              (det_norm_slab (k:A ring) alpha beta)) /\
         IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
           (group_carrier (general_linear_group (k:A ring):(A^2^2)group))
             subgroup_of (general_linear_group(adele_ring
               (k:A ring)):(orbu_adele^2^2)group) /\ IMAGE
                 (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
                   (group_carrier (general_linear_group
                     (k:A ring):(A^2^2)group)) subgroup_of subgroup_generated
                       (general_linear_group(adele_ring
                         (k:A ring)):(orbu_adele^2^2)group)
                           (IMAGE (ring_matrix_map
                             (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
                              (group_carrier
                              (general_linear_group (k:A ring):(A^2^2)group)))
                              /\
         COUNTABLE (IMAGE (ring_matrix_map (adele_map
           (k:A ring)):A^2^2->orbu_adele^2^2)
             (group_carrier (general_linear_group (k:A ring):(A^2^2)group))) /\
         fundamental_domain (IMAGE (ring_matrix_map
           (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
             (group_carrier (general_linear_group (k:A ring):(A^2^2)group)))
               (group_mul (general_linear_group(adele_ring
                 (k:A ring)):(orbu_adele^2^2)group))
                   (restrict_measure (@m:(orbu_adele^2^2)measure_space.
                     haar_measure (general_linear_group(adele_ring (k:A ring)))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m)
                           (det_norm_slab (k:A ring) alpha beta)) s0 /\
         det_norm_slab (k:A ring) alpha beta IN measure_sets
           (@m:(orbu_adele^2^2)measure_space. haar_measure
             (general_linear_group(adele_ring (k:A ring)))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:orbu_adele^2^2->bool`]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["gsub"; "gcnt"; "hli"; "slm"; "fds"] THEN
  MP_TAC(SPEC `k:A ring` ORBU_RATIONAL_POINTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "r1" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!a x. a IN IMAGE (ring_matrix_map (adele_map
     (k:A ring)):A^2^2->orbu_adele^2^2) (group_carrier
       (general_linear_group (k:A ring):(A^2^2)group)) /\ x IN det_norm_slab
         (k:A ring) alpha beta ==> group_mul
           (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)
             a x IN det_norm_slab (k:A ring) alpha beta`
  (LABEL_TAC "slst") THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:A^2^2` THEN DISCH_TAC THEN X_GEN_TAC `x:orbu_adele^2^2` THEN
    REWRITE_TAC[det_norm_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(ring_matrix_map (adele_map
      (k:A ring)):A^2^2->orbu_adele^2^2) q IN group_carrier
        (general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`
          ASSUME_TAC THENL
     [USE_THEN "r1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ORBU_GL_MUL] THEN
    ASM_SIMP_TAC[IDELE_NORM_DET_RING_MATRIX_MUL; IDELE_NORM_DET_GLOBAL_POINTS;
                 REAL_MUL_LID] THEN
    REWRITE_TAC[GSYM ORBU_GL_MUL] THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring (k:A ring)):(orbu_adele^2^2)group)`;
     `(@m:(orbu_adele^2^2)measure_space. haar_measure
       (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring k) (adele_topology k)) m)`;
           `IMAGE (ring_matrix_map (adele_map
             (k:A ring)):A^2^2->orbu_adele^2^2)
               (group_carrier (general_linear_group (k:A ring):(A^2^2)group))`;
                 `det_norm_slab (k:A ring) alpha beta`]
   LEFT_INVARIANT_RESTRICT_GROUP_ACTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hli" ACCEPT_TAC; USE_THEN "gsub" ACCEPT_TAC;
      USE_THEN "slm" ACCEPT_TAC; USE_THEN "slst" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ga") (LABEL_TAC "pf")) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ga" ACCEPT_TAC;
    USE_THEN "pf" ACCEPT_TAC;
    USE_THEN "gsub" ACCEPT_TAC;
    USE_THEN "gsub" (fun th ->
      REWRITE_TAC[MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ th]) THEN
    REWRITE_TAC[SUBSET_REFL] THEN USE_THEN "gsub" ACCEPT_TAC;
    USE_THEN "gcnt" ACCEPT_TAC;
    USE_THEN "fds" ACCEPT_TAC;
    USE_THEN "slm" ACCEPT_TAC]);;

let ORB_SLAB_DOMAIN_SUBGROUP = prove
 (`!(k:A ring) alpha beta s0 (hs:A^2^2->bool).
   number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
   hs subgroup_of (general_linear_group k:(A^2^2)group)
   ==> ?dc. dc SUBSET det_norm_slab k alpha beta /\
            fundamental_domain (IMAGE (ring_matrix_map (adele_map k)) hs)
              (\a x. ring_matrix_mul (adele_ring k) a x)
                (restrict_measure (@m. haar_measure
                  (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab k alpha beta)) dc`,
  REWRITE_TAC[ORBU_GL_MUL_ETA; GSYM ORBU_GL_MUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
    `s0:orbu_adele^2^2->bool`]
    ORBU_SLAB_ACTION_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["ga"; "pf"; "gsub"; "gs2"; "gcnt"; "fds"; "slm"] THEN
  SUBGOAL_THEN `IMAGE (ring_matrix_map (adele_map
    (k:A ring)):A^2^2->orbu_adele^2^2) (hs:A^2^2->bool) SUBSET IMAGE
      (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
        (group_carrier (general_linear_group (k:A ring):(A^2^2)group))`
          ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_SUBSET THEN
    UNDISCH_TAC `(hs:A^2^2->bool) subgroup_of
      (general_linear_group (k:A ring):(A^2^2)group)` THEN
    SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (general_linear_group(adele_ring
     (k:A ring)):(orbu_adele^2^2)group) (IMAGE
       (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
         (group_carrier (general_linear_group (k:A ring):(A^2^2)group)))`;
           `group_mul (general_linear_group(adele_ring
             (k:A ring)):(orbu_adele^2^2)group)`; `restrict_measure
               (@m:(orbu_adele^2^2)measure_space. haar_measure
                 (general_linear_group(adele_ring (k:A ring)))
                   (general_linear_topology (adele_ring k) (adele_topology k))
                     m) (det_norm_slab (k:A ring) alpha beta)`; `IMAGE
                       (ring_matrix_map (adele_map
                         (k:A ring)):A^2^2->orbu_adele^2^2)
                           (group_carrier (general_linear_group
                             (k:A ring):(A^2^2)group))`;
    `IMAGE (ring_matrix_map (adele_map (k:A ring)):A^2^2->orbu_adele^2^2)
      (hs:A^2^2->bool)`; `s0:orbu_adele^2^2->bool`]
   FUNDAMENTAL_DOMAIN_SUBGROUP_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ga" ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      USE_THEN "gs2" ACCEPT_TAC;
      USE_THEN "gsub" (fun th -> REWRITE_TAC
       [MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ th]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `(general_linear_group (k:A ring):(A^2^2)group)` THEN
          CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
          MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
          MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "gcnt" ACCEPT_TAC;
      USE_THEN "fds" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `dc:orbu_adele^2^2->bool`) THEN
  EXISTS_TAC `dc:orbu_adele^2^2->bool` THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [fundamental_domain]) THEN
    USE_THEN "slm" (fun th -> SIMP_TAC[RESTRICT_MEASURE; th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The stabilizer of the class of an elliptic r modulo the scalars of v      *)
(* (the b in k with adele_map k b in v): the centralizer of r, of index 2 in *)
(* it exactly if r has trace 0 and -1 is a scalar of v                       *)
(* (ORB_STABILIZER_ELLIPTIC). In the form of the hypothesis of               *)
(* ORBU_UNFOLD_GENERAL for the identity twist.                               *)
(* ------------------------------------------------------------------------- *)

let ORBU_LOWER_STABILIZER = prove
 (`!(k:A ring) v (r:A^2^2).
     number_field k /\ v subgroup_of unit_group(adele_ring (k:A ring)) /\ r IN
       gl2_elliptic_cell k
     ==> group_centralizer (general_linear_group (k:A ring):(A^2^2)group)
       {r:A^2^2} subgroup_of (general_linear_group (k:A ring):(A^2^2)group) /\
         (!t. t IN group_centralizer (general_linear_group
           (k:A ring):(A^2^2)group) {r:A^2^2} ==>
             (?b. ring_unit k b /\ adele_map k b IN v /\ group_mul
               (general_linear_group (k:A ring):(A^2^2)group)
                 (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t)
                   (r)) (group_inv (general_linear_group
                     (k:A ring):(A^2^2)group) (t)) = group_mul
                       (general_linear_group (k:A ring):(A^2^2)group)
                         ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r))) /\
         ((if ring_matrix_trace k r = ring_0 k /\ adele_map k
           (ring_neg k (ring_1 k)) IN v then &1 / &2 else &1) = &1 /\
          (!t. t IN group_carrier (general_linear_group
            (k:A ring):(A^2^2)group) /\ (?b. ring_unit k b /\ adele_map k b IN
              v /\ group_mul (general_linear_group (k:A ring):(A^2^2)group)
                (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t)
                  (r)) (group_inv (general_linear_group
                    (k:A ring):(A^2^2)group) (t)) = group_mul
                      (general_linear_group (k:A ring):(A^2^2)group)
                        ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r)) ==> t
                          IN group_centralizer
                            (general_linear_group (k:A ring):(A^2^2)group)
                              {r:A^2^2}) \/
          (if ring_matrix_trace k r = ring_0 k /\ adele_map k
            (ring_neg k (ring_1 k)) IN v then &1 / &2 else &1) = &1 / &2 /\
          ?w. w IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
            /\ ~(w IN group_centralizer (general_linear_group
              (k:A ring):(A^2^2)group) {r:A^2^2}) /\
                (?b. ring_unit k b /\ adele_map k b IN v /\ group_mul
                  (general_linear_group (k:A ring):(A^2^2)group)
                    (group_mul (general_linear_group (k:A ring):(A^2^2)group)
                      (w) (r)) (group_inv (general_linear_group
                        (k:A ring):(A^2^2)group) (w)) = group_mul
                          (general_linear_group (k:A ring):(A^2^2)group)
                            ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r))
                              /\
              !t. t IN group_carrier (general_linear_group
                (k:A ring):(A^2^2)group) /\ (?b. ring_unit k b /\ adele_map k b
                  IN v /\ group_mul (general_linear_group
                    (k:A ring):(A^2^2)group)
                      (group_mul (general_linear_group (k:A ring):(A^2^2)group)
                        (t) (r)) (group_inv (general_linear_group
                          (k:A ring):(A^2^2)group) (t)) = group_mul
                            (general_linear_group (k:A ring):(A^2^2)group)
                              ((ring_matrix_scalar (k:A ring):A->A^2^2) b) (r))
                  ==> t IN group_centralizer
                    (general_linear_group (k:A ring):(A^2^2)group) {r:A^2^2} \/
                      group_mul (general_linear_group (k:A ring):(A^2^2)group)
                        (group_inv (general_linear_group
                          (k:A ring):(A^2^2)group) w) t IN group_centralizer
                            (general_linear_group (k:A ring):(A^2^2)group)
                              {r:A^2^2})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ ring_char k = 0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NUMBER_FIELD_IMP_FIELD THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `number_field (k:A ring)` THEN SIMP_TAC[number_field]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:A^2^2) IN group_carrier (general_linear_group
    (k:A ring):(A^2^2)group)` (LABEL_TAC "rc") THENL
   [UNDISCH_TAC `(r:A^2^2) IN gl2_elliptic_cell k` THEN
    REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_centralizer (general_linear_group (k:A ring):(A^2^2)group)
     {r:A^2^2} <=>
        t IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
          group_mul (general_linear_group (k:A ring):(A^2^2)group) t r =
            group_mul (general_linear_group (k:A ring):(A^2^2)group) r t`
  (LABEL_TAC "cen") THENL
   [GEN_TAC THEN REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    USE_THEN "rc" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` (INST_TYPE [`:2`,`:N`] ORBU_SCALAR_FACTS)) THEN
  ORBU_LABEL_CONJ_TAC ["k1"; "k2"; "k3"; "k4"; "k5"; "k6"] THEN
  SUBGOAL_THEN `ring_unit (k:A ring) (ring_1 k) /\ ring_unit k
    (ring_neg (k:A ring) (ring_1 k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_UNIT_1] THEN MATCH_MP_TAC RING_UNIT_NEG THEN
    REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_matrix_scalar (k:A ring):A->A^2^2)
    (ring_neg (k:A ring) (ring_1 k)) IN group_carrier
      (general_linear_group (k:A ring):(A^2^2)group)` (LABEL_TAC "sn") THENL
   [USE_THEN "k1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `adele_map (k:A ring) (ring_1 k) IN v` (LABEL_TAC "a1") THENL
   [MP_TAC(SPEC `k:A ring` ORBU_RATIONAL_POINTS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o el 6 o CONJUNCTS) THEN
    UNDISCH_TAC `v subgroup_of unit_group(adele_ring (k:A ring))` THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* ORB_STABILIZER_ELLIPTIC in terms of products *)
  SUBGOAL_THEN
   `!t b. t IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
     ring_unit k b /\
          group_mul (general_linear_group (k:A ring):(A^2^2)group)
            (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t) r)
              (group_inv (general_linear_group (k:A ring):(A^2^2)group) (t)) =
                group_mul (general_linear_group (k:A ring):(A^2^2)group)
                  ((ring_matrix_scalar (k:A ring):A->A^2^2) b) r
          ==> b = ring_1 k \/
              b = ring_neg (k:A ring) (ring_1 k) /\ ring_matrix_trace k r =
                ring_0 k`
  (LABEL_TAC "st2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `r:A^2^2`; `b:A`] ORB_STABILIZER_ELLIPTIC) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
    EXISTS_TAC `t:A^2^2` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_conjugation; GSYM ORBU_GL_MUL] THEN
    UNDISCH_THEN `group_mul (general_linear_group (k:A ring):(A^2^2)group)
      (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t) r)
        (group_inv (general_linear_group (k:A ring):(A^2^2)group) (t)) =
          group_mul (general_linear_group (k:A ring):(A^2^2)group)
            ((ring_matrix_scalar (k:A ring):A->A^2^2) b) r`
     (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "rc" ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace k (r:A^2^2) = ring_0 k
    ==> ?w. w IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)
      /\
            group_mul (general_linear_group (k:A ring):(A^2^2)group)
              (group_mul (general_linear_group (k:A ring):(A^2^2)group) (w) r)
                (group_inv (general_linear_group (k:A ring):(A^2^2)group) (w))
                  = group_mul (general_linear_group (k:A ring):(A^2^2)group)
                    ((ring_matrix_scalar (k:A ring):A->A^2^2)
                      (ring_neg (k:A ring) (ring_1 k))) r`
  (LABEL_TAC "st3") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `r:A^2^2`; `ring_neg (k:A ring) (ring_1 k)`]
      ORB_STABILIZER_ELLIPTIC) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[group_conjugation; GSYM ORBU_GL_MUL] THEN DISCH_TAC THEN
    EXISTS_TAC `w:A^2^2` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "rc" ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier (general_linear_group (k:A ring):(A^2^2)group) /\
        group_mul (general_linear_group (k:A ring):(A^2^2)group)
          (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t) r)
            (group_inv (general_linear_group (k:A ring):(A^2^2)group) (t)) =
              group_mul (general_linear_group (k:A ring):(A^2^2)group)
                ((ring_matrix_scalar (k:A ring):A->A^2^2) (ring_1 k)) r
        ==> t IN group_centralizer (general_linear_group
          (k:A ring):(A^2^2)group) {r:A^2^2}`
  (LABEL_TAC "c1") THENL
   [GEN_TAC THEN USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "k2" SUBST1_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN GROUP_TAC;
    ALL_TAC] THEN
  (* the three statements *)
  CONJ_TAC THENL [REWRITE_TAC[SUBGROUP_GROUP_CENTRALIZER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:A^2^2` THEN USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN EXISTS_TAC `ring_1 (k:A ring)` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "a1" ACCEPT_TAC;
      USE_THEN "k2" SUBST1_TAC THEN
      UNDISCH_THEN `group_mul (general_linear_group (k:A ring):(A^2^2)group) t
        r = group_mul (general_linear_group (k:A ring):(A^2^2)group) r t`
          SUBST1_TAC THEN
      GROUP_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_matrix_trace k (r:A^2^2) = ring_0 k /\ adele_map k
     (ring_neg (k:A ring) (ring_1 k)) IN v`
  THENL
   [DISJ2_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    POP_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    USE_THEN "st3" MP_TAC THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:A^2^2` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      (* w does not commute with r: otherwise -1 = 1 *)
      USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
      MP_TAC(SPEC `k:A ring` ORBU_NEG_1_NE_1) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[] THEN
      USE_THEN "k6" (fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
      USE_THEN "k2" SUBST1_TAC THEN
      UNDISCH_TAC `group_mul (general_linear_group (k:A ring):(A^2^2)group)
        (group_mul (general_linear_group (k:A ring):(A^2^2)group) (w) r)
          (group_inv (general_linear_group (k:A ring):(A^2^2)group) (w)) =
            group_mul (general_linear_group (k:A ring):(A^2^2)group)
              ((ring_matrix_scalar (k:A ring):A->A^2^2)
                (ring_neg (k:A ring) (ring_1 k))) r` THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `sn = (ring_matrix_scalar (k:A ring):A->A^2^2)
        (ring_neg (k:A ring) (ring_1 k))` THEN GROUP_TAC;
      EXISTS_TAC `ring_neg (k:A ring) (ring_1 k)` THEN REPEAT CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:A^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
      USE_THEN "st2" (MP_TAC o SPECL [`t:A^2^2`; `b:A`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THENL
       [DISJ1_TAC THEN USE_THEN "c1" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
        SUBGOAL_THEN `group_inv (general_linear_group (k:A ring):(A^2^2)group)
          (w:A^2^2) IN group_carrier (general_linear_group
            (k:A ring):(A^2^2)group)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `group_mul (general_linear_group (k:A ring):(A^2^2)group)
          (group_mul (general_linear_group (k:A ring):(A^2^2)group) (w) r)
            (group_inv (general_linear_group (k:A ring):(A^2^2)group) (w)) =
              group_mul (general_linear_group (k:A ring):(A^2^2)group)
                (group_mul (general_linear_group (k:A ring):(A^2^2)group) (t)
                  r) (group_inv (general_linear_group (k:A ring):(A^2^2)group)
                    (t))` MP_TAC THENL
         [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        GROUP_TAC]];
    DISJ1_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    USE_THEN "st2" (MP_TAC o SPECL [`t:A^2^2`; `b:A`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THENL
     [USE_THEN "c1" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC
       `~(ring_matrix_trace k (r:A^2^2) = ring_0 k /\
          adele_map k (ring_neg (k:A ring) (ring_1 k)) IN v)` THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The lower unfolding for an open subgroup v of the ideles: the general     *)
(* theorem for the identity twist, the elliptic cell and the centralizers.   *)
(* ------------------------------------------------------------------------- *)

let ORB_UNFOLD_LOWER_OPEN = prove
 (`!(k:A ring) alpha beta s0 nuz omega chi f v rs ds.
   number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
   continuous_map (idele_topology k,euclidean) chi /\
   (!a z. a IN principal_ideles k /\ ring_unit (adele_ring k) z
          ==> chi(ring_mul (adele_ring k) a z) = chi z) /\
   continuous_map (general_linear_topology (adele_ring k)
     (adele_topology k),euclidean) (f) /\
   (?c. compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     c /\
        !x. ~(x IN c) ==> (f) x = Cx(&0)) /\
   v subgroup_of unit_group(adele_ring k) /\ open_in (idele_topology k) v /\
   rs SUBSET gl2_elliptic_cell k /\
   (!c. c IN gl2_elliptic_cell k
        ==> ?!r. r IN rs /\
                 ?a p. ring_unit k a /\ adele_map k a IN v /\ p IN
                   group_carrier(general_linear_group k:(A^2^2)group) /\
                       c = ring_matrix_mul k (ring_matrix_scalar k (a))
                         (ring_matrix_mul k (ring_matrix_mul k
                           (group_inv (general_linear_group k:(A^2^2)group)
                             (p)) (r)) (p))) /\
   (!r. r IN rs ==> ds r SUBSET det_norm_slab k alpha beta /\
   fundamental_domain (IMAGE (ring_matrix_map (adele_map k))
     (group_centralizer (general_linear_group k:(A^2^2)group) {r}))
       (\a x. ring_matrix_mul (adele_ring k) a x)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (det_norm_slab k alpha beta)) (ds r))
   ==> family_summable rs (\r. measure_integral (restrict_measure
     (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (ds r))
     (\x. measure_integral (restrict_measure nuz v)
            (\z. chi z * f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (group_inv (general_linear_group(adele_ring
                  k):(orbu_adele^2^2)group) x)
                    (ring_matrix_map (adele_map k) (r):(orbu_adele^2^2)))
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) (z)) (x)))))) /\
       cbd_elliptic_side k s0 nuz omega
         (\z. if z IN group_setmul (unit_group(adele_ring k))
           (principal_ideles k) v
              then chi z else Cx(&0)) f =
       family_sum rs
        (\r. Cx(if ring_matrix_trace k r = ring_0 k /\
                   adele_map k (ring_neg k (ring_1 k)) IN v
                then &1 / &2 else &1) *
             measure_integral (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m)
            (ds r))
     (\x. measure_integral (restrict_measure nuz v)
            (\z. chi z * f(ring_matrix_mul (adele_ring k)
              (ring_matrix_mul (adele_ring k)
                (group_inv (general_linear_group(adele_ring
                  k):(orbu_adele^2^2)group) x)
                    (ring_matrix_map (adele_map k) (r):(orbu_adele^2^2)))
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) (z)) (x))))))`,
  REWRITE_TAC[cbd_elliptic_side; adelic_kernel_elliptic_part] THEN
  REWRITE_TAC[ORBU_GL_MUL_ETA; GSYM ORBU_GL_MUL] THEN REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["nf"; "md"; "chc"; "chi"; "fc"; "fs"; "vs"; "vo"; "rse"; "rep";
    "dom"] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:orbu_adele^2^2->bool`;
    `nuz:(orbu_adele)measure_space`; `omega:orbu_adele->bool`;
      `chi:orbu_adele->complex`;
    `f:orbu_adele^2^2->complex`; `v:orbu_adele->bool`; `gl2_elliptic_cell
      (k:A ring)`;
    `\x:orbu_adele^2^2. x`; `\z:orbu_adele. z`; `\q:A^2^2. q`;
    `rs:A^2^2->bool`; `\r:A^2^2. group_centralizer
      (general_linear_group (k:A ring):(A^2^2)group) {r}`;
    `ds:A^2^2->orbu_adele^2^2->bool`; `\r:A^2^2.
      (if ring_matrix_trace k r = ring_0 k /\ adele_map k
        (ring_neg k (ring_1 k)) IN v then &1 / &2 else &1)`]
   ORBU_UNFOLD_GENERAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "nf" ACCEPT_TAC; USE_THEN "md" ACCEPT_TAC;
      USE_THEN "chc" ACCEPT_TAC; USE_THEN "chi" ACCEPT_TAC;
      USE_THEN "fc" ACCEPT_TAC; USE_THEN "fs" ACCEPT_TAC;
      USE_THEN "vs" ACCEPT_TAC; USE_THEN "vo" ACCEPT_TAC;
      (* 9 to 18: the identity twist *)
      REWRITE_TAC[CONTINUOUS_MAP_ID];
      REWRITE_TAC[GROUP_HOMOMORPHISM_ID];
      REWRITE_TAC[GROUP_HOMOMORPHISM_ID];
      REWRITE_TAC[];
      REWRITE_TAC[] THEN MESON_TAC[];
      REWRITE_TAC[];
      REWRITE_TAC[];
      REWRITE_TAC[] THEN MESON_TAC[];
      REWRITE_TAC[GROUP_HOMOMORPHISM_ID];
      REWRITE_TAC[];
      (* 19 to 21: the elliptic cell *)
      REWRITE_TAC[SUBSET; IN_GL2_ELLIPTIC_CELL] THEN SIMP_TAC[];
      MATCH_ACCEPT_TAC ORBU_ELLIPTIC_CELL_SCALAR;
      REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`p:A^2^2`; `c:A^2^2`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(c:A^2^2) IN group_carrier
        (general_linear_group (k:A ring):(A^2^2)group)` ASSUME_TAC THENL
       [UNDISCH_TAC `(c:A^2^2) IN gl2_elliptic_cell k` THEN
        REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `c:A^2^2`;
        `group_mul (general_linear_group (k:A ring):(A^2^2)group)
          (group_mul (general_linear_group (k:A ring):(A^2^2)group) p c)
            (group_inv (general_linear_group (k:A ring):(A^2^2)group) p)`]
       GL2_CELLS_CONJUGATION_INVARIANT) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        EXISTS_TAC `p:A^2^2` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[group_conjugation] THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN(fun th ->
          GEN_REWRITE_TAC I [GSYM(el 3 (CONJUNCTS th))]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      (* 22: integrability *)
      REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`chi1:orbu_adele->complex`;
        `f1:orbu_adele^2^2->complex`] THEN
      ORBU_CONJ_ASSUME_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; `s0:orbu_adele^2^2->bool`;
        `nuz:(orbu_adele)measure_space`; `omega:orbu_adele->bool`;
        `chi1:orbu_adele->complex`; `f1:orbu_adele^2^2->complex`]
       ORB_ELL_INTEGRABLE) THEN
      REWRITE_TAC[adelic_kernel_elliptic_part; GSYM ORBU_GL_MUL] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      (* 23 to 25: the representatives and the centralizers *)
      USE_THEN "rse" ACCEPT_TAC;
      REWRITE_TAC[] THEN USE_THEN "rep" ACCEPT_TAC;
      REWRITE_TAC[] THEN X_GEN_TAC `r:A^2^2` THEN DISCH_TAC THEN
      USE_THEN "dom" (MP_TAC o SPEC `r:A^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:orbu_adele->bool`; `r:A^2^2`]
        ORBU_LOWER_STABILIZER) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "nf" ACCEPT_TAC; USE_THEN "vs" ACCEPT_TAC;
          USE_THEN "rse" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REPEAT CONJ_TAC THENL
       [ACCEPT_TAC(el 0 (CONJUNCTS th)); FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC(el 1 (CONJUNCTS th));
        ACCEPT_TAC(el 2 (CONJUNCTS th))])];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC
    `(\z:orbu_adele. if z IN group_setmul (unit_group(adele_ring (k:A ring)))
      (principal_ideles (k:A ring)) v then (chi:orbu_adele->complex) z else
        Cx(&0))`)) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* PART 5. The upper side: the Galois action on the adelic groups of l, the  *)
(* twisted elliptic set, the stabilizers of the twisted classes, and         *)
(* ORB_UNFOLD_UPPER.                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What a cyclic extension of number fields gives.                           *)
(* ------------------------------------------------------------------------- *)

let ORBU_CYCLIC_FACTS = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg
     ==> number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
         finite_extension (k,l) h /\ galois_extension (k,l) h /\
         sg IN group_carrier(galois_group (k,l) h) /\
         subgroup_generated (galois_group (k,l) h) {sg} =
         galois_group (k,l) h /\
         ring_automorphism l sg /\ ring_homomorphism (l,l) sg /\
         ring_monomorphism (k,l) h /\ field l /\ field k /\
         ring_char k = 0 /\
         (!x. x IN ring_carrier l ==> sg x IN ring_carrier l) /\
         (!y. y IN ring_carrier l ==> ?x. x IN ring_carrier l /\ sg x = y) /\
         (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                ==> (sg x = sg y <=> x = y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\ ring_char k = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN SIMP_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[NUMBER_FIELD_TOWER_LAW]
     `!k:A ring l:B ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> finite_extension(k,l) h`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension (k:A ring,l:B ring) h` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  UNDISCH_TAC `sg IN group_carrier(galois_group (k:A ring,l:B ring) h)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[IN_GALOIS_GROUP] th)) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (sg:B->B) /\ ring_monomorphism (l,l) sg`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism l (sg:B->B)` THEN
    REWRITE_TAC[ring_automorphism] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
             RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `ring_homomorphism (l,l) (sg:B->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`sg:B->B`; `ring_carrier (l:B ring)`]
      PERMUTES_SURJECTIVE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `x:B` o SPEC `y:B`) THEN
    EXISTS_TAC `x:B` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`sg:B->B`; `ring_carrier (l:B ring)`; `x:B`]
      PERMUTES_IN_IMAGE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_monomorphism (l,l) (sg:B->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The action of an automorphism sg of l on GL2 of the adeles of l and on    *)
(* the ideles (the transport of FLT/adele_galois.ml): continuity, the group  *)
(* structure, scalar matrices, rational points. (ORBI_SIGMA_GL has the first *)
(* clauses.)                                                                 *)
(* ------------------------------------------------------------------------- *)

let ORBU_SIGMA_FACTS = prove
 (`!(l:B ring) (sg:B->B).
     number_field l /\ ring_automorphism l sg
     ==> continuous_map ((general_linear_topology (adele_ring (l:B ring))
       (adele_topology l):(orbu_adele_b^2^2)topology),(general_linear_topology
         (adele_ring (l:B ring)) (adele_topology
           l):(orbu_adele_b^2^2)topology)) (sigma_adelic_act (l:B ring)
             (sg:B->B)) /\
         group_homomorphism ((general_linear_group(adele_ring
           (l:B ring)):(orbu_adele_b^2^2)group),
             (general_linear_group(adele_ring
               (l:B ring)):(orbu_adele_b^2^2)group))
                 (sigma_adelic_act (l:B ring) (sg:B->B)) /\
         group_homomorphism (unit_group(adele_ring (l:B ring)),
           unit_group(adele_ring (l:B ring)))
             (adele_transport ((l:B ring),l) (sg:B->B)) /\
         (!z. ring_unit (adele_ring (l:B ring)) z
              ==> sigma_adelic_act (l:B ring) (sg:B->B)
                ((ring_matrix_scalar (adele_ring
                  (l:B ring)):orbu_adele_b->orbu_adele_b^2^2) z) =
                    (ring_matrix_scalar (adele_ring
                      (l:B ring)):orbu_adele_b->orbu_adele_b^2^2)
                        (adele_transport ((l:B ring),l) (sg:B->B) z)) /\
         (!x. ring_unit l x
              ==> adele_transport ((l:B ring),l) (sg:B->B) (adele_map l x) =
                adele_map l (sg x)) /\
         (!q. q IN group_carrier (general_linear_group (l:B ring):(B^2^2)group)
              ==> sigma_adelic_act (l:B ring) (sg:B->B)
                ((ring_matrix_map (adele_map
                  (l:B ring)):B^2^2->orbu_adele_b^2^2) q) =
                    (ring_matrix_map (adele_map
                      (l:B ring)):B^2^2->orbu_adele_b^2^2)
                        (ring_matrix_map sg q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_isomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism l (sg:B->B)` THEN
    REWRITE_TAC[ring_automorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "sh" o
    MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(adele_ring (l:B ring),adele_ring (l:B ring))
    (adele_transport ((l:B ring),l) (sg:B->B))` (LABEL_TAC "th") THENL
   [REWRITE_TAC[adele_ring; ADELE_TRANSPORT_PAIRED;
                RING_HOMOMORPHISM_PAIRED2; ETA_AX] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT;
                 RING_HOMOMORPHISM_FINITE_ADELE_TRANSPORT;
                 DEDEKIND_RING_OF_INTEGERS;
                 RING_ISOMORPHISM_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,adele_ring (l:B ring))
    (adele_map (l:B ring))`
  (LABEL_TAC "ah") THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_SIGMA_ADELIC_ACT THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `sigma_adelic_act (l:B ring) (sg:B->B) =
       (ring_matrix_map (adele_transport ((l:B ring),l)
         (sg:B->B)):orbu_adele_b^2^2->orbu_adele_b^2^2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    USE_THEN "th" ACCEPT_TAC;
    MATCH_MP_TAC GROUP_HOMOMORPHISM_UNIT_GROUP THEN USE_THEN "th" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[sigma_adelic_act] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN USE_THEN "th" ACCEPT_TAC;
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `(ring_matrix_scalar
      (l:B ring):B->B^2^2) x`]
      SIGMA_ADELIC_ACT_GLOBAL_POINTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
    REWRITE_TAC[sigma_adelic_act] THEN
    USE_THEN "sh" (fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
    USE_THEN "ah" (fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
    USE_THEN "th" (fun th ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR th]) THEN
    REWRITE_TAC[el 5 (CONJUNCTS(ISPEC `adele_ring (l:B ring)`
      (INST_TYPE [`:2`,`:N`] ORBU_SCALAR_FACTS)))];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ADELIC_ACT_GLOBAL_POINTS THEN
    ASM_REWRITE_TAC[]]);;

(* The principal ideles under the transport: stable, onto, and only 1 goes   *)
(* to 1.                                                                     *)

let ORBU_SIGMA_IDELE_FACTS = prove
 (`!(l:B ring) (sg:B->B).
     number_field l /\ ring_automorphism l sg /\
     (!y. y IN ring_carrier l ==> ?x. x IN ring_carrier l /\ sg x = y) /\
     (!x y. x IN ring_carrier l /\ y IN ring_carrier l
            ==> (sg x = sg y <=> x = y))
     ==> (!a. a IN principal_ideles (l:B ring) ==> adele_transport
       ((l:B ring),l) (sg:B->B) a IN principal_ideles (l:B ring)) /\
         (!b. b IN principal_ideles (l:B ring) ==> ?a. a IN principal_ideles
           (l:B ring) /\ adele_transport ((l:B ring),l) (sg:B->B) a = b) /\
         (!z. z IN principal_ideles (l:B ring) /\
           ~(z = ring_1 (adele_ring (l:B ring)))
              ==> ~(adele_transport ((l:B ring),l) (sg:B->B) z = ring_1
                (adele_ring (l:B ring))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SIGMA_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tm" o el 4 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ ring_homomorphism (l,l) (sg:B->B) /\
    ring_monomorphism (l,adele_ring (l:B ring)) (adele_map l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NUMBER_FIELD_IMP_FIELD THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `ring_automorphism l (sg:B->B)` THEN
      REWRITE_TAC[ring_automorphism] THEN
      SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC RING_MONOMORPHISM_ADELE_MAP THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. ring_unit l x ==> ring_unit l ((sg:B->B) x)) /\
    sg (ring_1 l) = ring_1 l /\ sg (ring_0 l) = ring_0 l /\
    adele_map l (ring_1 l) = ring_1 (adele_ring (l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_HOMOMORPHISM_1;
                  RING_HOMOMORPHISM_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[principal_ideles; IMP_CONJ; FORALL_IN_IMAGE; EXISTS_IN_IMAGE;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ORBU_USE_THEN "tm" [`x:B`] SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(sg:B->B) x` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x. x IN ring_carrier l /\ (sg:B->B) x = y`
    (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    EXISTS_TAC `x:B` THEN
    SUBGOAL_THEN `ring_unit l (x:B)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ORBU_USE_THEN "tm" [`x:B`] SUBST1_TAC THEN
    ASM_SMT_TAC[ring_monomorphism; RING_UNIT_IN_CARRIER; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The entrywise action of a ring homomorphism sg of l on GL2(l).            *)
(* ------------------------------------------------------------------------- *)

let ORBU_SG0_FACTS = prove
 (`!(l:B ring) (sg:B->B).
     ring_homomorphism (l,l) sg
     ==> (!q. q IN group_carrier (general_linear_group (l:B ring):(B^2^2)group)
       ==> (ring_matrix_map (sg:B->B):B^2^2->B^2^2) q IN group_carrier
         (general_linear_group (l:B ring):(B^2^2)group)) /\
         (ring_matrix_map (sg:B->B):B^2^2->B^2^2)
           (group_id (general_linear_group (l:B ring):(B^2^2)group)) = group_id
             (general_linear_group (l:B ring):(B^2^2)group) /\
         (!q. q IN group_carrier (general_linear_group (l:B ring):(B^2^2)group)
              ==> (ring_matrix_map (sg:B->B):B^2^2->B^2^2)
                (group_inv (general_linear_group (l:B ring):(B^2^2)group) q) =
                  group_inv (general_linear_group (l:B ring):(B^2^2)group)
                    ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) q)) /\
         (!p q. p IN group_carrier (general_linear_group
           (l:B ring):(B^2^2)group) /\ q IN group_carrier
             (general_linear_group (l:B ring):(B^2^2)group)
                ==> (ring_matrix_map (sg:B->B):B^2^2->B^2^2)
                  (group_mul (general_linear_group (l:B ring):(B^2^2)group) p
                    q) =
                    group_mul (general_linear_group (l:B ring):(B^2^2)group)
                      ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) p)
                        ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) q)) /\
         (!b. (ring_matrix_map (sg:B->B):B^2^2->B^2^2)
           ((ring_matrix_scalar (l:B ring):B->B^2^2) b) =
             (ring_matrix_scalar (l:B ring):B->B^2^2) (sg b)) /\
         group_homomorphism ((general_linear_group (l:B ring):(B^2^2)group),
           (general_linear_group (l:B ring):(B^2^2)group))
             ((ring_matrix_map (sg:B->B):B^2^2->B^2^2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC
   (REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The twisted elliptic set: the elements of GL2(l) with an elliptic norm    *)
(* representative (ORB_NORM_CLASS_MAP_EQ).                                   *)
(* ------------------------------------------------------------------------- *)

let ORBU_TWISTED_ELLIPTIC_SET = prove
 (`!(k:A ring) (l:B ring) h sg (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg
     ==> (d IN cbd_twisted_elliptic_set ((k:A ring),(l:B ring)) (h:A->B)
       (sg:B->B) <=>
          d IN group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
          ?c. c IN gl2_elliptic_cell k /\ is_norm_rep (k,l) h sg c d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  REWRITE_TAC[cbd_twisted_elliptic_set; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(d:B^2^2) IN group_carrier (general_linear_group
    (l:B ring):(B^2^2)group)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c. c IN gl2_elliptic_cell (k:A ring) ==> c IN group_carrier
     (general_linear_group (k:A ring):(A^2^2)group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN SIMP_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`]
   ORB_NORM_CLASS_MAP_EQ) THEN
  (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(LABEL_TAC "eq") THEN
  USE_THEN "eq" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[]);;

(* The twisted elliptic set is stable under the scalars of l                 *)
(* (SIGMA_NORM_POW_SCALAR: the norm representative is multiplied by the      *)
(* norm of the scalar) ...                                                   *)

let ORBU_TWISTED_ELLIPTIC_SET_SCALAR = prove
 (`!(k:A ring) (l:B ring) h sg a (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\ ring_unit l a /\ d IN
       cbd_twisted_elliptic_set ((k:A ring),(l:B ring)) (h:A->B) (sg:B->B)
     ==> group_mul (general_linear_group (l:B ring):(B^2^2)group)
       ((ring_matrix_scalar (l:B ring):B->B^2^2) a) d IN
         cbd_twisted_elliptic_set ((k:A ring),(l:B ring)) (h:A->B) (sg:B->B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc")
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  USE_THEN "cyc" (fun th ->
    REWRITE_TAC[MATCH_MP ORBU_TWISTED_ELLIPTIC_SET th]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:A^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[is_norm_rep; GSYM ORBU_GL_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "np"))) THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SG0_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "o1" o CONJUNCT1) THEN
  MP_TAC(ISPEC `l:B ring` (INST_TYPE [`:2`,`:N`] ORBU_SCALAR_FACTS)) THEN
  DISCH_THEN(fun th -> LABEL_TAC "l1" (el 0 (CONJUNCTS th)) THEN
                       LABEL_TAC "l5" (el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_unit (k:A ring) (algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a) /\
     ring_unit (l:B ring) (h(algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a))
       /\
    (c:A^2^2) IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_NORM_UNIT_IMP THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(c:A^2^2) IN gl2_elliptic_cell k` THEN
      REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_scalar (l:B ring):B->B^2^2) a IN group_carrier
     (general_linear_group (l:B ring):(B^2^2)group) /\
       (ring_matrix_scalar (l:B ring):B->B^2^2)
         (h(algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a)) IN group_carrier
           (general_linear_group (l:B ring):(B^2^2)group) /\
    (ring_matrix_scalar (k:A ring):A->A^2^2)
      (algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a) IN group_carrier
        (general_linear_group (k:A ring):(A^2^2)group) /\ sigma_norm_pow
          (general_linear_group (l:B ring):(B^2^2)group)
            ((ring_matrix_map (sg:B->B):B^2^2->B^2^2))
              (extension_degree ((k:A ring),(l:B ring)) (h:A->B)) d IN
                group_carrier (general_linear_group (l:B ring):(B^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `group_mul (general_linear_group (k:A ring):(A^2^2)group)
    ((ring_matrix_scalar (k:A ring):A->A^2^2)
      (algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a)) c` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ORBU_ELLIPTIC_CELL_SCALAR THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `p:B^2^2` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
    THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:B`; `d:B^2^2`]
   SIGMA_NORM_POW_SCALAR) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[GSYM ORBU_GL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REWRITE_TAC[group_homomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL [`(ring_matrix_scalar (k:A ring):A->A^2^2)
    (algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a)`; `c:A^2^2`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:A->B) ((ring_matrix_scalar (k:A ring):A->A^2^2)
     (algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a)) =
       (ring_matrix_scalar (l:B ring):B->B^2^2)
         (h(algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "np" (SUBST1_TAC o SYM) THEN
  ORBU_USE_THEN "l5" [`(h:A->B)(algebra_norm ((k:A ring),(l:B ring)) (h:A->B)
    a)`; `p:B^2^2`] MP_TAC THEN
  ABBREV_TAC `su = (ring_matrix_scalar (l:B ring):B->B^2^2)
    (h(algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a))` THEN ABBREV_TAC `nd =
      sigma_norm_pow (general_linear_group (l:B ring):(B^2^2)group)
        ((ring_matrix_map (sg:B->B):B^2^2->B^2^2))
          (extension_degree ((k:A ring),(l:B ring)) (h:A->B)) d` THEN
  ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
    GROUP_TAC);;

(* ... and under the twisted conjugation (ORB_NORM_REP_SIGMA_CONJ).          *)

let ORBU_TWISTED_ELLIPTIC_SET_CONJ = prove
 (`!(k:A ring) (l:B ring) h sg p (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\ p IN group_carrier
       (general_linear_group (l:B ring):(B^2^2)group) /\
     d IN cbd_twisted_elliptic_set ((k:A ring),(l:B ring)) (h:A->B) (sg:B->B)
     ==> group_mul (general_linear_group (l:B ring):(B^2^2)group)
       (group_mul (general_linear_group (l:B ring):(B^2^2)group) p d)
         (group_inv (general_linear_group (l:B ring):(B^2^2)group)
           ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) p)) IN
         cbd_twisted_elliptic_set ((k:A ring),(l:B ring)) (h:A->B) (sg:B->B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc")
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  USE_THEN "cyc" (fun th ->
    REWRITE_TAC[MATCH_MP ORBU_TWISTED_ELLIPTIC_SET th]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A^2^2` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SG0_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "o1" (el 0 (CONJUNCTS th)) THEN
                       LABEL_TAC "o3" (el 2 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(ring_matrix_map (sg:B->B):B^2^2->B^2^2) p IN group_carrier
     (general_linear_group (l:B ring):(B^2^2)group) /\
    group_inv (general_linear_group (l:B ring):(B^2^2)group) (p:B^2^2) IN
      group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
    (c:A^2^2) IN group_carrier (general_linear_group (k:A ring):(A^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "o1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `(c:A^2^2) IN gl2_elliptic_cell k` THEN
      REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `d':B^2^2 =
    group_mul (general_linear_group (l:B ring):(B^2^2)group)
      (group_mul (general_linear_group (l:B ring):(B^2^2)group) p d)
        (group_inv (general_linear_group (l:B ring):(B^2^2)group)
          ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) p))` THEN
  SUBGOAL_THEN `(d':B^2^2) IN group_carrier (general_linear_group
    (l:B ring):(B^2^2)group)` ASSUME_TAC THENL
   [EXPAND_TAC "d'" THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `c:A^2^2` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
    THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`;
    `d':B^2^2`] ORB_NORM_REP_SIGMA_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[is_sigma_conj] THEN
    EXISTS_TAC `group_inv (general_linear_group (l:B ring):(B^2^2)group)
      (p:B^2^2)` THEN
    ASM_REWRITE_TAC[GSYM ORBU_GL_MUL] THEN
    ORBU_USE_THEN "o3" [`p:B^2^2`] SUBST1_TAC THEN
    SUBGOAL_THEN `group_inv (general_linear_group (l:B ring):(B^2^2)group)
      (group_inv (general_linear_group (l:B ring):(B^2^2)group) (p:B^2^2)) = p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_INV_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "d'" THEN REFL_TAC;
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The stabilizer of the class of r modulo the scalars of l under twisted    *)
(* conjugation: the group hs r of the products (scalar) (twisted centralizer *)
(* element) has index 1 in it, or index 2 exactly if some y has y r sg(y)^-1 *)
(* = b r with N(b) = -1 (ORB_STABILIZER_TWISTED, ORB_STABILIZER_TWISTED_     *)
(* NORM_ONE; Hilbert 90 for "not in hs r"). In the form of the               *)
(* hypothesis of ORBU_UNFOLD_GENERAL for v = all ideles of l.                *)
(* ------------------------------------------------------------------------- *)

let ORBU_UPPER_STABILIZER = prove
 (`!(k:A ring) (l:B ring) h sg (r:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\ r IN cbd_twisted_elliptic_set
       ((k:A ring),(l:B ring)) (h:A->B) (sg:B->B)
     ==> {x | ?b t. ring_unit (l:B ring) b /\ t IN
       {t | t IN group_carrier (general_linear_group (l:B ring):(B^2^2)group)
         /\ group_mul (general_linear_group (l:B ring):(B^2^2)group)
           (group_mul (general_linear_group (l:B ring):(B^2^2)group) t (r))
             (group_inv (general_linear_group (l:B ring):(B^2^2)group)
               ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) = r} /\ x =
                 group_mul (general_linear_group (l:B ring):(B^2^2)group)
                   ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t} subgroup_of
                     (general_linear_group (l:B ring):(B^2^2)group) /\
         (!t. t IN {x | ?b t. ring_unit (l:B ring) b /\ t IN
           {t | t IN group_carrier (general_linear_group
             (l:B ring):(B^2^2)group) /\ group_mul
               (general_linear_group (l:B ring):(B^2^2)group)
                 (group_mul (general_linear_group (l:B ring):(B^2^2)group) t
                   (r)) (group_inv (general_linear_group
                     (l:B ring):(B^2^2)group)
                       ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) = r} /\ x
                         = group_mul (general_linear_group
                           (l:B ring):(B^2^2)group)
                             ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t}
                              ==> (?b. ring_unit (l:B ring) b /\ adele_map l b
                              IN {z:orbu_adele_b | ring_unit
                              (adele_ring (l:B ring)) z} /\ group_mul
                              (general_linear_group (l:B ring):(B^2^2)group)
                              (group_mul (general_linear_group
                              (l:B ring):(B^2^2)group) (t) (r))
                              (group_inv (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) =
                              group_mul (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b)
                              (r))) /\
         ((if (?y b. y IN group_carrier (general_linear_group
           (l:B ring):(B^2^2)group) /\ ring_unit (l:B ring) b /\ algebra_norm
             ((k:A ring),l) (h:A->B) b = ring_neg k (ring_1 k) /\ group_mul
               (general_linear_group (l:B ring):(B^2^2)group)
                 (group_mul (general_linear_group (l:B ring):(B^2^2)group) y
                   (r)) (group_inv (general_linear_group
                     (l:B ring):(B^2^2)group)
                       ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) y)) =
                         group_mul (general_linear_group
                           (l:B ring):(B^2^2)group)
                             ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r))
                              then &1 / &2 else &1) = &1 /\
          (!t. t IN group_carrier (general_linear_group
            (l:B ring):(B^2^2)group) /\ (?b. ring_unit (l:B ring) b /\
              adele_map l b IN {z:orbu_adele_b | ring_unit
                (adele_ring (l:B ring)) z} /\ group_mul
                  (general_linear_group (l:B ring):(B^2^2)group)
                    (group_mul (general_linear_group (l:B ring):(B^2^2)group)
                      (t) (r)) (group_inv (general_linear_group
                        (l:B ring):(B^2^2)group)
                          ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) =
                            group_mul (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r))
                              ==> t IN {x | ?b t. ring_unit (l:B ring) b /\ t
                              IN {t | t IN group_carrier
                              (general_linear_group (l:B ring):(B^2^2)group) /\
                              group_mul (general_linear_group
                              (l:B ring):(B^2^2)group)
                              (group_mul (general_linear_group
                              (l:B ring):(B^2^2)group) t (r))
                              (group_inv (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) =
                              r} /\ x = group_mul
                              (general_linear_group (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t})
                              \/
          (if (?y b. y IN group_carrier (general_linear_group
            (l:B ring):(B^2^2)group) /\ ring_unit (l:B ring) b /\ algebra_norm
              ((k:A ring),l) (h:A->B) b = ring_neg k (ring_1 k) /\ group_mul
                (general_linear_group (l:B ring):(B^2^2)group)
                  (group_mul (general_linear_group (l:B ring):(B^2^2)group) y
                    (r)) (group_inv (general_linear_group
                      (l:B ring):(B^2^2)group)
                        ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) y)) =
                          group_mul (general_linear_group
                            (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r))
                              then &1 / &2 else &1) = &1 / &2 /\
          ?w. w IN group_carrier (general_linear_group (l:B ring):(B^2^2)group)
            /\ ~(w IN {x | ?b t. ring_unit (l:B ring) b /\ t IN
              {t | t IN group_carrier (general_linear_group
                (l:B ring):(B^2^2)group) /\ group_mul
                  (general_linear_group (l:B ring):(B^2^2)group)
                    (group_mul (general_linear_group (l:B ring):(B^2^2)group) t
                      (r)) (group_inv (general_linear_group
                        (l:B ring):(B^2^2)group)
                          ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) = r} /\
                            x = group_mul (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t})
                              /\ (?b. ring_unit (l:B ring) b /\ adele_map l b
                              IN {z:orbu_adele_b | ring_unit
                              (adele_ring (l:B ring)) z} /\ group_mul
                              (general_linear_group (l:B ring):(B^2^2)group)
                              (group_mul (general_linear_group
                              (l:B ring):(B^2^2)group) (w) (r))
                              (group_inv (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (w))) =
                              group_mul (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r))
                              /\
              !t. t IN group_carrier (general_linear_group
                (l:B ring):(B^2^2)group) /\ (?b. ring_unit (l:B ring) b /\
                  adele_map l b IN {z:orbu_adele_b | ring_unit
                    (adele_ring (l:B ring)) z} /\ group_mul
                      (general_linear_group (l:B ring):(B^2^2)group)
                        (group_mul (general_linear_group
                          (l:B ring):(B^2^2)group) (t) (r))
                            (group_inv (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) =
                              group_mul (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r))
                  ==> t IN {x | ?b t. ring_unit (l:B ring) b /\ t IN
                    {t | t IN group_carrier (general_linear_group
                      (l:B ring):(B^2^2)group) /\ group_mul
                        (general_linear_group (l:B ring):(B^2^2)group)
                          (group_mul (general_linear_group
                            (l:B ring):(B^2^2)group) t (r))
                              (group_inv (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) =
                              r} /\ x = group_mul
                              (general_linear_group (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t}
                              \/
                      group_mul (general_linear_group (l:B ring):(B^2^2)group)
                        (group_inv (general_linear_group
                          (l:B ring):(B^2^2)group) w) t IN
                            {x | ?b t. ring_unit (l:B ring) b /\ t IN
                              {t | t IN group_carrier
                              (general_linear_group (l:B ring):(B^2^2)group) /\
                              group_mul (general_linear_group
                              (l:B ring):(B^2^2)group)
                              (group_mul (general_linear_group
                              (l:B ring):(B^2^2)group) t (r))
                              (group_inv (general_linear_group
                              (l:B ring):(B^2^2)group)
                              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) =
                              r} /\ x = group_mul
                              (general_linear_group (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b)
                              t})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cyc") MP_TAC) THEN
  USE_THEN "cyc" (fun th ->
    REWRITE_TAC[MATCH_MP ORBU_TWISTED_ELLIPTIC_SET th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rc") (X_CHOOSE_THEN `c:A^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nr")))) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SG0_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["o1"; "o0"; "o3"; "o2"; "os"; "og"] THEN
  MP_TAC(ISPEC `l:B ring` (INST_TYPE [`:2`,`:N`] ORBU_SCALAR_FACTS)) THEN
  ORBU_LABEL_CONJ_TAC ["l1"; "l2"; "l3"; "l4"; "l5"; "l6"] THEN
  SUBGOAL_THEN
   `(!b. ring_unit l b ==> ring_unit l ((sg:B->B) b)) /\
    (!b. ring_unit l b ==> adele_map l b IN {z:orbu_adele_b | ring_unit
      (adele_ring (l:B ring)) z})`
  (CONJUNCTS_THEN2 (LABEL_TAC "us") (LABEL_TAC "am")) THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN {x | ?b t. ring_unit (l:B ring) b /\ t IN
     {t | t IN group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
       group_mul (general_linear_group (l:B ring):(B^2^2)group)
         (group_mul (general_linear_group (l:B ring):(B^2^2)group) t (r))
           (group_inv (general_linear_group (l:B ring):(B^2^2)group)
             ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) = r} /\ x =
               group_mul (general_linear_group (l:B ring):(B^2^2)group)
                 ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t} <=>
        ?b t. ring_unit l b /\ t IN group_carrier
          (general_linear_group (l:B ring):(B^2^2)group) /\ group_mul
            (general_linear_group (l:B ring):(B^2^2)group)
              (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t)
                (r)) (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                  ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) = r /\
              x = group_mul (general_linear_group (l:B ring):(B^2^2)group)
                ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t`
  (LABEL_TAC "hs") THENL
   [REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC]; ALL_TAC] THEN
  (* a scalar times an element of the twisted centralizer *)
  SUBGOAL_THEN
   `!b t. ring_unit l b /\ t IN group_carrier
     (general_linear_group (l:B ring):(B^2^2)group) /\ group_mul
       (general_linear_group (l:B ring):(B^2^2)group)
         (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t) (r))
           (group_inv (general_linear_group (l:B ring):(B^2^2)group)
             ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) = r
          ==> group_mul (general_linear_group (l:B ring):(B^2^2)group)
            (group_mul (general_linear_group (l:B ring):(B^2^2)group)
              (group_mul (general_linear_group (l:B ring):(B^2^2)group)
                ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t) (r))
                  (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                    ((ring_matrix_map (sg:B->B):B^2^2->B^2^2)
                      (group_mul (general_linear_group (l:B ring):(B^2^2)group)
                        ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t))) =
              group_mul (general_linear_group (l:B ring):(B^2^2)group)
                ((ring_matrix_scalar (l:B ring):B->B^2^2)
                  (ring_mul l b (ring_inv l ((sg:B->B) b)))) r`
  (LABEL_TAC "F1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_unit l ((sg:B->B) b) /\ (ring_matrix_scalar (l:B ring):B->B^2^2) b
       IN group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
      (ring_matrix_scalar (l:B ring):B->B^2^2) (sg b) IN group_carrier
        (general_linear_group (l:B ring):(B^2^2)group) /\
          (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t IN group_carrier
            (general_linear_group (l:B ring):(B^2^2)group)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [USE_THEN "us" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN REPEAT CONJ_TAC THENL
         [USE_THEN "l1" MATCH_MP_TAC; USE_THEN "l1" MATCH_MP_TAC;
          USE_THEN "o1" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit l (ring_inv l ((sg:B->B) b))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ORBU_USE_THEN "o2" [`(ring_matrix_scalar (l:B ring):B->B^2^2) b`;
      `t:B^2^2`] SUBST1_TAC THEN
    USE_THEN "os" (fun th -> REWRITE_TAC[th]) THEN
    ORBU_USE_THEN "l3" [`b:B`; `ring_inv l ((sg:B->B) b)`] SUBST1_TAC THEN
    ORBU_USE_THEN "l4" [`(sg:B->B) b`] SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_mul (general_linear_group (l:B ring):(B^2^2)group)
       (group_mul (general_linear_group (l:B ring):(B^2^2)group)
         ((ring_matrix_scalar (l:B ring):B->B^2^2) b)
           (group_mul (general_linear_group (l:B ring):(B^2^2)group)
             (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t) (r))
               (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                 ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t)))))
        (group_inv (general_linear_group (l:B ring):(B^2^2)group)
          ((ring_matrix_scalar (l:B ring):B->B^2^2) (sg b)))` THEN
    CONJ_TAC THENL
     [USE_THEN "rc" MP_TAC THEN
      ABBREV_TAC `sb = (ring_matrix_scalar (l:B ring):B->B^2^2) b` THEN
        ABBREV_TAC `ssb = (ring_matrix_scalar (l:B ring):B->B^2^2)
          ((sg:B->B) b)` THEN
      ABBREV_TAC `st = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t` THEN
        ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
      DISCH_TAC THEN GROUP_TAC;
      UNDISCH_THEN `group_mul (general_linear_group (l:B ring):(B^2^2)group)
        (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t) (r))
          (group_inv (general_linear_group (l:B ring):(B^2^2)group)
            ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) = r` SUBST1_TAC
              THEN
      ORBU_USE_THEN "l5" [`(sg:B->B) b`; `r:B^2^2`] MP_TAC THEN
      USE_THEN "rc" MP_TAC THEN
      ABBREV_TAC `sb = (ring_matrix_scalar (l:B ring):B->B^2^2) b` THEN
        ABBREV_TAC `ssb = (ring_matrix_scalar (l:B ring):B->B^2^2)
          ((sg:B->B) b)` THEN
      ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
        DISCH_TAC THEN GROUP_TAC];
    ALL_TAC] THEN
  (* ORB_STABILIZER_TWISTED and ORB_STABILIZER_TWISTED_NORM_ONE at r *)
  SUBGOAL_THEN
   `!t a. t IN group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
     ring_unit l a /\
          group_mul (general_linear_group (l:B ring):(B^2^2)group)
            (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t) (r))
              (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) = group_mul
                  (general_linear_group (l:B ring):(B^2^2)group)
                    ((ring_matrix_scalar (l:B ring):B->B^2^2) a) r
          ==> algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a = ring_1 k \/
            algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a = ring_neg k
              (ring_1 k)`
  (LABEL_TAC "st2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `r:B^2^2`;
      `a:B`] ORB_STABILIZER_TWISTED) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[GSYM ORBU_GL_MUL] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `t:B^2^2` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
       (fun th -> REWRITE_TAC[CONJUNCT1 th]))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t a. t IN group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
     ring_unit l a /\ algebra_norm ((k:A ring),(l:B ring)) (h:A->B) a = ring_1
       k /\
          group_mul (general_linear_group (l:B ring):(B^2^2)group)
            (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t) (r))
              (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) = group_mul
                  (general_linear_group (l:B ring):(B^2^2)group)
                    ((ring_matrix_scalar (l:B ring):B->B^2^2) a) r
          ==> t IN {x | ?b t. ring_unit (l:B ring) b /\ t IN
            {t | t IN group_carrier (general_linear_group
              (l:B ring):(B^2^2)group) /\ group_mul
                (general_linear_group (l:B ring):(B^2^2)group)
                  (group_mul (general_linear_group (l:B ring):(B^2^2)group) t
                    (r)) (group_inv (general_linear_group
                      (l:B ring):(B^2^2)group)
                        ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) = r} /\ x
                          = group_mul (general_linear_group
                            (l:B ring):(B^2^2)group)
                              ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t}`
  (LABEL_TAC "n1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `r:B^2^2`; `t:B^2^2`;
      `a:B`] ORB_STABILIZER_TWISTED_NORM_ONE) THEN
    REWRITE_TAC[GSYM ORBU_GL_MUL] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t':B^2^2`
      STRIP_ASSUME_TAC)) THEN
    GEN_REWRITE_TAC I [IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`b:B`; `t':B^2^2`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* ---- the group hs r ---- *)
  CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET] THEN
    USE_THEN "hs" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B^2^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [USE_THEN "l1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY EXISTS_TAC [`ring_1 (l:B ring)`; `group_id
        (general_linear_group (l:B ring):(B^2^2)group)`] THEN
      USE_THEN "o0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "l2" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[RING_UNIT_1; GROUP_ID; GROUP_INV_ID] THEN
      USE_THEN "rc" (fun th ->
        SIMP_TAC[th; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]);
      X_GEN_TAC `x:B^2^2` THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_inv l (b:B)`; `group_inv (general_linear_group
         (l:B ring):(B^2^2)group) (t:B^2^2)`] THEN
      SUBGOAL_THEN
       `(ring_matrix_scalar (l:B ring):B->B^2^2) b IN group_carrier
         (general_linear_group (l:B ring):(B^2^2)group) /\
           (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t IN group_carrier
             (general_linear_group (l:B ring):(B^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "l1" MATCH_MP_TAC; USE_THEN "o1" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
        ORBU_USE_THEN "o3" [`t:B^2^2`] SUBST1_TAC THEN
        UNDISCH_TAC `group_mul (general_linear_group (l:B ring):(B^2^2)group)
          (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t) (r))
            (group_inv (general_linear_group (l:B ring):(B^2^2)group)
              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t))) = r` THEN
                USE_THEN "rc" MP_TAC THEN
        ABBREV_TAC `st = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t` THEN
          ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
        DISCH_TAC THEN GROUP_TAC;
        ASM_REWRITE_TAC[] THEN ORBU_USE_THEN "l4" [`b:B`] SUBST1_TAC THEN
        ORBU_USE_THEN "l5" [`b:B`; `t:B^2^2`] MP_TAC THEN
        ABBREV_TAC `sb = (ring_matrix_scalar (l:B ring):B->B^2^2) b` THEN
          ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
        GROUP_TAC];
      MAP_EVERY X_GEN_TAC [`x:B^2^2`; `y:B^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `b1:B` (X_CHOOSE_THEN `t1:B^2^2` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `b2:B` (X_CHOOSE_THEN `t2:B^2^2`
         STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul l (b1:B) b2`; `group_mul (general_linear_group
         (l:B ring):(B^2^2)group) (t1:B^2^2) t2`] THEN
      SUBGOAL_THEN
       `(ring_matrix_scalar (l:B ring):B->B^2^2) b1 IN group_carrier
         (general_linear_group (l:B ring):(B^2^2)group) /\
           (ring_matrix_scalar (l:B ring):B->B^2^2) b2 IN group_carrier
             (general_linear_group (l:B ring):(B^2^2)group) /\
        (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t1 IN group_carrier
          (general_linear_group (l:B ring):(B^2^2)group) /\
            (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t2 IN group_carrier
              (general_linear_group (l:B ring):(B^2^2)group)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "l1" MATCH_MP_TAC; USE_THEN "l1" MATCH_MP_TAC;
          USE_THEN "o1" MATCH_MP_TAC; USE_THEN "o1" MATCH_MP_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ORBU_USE_THEN "o2" [`t1:B^2^2`; `t2:B^2^2`] SUBST1_TAC THEN
        TRANS_TAC EQ_TRANS
         `group_mul (general_linear_group (l:B ring):(B^2^2)group)
           (group_mul (general_linear_group (l:B ring):(B^2^2)group) t1
             (group_mul (general_linear_group (l:B ring):(B^2^2)group)
               (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t2)
                 (r)) (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                   ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t2)))))
            (group_inv (general_linear_group (l:B ring):(B^2^2)group)
              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t1))` THEN
        CONJ_TAC THENL
         [USE_THEN "rc" MP_TAC THEN
          ABBREV_TAC `st1 = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t1` THEN
            ABBREV_TAC `st2 = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t2` THEN
          ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
            DISCH_TAC THEN GROUP_TAC;
          UNDISCH_THEN `group_mul (general_linear_group
            (l:B ring):(B^2^2)group) (group_mul
              (general_linear_group (l:B ring):(B^2^2)group) (t2) (r))
                (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                  ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t2))) = r`
                    SUBST1_TAC THEN
          FIRST_ASSUM ACCEPT_TAC];
        ASM_REWRITE_TAC[] THEN
        ORBU_USE_THEN "l3" [`b1:B`; `b2:B`] SUBST1_TAC THEN
        ORBU_USE_THEN "l5" [`b2:B`; `t1:B^2^2`] MP_TAC THEN
        ABBREV_TAC `sb1 = (ring_matrix_scalar (l:B ring):B->B^2^2) b1` THEN
          ABBREV_TAC `sb2 = (ring_matrix_scalar (l:B ring):B->B^2^2) b2` THEN
        ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
          GROUP_TAC]];
    ALL_TAC] THEN
  (* ---- hs r lies in the stabilizer ---- *)
  CONJ_TAC THENL
   [X_GEN_TAC `x:B^2^2` THEN USE_THEN "hs" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_unit l (ring_mul l b (ring_inv l ((sg:B->B) b)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_UNIT_INV THEN USE_THEN "us" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul l b (ring_inv l ((sg:B->B) b))` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "am" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_THEN `x = group_mul (general_linear_group
        (l:B ring):(B^2^2)group) ((ring_matrix_scalar (l:B ring):B->B^2^2) b)
          t` SUBST1_TAC THEN
      USE_THEN "F1" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* ---- the index ---- *)
  ASM_CASES_TAC `(?y b. y IN group_carrier (general_linear_group
    (l:B ring):(B^2^2)group) /\ ring_unit (l:B ring) b /\ algebra_norm
      ((k:A ring),l) (h:A->B) b = ring_neg k (ring_1 k) /\ group_mul
        (general_linear_group (l:B ring):(B^2^2)group)
          (group_mul (general_linear_group (l:B ring):(B^2^2)group) y (r))
            (group_inv (general_linear_group (l:B ring):(B^2^2)group)
              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) y)) = group_mul
                (general_linear_group (l:B ring):(B^2^2)group)
                  ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r))` THENL
   [ALL_TAC;
    DISJ1_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:B^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       ASSUME_TAC)))) THEN
    USE_THEN "st2" (MP_TAC o SPECL [`t:B^2^2`; `a:B`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN DISJ_CASES_TAC THENL
     [USE_THEN "n1" MATCH_MP_TAC THEN EXISTS_TAC `a:B` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `~((?y b. y IN group_carrier
        (general_linear_group (l:B ring):(B^2^2)group) /\ ring_unit (l:B ring)
          b /\ algebra_norm ((k:A ring),l) (h:A->B) b = ring_neg k (ring_1 k)
            /\ group_mul (general_linear_group (l:B ring):(B^2^2)group)
              (group_mul (general_linear_group (l:B ring):(B^2^2)group) y (r))
                (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                  ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) y)) = group_mul
                    (general_linear_group (l:B ring):(B^2^2)group)
                      ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r)))` THEN
                        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      MAP_EVERY EXISTS_TAC [`t:B^2^2`; `a:B`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]] THEN
  DISJ2_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(?y b. y IN group_carrier (general_linear_group
    (l:B ring):(B^2^2)group) /\ ring_unit (l:B ring) b /\ algebra_norm
      ((k:A ring),l) (h:A->B) b = ring_neg k (ring_1 k) /\ group_mul
        (general_linear_group (l:B ring):(B^2^2)group)
          (group_mul (general_linear_group (l:B ring):(B^2^2)group) y (r))
            (group_inv (general_linear_group (l:B ring):(B^2^2)group)
              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) y)) = group_mul
                (general_linear_group (l:B ring):(B^2^2)group)
                  ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r))` THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B^2^2` (X_CHOOSE_THEN `b0:B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(b0:B) IN ring_carrier l /\ ~(b0 = ring_0 l) /\
    ring_unit l (ring_inv l b0) /\ ring_inv l b0 IN ring_carrier l /\
    (ring_matrix_scalar (l:B ring):B->B^2^2) b0 IN group_carrier
      (general_linear_group (l:B ring):(B^2^2)group) /\
        (ring_matrix_map (sg:B->B):B^2^2->B^2^2) w IN group_carrier
          (general_linear_group (l:B ring):(B^2^2)group) /\
    group_inv (general_linear_group (l:B ring):(B^2^2)group) (w:B^2^2) IN
      group_carrier (general_linear_group (l:B ring):(B^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`l:B ring`; `b0:B`] FIELD_UNIT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN MATCH_MP_TAC RING_UNIT_INV THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "l1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "o1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* Hilbert 90: b0 is not of the form sg(x)/x, because N(b0) = -1 *)
  SUBGOAL_THEN
   `~(?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
          ring_mul l x b0 = ring_mul l (ring_1 l) ((sg:B->B) x))`
  (LABEL_TAC "h90") THENL
   [MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`; `ring_1 (l:B ring)`;
      `b0:B`] HILBERT_90_CYCLIC_NORM_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN
      MP_TAC(ISPECL [`l:B ring`; `ring_1 (l:B ring)`] FIELD_UNIT) THEN
      ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] ALGEBRA_NORM_1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ORBU_NEG_1_NE_1 THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `w:B^2^2` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    (* w is not in hs r *)
    USE_THEN "hs" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `t:B^2^2`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_unit l ((sg:B->B) b) /\ ring_unit l (ring_inv l (sg b)) /\
      ring_unit l (ring_inv l b) /\
      ring_unit l (ring_mul l b (ring_inv l (sg b)))`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT
       `p /\ (p ==> q) /\ r /\ (q ==> s) ==> p /\ q /\ r /\ s`) THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "us" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_ACCEPT_TAC RING_UNIT_INV;
        MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ORBU_USE_THEN "F1" [`b:B`; `t:B^2^2`] MP_TAC THEN
    UNDISCH_THEN `w = group_mul (general_linear_group (l:B ring):(B^2^2)group)
      ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t` (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `group_mul (general_linear_group (l:B ring):(B^2^2)group)
      (group_mul (general_linear_group (l:B ring):(B^2^2)group) (w) (r))
        (group_inv (general_linear_group (l:B ring):(B^2^2)group)
          ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (w))) = group_mul
            (general_linear_group (l:B ring):(B^2^2)group)
              ((ring_matrix_scalar (l:B ring):B->B^2^2) b0) r` SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`(general_linear_group (l:B ring):(B^2^2)group)`;
       `(ring_matrix_scalar (l:B ring):B->B^2^2) b0`;
      `(ring_matrix_scalar (l:B ring):B->B^2^2)
        (ring_mul l b (ring_inv l ((sg:B->B) b)))`; `r:B^2^2`]
     GROUP_MUL_RCANCEL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "l1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "rc" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "l6" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "h90" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_inv l (b:B)` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`l:B ring`; `ring_inv l (b:B)`] FIELD_UNIT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
        RING_HOMOMORPHISM_INV) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `b:B`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LINV; RING_UNIT_IN_CARRIER]];
    (* w itself is in the stabilizer *)
    EXISTS_TAC `b0:B` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "am" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* every element of the stabilizer is in hs r or in w (hs r) *)
  X_GEN_TAC `t:B^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "ht"))))) THEN
  USE_THEN "st2" (MP_TAC o SPECL [`t:B^2^2`; `a:B`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; USE_THEN "ht"
       ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN USE_THEN "n1" MATCH_MP_TAC THEN EXISTS_TAC `a:B` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ht" ACCEPT_TAC];
    ALL_TAC] THEN
  DISJ2_TAC THEN USE_THEN "n1" MATCH_MP_TAC THEN
  EXISTS_TAC `ring_mul l (a:B) (ring_inv l b0)` THEN
  SUBGOAL_THEN
   `(a:B) IN ring_carrier l /\ (ring_matrix_scalar (l:B ring):B->B^2^2) a IN
     group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
    (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t IN group_carrier
      (general_linear_group (l:B ring):(B^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER; USE_THEN "l1" MATCH_MP_TAC;
      USE_THEN "o1" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `a:B`; `ring_inv l (b0:B)`]
     ALGEBRA_NORM_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b0:B`]
      ALGEBRA_NORM_INV) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL_RINV THEN MATCH_MP_TAC RING_UNIT_NEG THEN
    REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  (* the twisted conjugate of r by w^-1 t *)
  ORBU_USE_THEN "o2" [`group_inv (general_linear_group (l:B ring):(B^2^2)group)
    (w:B^2^2)`; `t:B^2^2`] SUBST1_TAC THEN
  ORBU_USE_THEN "o3" [`w:B^2^2`] SUBST1_TAC THEN
  ORBU_USE_THEN "l3" [`a:B`; `ring_inv l (b0:B)`] SUBST1_TAC THEN
  ORBU_USE_THEN "l4" [`b0:B`] SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (l:B ring):(B^2^2)group)
     (group_mul (general_linear_group (l:B ring):(B^2^2)group)
       (group_inv (general_linear_group (l:B ring):(B^2^2)group) w) r)
         ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) w) =
    group_mul (general_linear_group (l:B ring):(B^2^2)group)
      (group_inv (general_linear_group (l:B ring):(B^2^2)group)
        ((ring_matrix_scalar (l:B ring):B->B^2^2) b0)) r`
  (LABEL_TAC "Y") THENL
   [SUBGOAL_THEN
     `r = group_mul (general_linear_group (l:B ring):(B^2^2)group)
           (group_mul (general_linear_group (l:B ring):(B^2^2)group)
             (group_mul (general_linear_group (l:B ring):(B^2^2)group)
               (group_inv (general_linear_group (l:B ring):(B^2^2)group) w)
                 ((ring_matrix_scalar (l:B ring):B->B^2^2) b0)) r)
           ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) w)`
    MP_TAC THENL
     [UNDISCH_TAC `group_mul (general_linear_group (l:B ring):(B^2^2)group)
       (group_mul (general_linear_group (l:B ring):(B^2^2)group) (w) (r))
         (group_inv (general_linear_group (l:B ring):(B^2^2)group)
           ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (w))) = group_mul
             (general_linear_group (l:B ring):(B^2^2)group)
               ((ring_matrix_scalar (l:B ring):B->B^2^2) b0) r` THEN
      USE_THEN "rc" MP_TAC THEN
      ABBREV_TAC `sb = (ring_matrix_scalar (l:B ring):B->B^2^2) b0` THEN
        ABBREV_TAC `sw = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) w` THEN
      ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
        DISCH_TAC THEN GROUP_TAC;
      ALL_TAC] THEN
    ORBU_USE_THEN "l5" [`b0:B`; `group_inv (general_linear_group
      (l:B ring):(B^2^2)group) (w:B^2^2)`]
     (SUBST1_TAC o SYM) THEN
    USE_THEN "rc" MP_TAC THEN
    ABBREV_TAC `sb = (ring_matrix_scalar (l:B ring):B->B^2^2) b0` THEN
      ABBREV_TAC `sw = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) w` THEN
    ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
      DISCH_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_mul (general_linear_group (l:B ring):(B^2^2)group)
     (group_mul (general_linear_group (l:B ring):(B^2^2)group)
       (group_inv (general_linear_group (l:B ring):(B^2^2)group) w)
         (group_mul (general_linear_group (l:B ring):(B^2^2)group)
           (group_mul (general_linear_group (l:B ring):(B^2^2)group) (t) (r))
             (group_inv (general_linear_group (l:B ring):(B^2^2)group)
               ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) (t)))))
      ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) w)` THEN
  CONJ_TAC THENL
   [USE_THEN "rc" MP_TAC THEN
    ABBREV_TAC `sw = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) w` THEN
      ABBREV_TAC `st = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) t` THEN
    ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
      DISCH_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  USE_THEN "ht" SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul (general_linear_group (l:B ring):(B^2^2)group)
     ((ring_matrix_scalar (l:B ring):B->B^2^2) a)
      (group_mul (general_linear_group (l:B ring):(B^2^2)group)
        (group_mul (general_linear_group (l:B ring):(B^2^2)group)
          (group_inv (general_linear_group (l:B ring):(B^2^2)group) w) r)
            ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) w))` THEN
  CONJ_TAC THENL
   [ORBU_USE_THEN "l5" [`a:B`; `group_inv (general_linear_group
     (l:B ring):(B^2^2)group) (w:B^2^2)`] MP_TAC THEN
    USE_THEN "rc" MP_TAC THEN
    ABBREV_TAC `sa = (ring_matrix_scalar (l:B ring):B->B^2^2) a` THEN
      ABBREV_TAC `sw = (ring_matrix_map (sg:B->B):B^2^2->B^2^2) w` THEN
    ABBREV_TAC `gl = (general_linear_group (l:B ring):(B^2^2)group)` THEN
      DISCH_TAC THEN GROUP_TAC;
    USE_THEN "Y" SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rc" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The upper unfolding: the general theorem for l, the action of sg, the     *)
(* twisted elliptic set, all ideles of l and the groups hs r.                *)
(* ------------------------------------------------------------------------- *)

let ORB_UNFOLD_UPPER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) alpha beta s0 nuz omega chi ph rs
   ds.
   cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data l alpha beta s0 nuz
     omega /\
   continuous_map (idele_topology l,euclidean) chi /\
   (!a z. a IN principal_ideles l /\ ring_unit (adele_ring l) z
          ==> chi(ring_mul (adele_ring l) a z) = chi z) /\
   continuous_map (general_linear_topology (adele_ring l)
     (adele_topology l),euclidean) (ph) /\
   (?c. compact_in (general_linear_topology (adele_ring l) (adele_topology l))
     c /\
        !x. ~(x IN c) ==> (ph) x = Cx(&0)) /\
   rs SUBSET cbd_twisted_elliptic_set (k,l) h sg /\
   (!d. d IN cbd_twisted_elliptic_set (k,l) h sg
        ==> ?!r. r IN rs /\
                 ?a x. ring_unit l a /\ x IN
                   group_carrier(general_linear_group l:(B^2^2)group) /\
                       d = ring_matrix_mul l (ring_matrix_scalar l (a))
                         (ring_matrix_mul l (ring_matrix_mul l
                           (group_inv (general_linear_group l:(B^2^2)group) x)
                             r) ((ring_matrix_map sg:B^2^2->B^2^2) x))) /\
   (!r. r IN rs ==> ds r SUBSET det_norm_slab l alpha beta /\
   fundamental_domain (IMAGE (ring_matrix_map (adele_map l))
          {x | ?b t. ring_unit l b /\ t IN {t | t IN group_carrier
            (general_linear_group l:(B^2^2)group) /\
          group_mul (general_linear_group l:(B^2^2)group)
            (group_mul (general_linear_group l:(B^2^2)group) t (r))
              (group_inv (general_linear_group l:(B^2^2)group)
                ((ring_matrix_map sg:B^2^2->B^2^2) t)) = r} /\
                     x = ring_matrix_mul l (ring_matrix_scalar l (b)) (t)})
                       (\a x. ring_matrix_mul (adele_ring l) a x)
     (restrict_measure (@m. haar_measure (general_linear_group(adele_ring l))
          (general_linear_topology (adele_ring l) (adele_topology l)) m)
            (det_norm_slab l alpha beta)) (ds r))
   ==> family_summable rs (\r. measure_integral (restrict_measure
     (@m. haar_measure (general_linear_group(adele_ring l))
          (general_linear_topology (adele_ring l) (adele_topology l)) m)
            (ds r))
     (\x. measure_integral nuz
            (\z. chi z * ph(ring_matrix_mul (adele_ring l)
              (ring_matrix_mul (adele_ring l)
                (group_inv (general_linear_group(adele_ring
                  l):(orbu_adele_b^2^2)group) x)
                    (ring_matrix_map (adele_map l) (r):(orbu_adele_b^2^2)))
              (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
                (ring_matrix_scalar (adele_ring l) (z)) (x))))))) /\
       cbd_twisted_elliptic_side (k,l) h sg s0 nuz omega chi ph =
       family_sum rs
        (\r. Cx(if (?y b. y IN group_carrier(general_linear_group
          l:(B^2^2)group) /\ ring_unit l b /\
          algebra_norm (k,l) h b = ring_neg k (ring_1 k) /\
          group_mul (general_linear_group l:(B^2^2)group)
            (group_mul (general_linear_group l:(B^2^2)group) y (r))
              (group_inv (general_linear_group l:(B^2^2)group)
                ((ring_matrix_map sg:B^2^2->B^2^2) y)) =
          ring_matrix_mul l (ring_matrix_scalar l (b)) (r)) then &1 / &2 else
            &1) *
             measure_integral (restrict_measure
               (@m. haar_measure (general_linear_group(adele_ring l))
          (general_linear_topology (adele_ring l) (adele_topology l)) m)
            (ds r))
     (\x. measure_integral nuz
            (\z. chi z * ph(ring_matrix_mul (adele_ring l)
              (ring_matrix_mul (adele_ring l)
                (group_inv (general_linear_group(adele_ring
                  l):(orbu_adele_b^2^2)group) x)
                    (ring_matrix_map (adele_map l) (r):(orbu_adele_b^2^2)))
              (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
                (ring_matrix_scalar (adele_ring l) (z)) (x)))))))`,
  REWRITE_TAC[cbd_twisted_elliptic_side] THEN
  REWRITE_TAC[ORBU_GL_MUL_ETA; GSYM ORBU_GL_MUL] THEN REPEAT GEN_TAC THEN
  ORBU_LABEL_CONJ_TAC
   ["cyc"; "md"; "chc"; "chi"; "fc"; "fs"; "rse"; "rep"; "dom"] THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP ORBU_CYCLIC_FACTS) THEN
  USE_THEN "md" MP_TAC THEN REWRITE_TAC[cbd_measure_data] THEN
  ORBU_LABEL_CONJ_TAC ["sl"; "hz"; "fo"] THEN
  SUBGOAL_THEN `measure_carrier (nuz:(orbu_adele_b)measure_space) =
    {z:orbu_adele_b | ring_unit (adele_ring (l:B ring)) z}`
  (LABEL_TAC "zc") THENL
   [USE_THEN "hz" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; UNIT_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `restrict_measure (nuz:(orbu_adele_b)measure_space)
    ({z:orbu_adele_b | ring_unit (adele_ring (l:B ring)) z}) = nuz`
  (LABEL_TAC "rn") THENL
   [USE_THEN "zc" (SUBST1_TAC o SYM) THEN
    MATCH_ACCEPT_TAC RESTRICT_MEASURE_CARRIER;
    ALL_TAC] THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SIGMA_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["g1"; "g2"; "g3"; "g4"; "g5"; "g6"] THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SIGMA_IDELE_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ORBU_LABEL_CONJ_TAC ["i1"; "i2"; "i3"] THEN
  MP_TAC(SPECL [`l:B ring`; `sg:B->B`] ORBU_SG0_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "og" o el 5 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `(!z. z IN principal_ideles (l:B ring) ==> z IN
     {z:orbu_adele_b | ring_unit (adele_ring (l:B ring)) z}) /\ ring_1
       (adele_ring (l:B ring)) IN principal_ideles (l:B ring) /\
    (!b. ring_unit l b ==> adele_map l b IN {z:orbu_adele_b | ring_unit
      (adele_ring (l:B ring)) z})`
  (ORBU_LABELS_TAC ["pu"; "p1"; "am"]) THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPEC `l:B ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; `s0:orbu_adele_b^2^2->bool`;
    `nuz:(orbu_adele_b)measure_space`; `omega:orbu_adele_b->bool`;
      `chi:orbu_adele_b->complex`;
    `ph:orbu_adele_b^2^2->complex`; `{z:orbu_adele_b | ring_unit
      (adele_ring (l:B ring)) z}`; `cbd_twisted_elliptic_set
        ((k:A ring),(l:B ring)) (h:A->B) (sg:B->B)`; `sigma_adelic_act
          (l:B ring) (sg:B->B)`; `adele_transport ((l:B ring),l) (sg:B->B)`;
            `(ring_matrix_map (sg:B->B):B^2^2->B^2^2)`;
    `rs:B^2^2->bool`; `\r:B^2^2. {x | ?b t. ring_unit (l:B ring) b /\ t IN
      {t | t IN group_carrier (general_linear_group (l:B ring):(B^2^2)group) /\
        group_mul (general_linear_group (l:B ring):(B^2^2)group)
          (group_mul (general_linear_group (l:B ring):(B^2^2)group) t (r))
            (group_inv (general_linear_group (l:B ring):(B^2^2)group)
              ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) t)) = r} /\ x =
                group_mul (general_linear_group (l:B ring):(B^2^2)group)
                  ((ring_matrix_scalar (l:B ring):B->B^2^2) b) t}`;
                    `ds:B^2^2->orbu_adele_b^2^2->bool`;
    `\r:B^2^2. (if (?y b. y IN group_carrier
      (general_linear_group (l:B ring):(B^2^2)group) /\ ring_unit (l:B ring) b
        /\ algebra_norm ((k:A ring),l) (h:A->B) b = ring_neg k (ring_1 k) /\
          group_mul (general_linear_group (l:B ring):(B^2^2)group)
            (group_mul (general_linear_group (l:B ring):(B^2^2)group) y (r))
              (group_inv (general_linear_group (l:B ring):(B^2^2)group)
                ((ring_matrix_map (sg:B->B):B^2^2->B^2^2) y)) = group_mul
                  (general_linear_group (l:B ring):(B^2^2)group)
                    ((ring_matrix_scalar (l:B ring):B->B^2^2) b) (r)) then &1 /
                      &2 else &1)`] ORBU_UNFOLD_GENERAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "md" ACCEPT_TAC;
      USE_THEN "chc" ACCEPT_TAC; USE_THEN "chi" ACCEPT_TAC;
      USE_THEN "fc" ACCEPT_TAC; USE_THEN "fs" ACCEPT_TAC;
      (* 7, 8: the ideles of l *)
      MP_TAC(ISPEC `unit_group(adele_ring (l:B ring))` CARRIER_SUBGROUP_OF)
        THEN
      REWRITE_TAC[UNIT_GROUP];
      MP_TAC(ISPEC `idele_topology (l:B ring)` OPEN_IN_TOPSPACE) THEN
      MP_TAC(ISPEC `l:B ring` TOPSPACE_IDELE_TOPOLOGY) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
      (* 9 to 18: the action of sg *)
      USE_THEN "g1" ACCEPT_TAC; USE_THEN "g2" ACCEPT_TAC;
      USE_THEN "g3" ACCEPT_TAC; USE_THEN "g4" ACCEPT_TAC;
      USE_THEN "i3" ACCEPT_TAC; USE_THEN "i1" ACCEPT_TAC;
      X_GEN_TAC `a:orbu_adele_b` THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [USE_THEN "i1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "pu" MATCH_ACCEPT_TAC];
      X_GEN_TAC `b:orbu_adele_b` THEN STRIP_TAC THEN
      USE_THEN "i2" (MP_TAC o SPEC `b:orbu_adele_b`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:orbu_adele_b` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `a:orbu_adele_b` THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "pu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "og" ACCEPT_TAC; USE_THEN "g6" ACCEPT_TAC;
      (* 19 to 21: the twisted elliptic set *)
      REWRITE_TAC[SUBSET; cbd_twisted_elliptic_set; IN_ELIM_THM] THEN
      SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ORBU_TWISTED_ELLIPTIC_SET_SCALAR THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ORBU_TWISTED_ELLIPTIC_SET_CONJ THEN ASM_REWRITE_TAC[];
      (* 22: integrability *)
      MAP_EVERY X_GEN_TAC [`chi1:orbu_adele_b->complex`;
        `f1:orbu_adele_b^2^2->complex`] THEN
      ORBU_CONJ_ASSUME_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
        `beta:real`; `s0:orbu_adele_b^2^2->bool`;
          `nuz:(orbu_adele_b)measure_space`;
        `omega:orbu_adele_b->bool`; `chi1:orbu_adele_b->complex`;
        `f1:orbu_adele_b^2^2->complex`] ORB_ELL_INTEGRABLE_ABOVE) THEN
      REWRITE_TAC[GSYM ORBU_GL_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      (* 23 to 25: the representatives and the groups hs r *)
      USE_THEN "rse" ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `d:B^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
      EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN X_GEN_TAC `r:B^2^2` THEN DISCH_TAC THEN
      USE_THEN "dom" (MP_TAC o SPEC `r:B^2^2`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `r:B^2^2`]
       ORBU_UPPER_STABILIZER) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "cyc" ACCEPT_TAC;
          USE_THEN "rse" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(fun th -> REPEAT CONJ_TAC THENL
       [ACCEPT_TAC(el 0 (CONJUNCTS th)); FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC(el 1 (CONJUNCTS th));
        ACCEPT_TAC(el 2 (CONJUNCTS th))])];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN USE_THEN "rn" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `chi:orbu_adele_b->complex`)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:orbu_adele_b` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN group_setmul (unit_group(adele_ring (l:B ring)))
      (principal_ideles (l:B ring)) ({z:orbu_adele_b | ring_unit
        (adele_ring (l:B ring)) z})`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_GROUP_SETMUL; ORBU_UG_MUL; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 (adele_ring (l:B ring))`; `z:orbu_adele_b`]
      THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "p1" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

remove_type_abbrev "orbu_adele";;
remove_type_abbrev "orbu_adele_b";;

the_interface := cbd_orb_unfold_saved_interface;;
type_invention_error := cbd_orb_unfold_saved_tie;;
