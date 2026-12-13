(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE KERNEL THEOREM.         *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml: a function field l over an algebraically closed valued  *)
(* field k, two charts with one residue curve fb, m annuli adom e with       *)
(* parameters t1 e and moduli q e) and a divisor d of l write                *)
(*                                                                           *)
(*   n_e(d) = the sum of the coefficients of d at the places of adom e,      *)
(*   L_e(d) = the sum over the places P of adom e of the coefficient of d    *)
(*            at P times log abv (t1 e at P).                                *)
(*                                                                           *)
(* This file proves:                                                         *)
(*                                                                           *)
(*  1. The degree of d is the sum of the degrees of its two reductions and   *)
(*     of the n_e(d) (CURVE_COVER_DEGREE_SPLIT); the annuli are disjoint     *)
(*     from each other and from the chart domains (CURVE_COVER_ANNULUS_      *)
(*     UNIQUE).                                                              *)
(*  2. THE KERNEL THEOREM (CURVE_COVER_KERNEL). Let d have degree 0, and     *)
(*     let there be integers b e and a real lam with                         *)
(*       L_e(d) = lam + b e * log abv (q e) for every e < m, and             *)
(*       the sum of the b e = - the degree of the reduction of d on chart 2. *)
(*     Then there is a function f, with multiples c1 f and c2 f that are     *)
(*     regular with nonzero residue on the two charts, such that d + div f   *)
(*     is admissible (supported on the two chart domains, with reductions    *)
(*     of degree 0). Moreover log abv c1 - log abv c2 = - lam; the residue   *)
(*     of c1 f on chart 1 has the order b e - n_e(d) at the node xs e, the   *)
(*     residue of c2 f on chart 2 has the order - b e at the node xt e; and  *)
(*     off the nodes the divisors of the two residues are the differences    *)
(*     of the reductions of d + div f and of d. Hence the class of d is      *)
(*     good (CURVE_COVER_KERNEL_ADMISSIBLE, CURVE_COVER_KERNEL_GOOD_CLASS).  *)
(*  3. The converse (CURVE_COVER_PRINCIPAL_SLOPES, CURVE_COVER_ADMISSIBLE_   *)
(*     SLOPES), and so THE KERNEL STATEMENT ON CLASSES: the class of a       *)
(*     divisor d of degree 0 is good if and only if such b and lam exist     *)
(*     (CURVE_COVER_GOOD_CLASS_SLOPES).                                      *)
(*  4. Corollaries. A map of the places that keeps the chart domains, every  *)
(*     annulus and the absolute value of the parameter on it moves every     *)
(*     divisor by a divisor of good class (CURVE_COVER_KERNEL_DEPTH_MAP;     *)
(*     for an automorphism that fixes the covering: CURVE_COVER_KERNEL_      *)
(*     INERTIAL); no hypothesis on the value group is needed. Two places of  *)
(*     one annulus at complementary depths (the product of the absolute      *)
(*     values of the parameter is abv (q e)) are equivalent, up to a good    *)
(*     class, to a place of each chart (CURVE_COVER_COMPLEMENTARY_DEPTHS).   *)
(*     A divisor d of degree 0 such that n d is the divisor of a function    *)
(*     whose residue on chart 2 has orders divisible by n at the nodes has   *)
(*     a good class (CURVE_COVER_KUMMER_GOOD_CLASS). With one annulus every  *)
(*     class is good (CURVE_COVER_ONE_NODE_GOOD_CLASS).                      *)
(*                                                                           *)
(* The proof of 2 is by general position on the residue curve (for the two   *)
(* reductions of d twisted at the nodes), Riemann's inequality, and the      *)
(* laws of the residues of a function along the charts and the annuli        *)
(* (FLT/mg_cover_sp.ml); it is described before the theorem.                 *)
(*                                                                           *)
(* GENERAL LEMMAS (no definition of mg_cover_defs.ml is used):               *)
(* FRAG_WEIGHT_SUPERSET, _0, _OF, _ADD, _SUB, _CMUL, _EXTEND and             *)
(* FRAG_MASS_SUPERSET, _0, _OF, _ADD, _SUB, _EXTEND (weighted sums of the    *)
(* coefficients of a frag over a set); ISUM_WEIGHT_BAND; ALPHA_CANON_CONV    *)
(* with INT_ARITH_ALPHA_TAC and REAL_ARITH_ALPHA_TAC (arithmetic up to the   *)
(* names of bound variables); CURVE_LSPACE_DROP_FINITE,                      *)
(* CURVE_GENERAL_POSITION_PLACE, CURVE_GENERAL_POSITION_FAMILY (general      *)
(* position for finitely many divisors at once, with distinct places in a    *)
(* given infinite set), CURVE_DIVISOR_OF_FAMILY;                             *)
(* CURVE_GENERAL_POSITION_NEGATIVE; CURVE_ANNULUS_PLACE_BAND;                *)
(* CURVE_PIC0_COSET_EQ_OF_SUB.                                               *)
(*                                                                           *)
(* The file needs FLT/mg_cover_hom.ml only; its text is read with num        *)
(* on top, then real, then int, and the interface and type_invention_error   *)
(* are restored at the end.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 36 theorems of this file are kept.  *)

let mg_cover_ker_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_hom.ml";;
type_invention_error := true;;

let mg_cover_ker_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Weighted sums of the coefficients of a frag over a set u: the sum over    *)
(* the a in u of d(a) * gw(a) is additive in d, and it may be taken over any *)
(* set that contains the support of d.                                       *)
(* ------------------------------------------------------------------------- *)

let FRAG_WEIGHT_SUPERSET = prove
 (`!(d:A frag) u (gw:A->real) t.
        frag_support d SUBSET t
        ==> sum {a | a IN frag_support d /\ a IN u}
                (\a. real_of_int(dest_frag d a) * gw a) =
            sum {a | a IN t /\ a IN u}
                (\a. real_of_int(dest_frag d a) * gw a)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO]);;

let FRAG_WEIGHT_0 = prove
 (`!(u:A->bool) (gw:A->real).
        sum {a | a IN frag_support (frag_0:A frag) /\ a IN u}
            (\a. real_of_int(dest_frag (frag_0:A frag) a) * gw a) = &0`,
  REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY; EMPTY_GSPEC; SUM_CLAUSES]);;

let FRAG_WEIGHT_OF = prove
 (`!(u:A->bool) (gw:A->real) c.
        sum {a | a IN frag_support (frag_of c) /\ a IN u}
            (\a. real_of_int(dest_frag (frag_of c) a) * gw a) =
        if c IN u then gw c else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `{a:A | a = c /\ a IN u} = {c}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUM_SING; DEST_FRAG_OF; int_of_num_th; REAL_MUL_LID];
    SUBGOAL_THEN `{a:A | a = c /\ a IN u} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[SUM_CLAUSES]]]);;

let FRAG_WEIGHT_ADD = prove
 (`!(u:A->bool) (gw:A->real) c1 c2.
        sum {a | a IN frag_support (frag_add c1 c2) /\ a IN u}
            (\a. real_of_int(dest_frag (frag_add c1 c2) a) * gw a) =
        sum {a | a IN frag_support c1 /\ a IN u}
            (\a. real_of_int(dest_frag c1 a) * gw a) +
        sum {a | a IN frag_support c2 /\ a IN u}
            (\a. real_of_int(dest_frag c2 a) * gw a)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `t = frag_support (c1:A frag) UNION frag_support c2` THEN
  SUBGOAL_THEN
   `frag_support (frag_add c1 c2) SUBSET (t:A->bool) /\
    frag_support (c1:A frag) SUBSET t /\ frag_support c2 SUBSET t /\
    FINITE {a:A | a IN t /\ a IN u}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FRAG_SUPPORT_ADD] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[]; SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  MAP_EVERY (fun d -> MP_TAC(ISPECL
    [d; `u:A->bool`; `gw:A->real`; `t:A->bool`] FRAG_WEIGHT_SUPERSET))
   [`c2:A frag`; `c1:A frag`; `frag_add c1 (c2:A frag)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_ADD; int_add_th] THEN REAL_ARITH_TAC);;

let FRAG_WEIGHT_SUB = prove
 (`!(u:A->bool) (gw:A->real) c1 c2.
        sum {a | a IN frag_support (frag_sub c1 c2) /\ a IN u}
            (\a. real_of_int(dest_frag (frag_sub c1 c2) a) * gw a) =
        sum {a | a IN frag_support c1 /\ a IN u}
            (\a. real_of_int(dest_frag c1 a) * gw a) -
        sum {a | a IN frag_support c2 /\ a IN u}
            (\a. real_of_int(dest_frag c2 a) * gw a)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `t = frag_support (c1:A frag) UNION frag_support c2` THEN
  SUBGOAL_THEN
   `frag_support (frag_sub c1 c2) SUBSET (t:A->bool) /\
    frag_support (c1:A frag) SUBSET t /\ frag_support c2 SUBSET t /\
    FINITE {a:A | a IN t /\ a IN u}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FRAG_SUPPORT_SUB] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[]; SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  MAP_EVERY (fun d -> MP_TAC(ISPECL
    [d; `u:A->bool`; `gw:A->real`; `t:A->bool`] FRAG_WEIGHT_SUPERSET))
   [`c2:A frag`; `c1:A frag`; `frag_sub c1 (c2:A frag)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GSYM SUM_SUB] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_SUB; int_sub_th] THEN REAL_ARITH_TAC);;

let FRAG_WEIGHT_CMUL = prove
 (`!(u:A->bool) (gw:A->real) n c.
        sum {a | a IN frag_support (frag_cmul n c) /\ a IN u}
            (\a. real_of_int(dest_frag (frag_cmul n c) a) * gw a) =
        real_of_int n *
        sum {a | a IN frag_support c /\ a IN u}
            (\a. real_of_int(dest_frag c a) * gw a)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`frag_cmul n (c:A frag)`; `u:A->bool`; `gw:A->real`;
                 `frag_support (c:A frag)`] FRAG_WEIGHT_SUPERSET) THEN
  REWRITE_TAC[FRAG_SUPPORT_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_CMUL; int_mul_th] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Canonical names for bound variables.                                      *)
(* The linear arithmetic procedures take two alpha-equivalent atoms          *)
(* whose bound variables have different names for different atoms, and       *)
(* every set abstraction has a bound variable of its own. The conversion     *)
(* names every bound variable by its depth, so that alpha- equivalent        *)
(* subterms at the same depth become identical.                              *)
(* ------------------------------------------------------------------------- *)

let rec ALPHA_CANON_CONV d tm =
  if is_abs tm then
    let v,_ = dest_abs tm in
    let v' = mk_var("cv%"^string_of_int d,type_of v) in
    (ALPHA_CONV v' THENC ABS_CONV (ALPHA_CANON_CONV (d + 1))) tm
  else if is_comb tm then COMB_CONV (ALPHA_CANON_CONV d) tm
  else REFL tm;;

let INT_ARITH_ALPHA_TAC = CONV_TAC(ALPHA_CANON_CONV 0) THEN INT_ARITH_TAC;;

let REAL_ARITH_ALPHA_TAC = CONV_TAC(ALPHA_CANON_CONV 0) THEN REAL_ARITH_TAC;;

let FRAG_WEIGHT_EXTEND = prove
 (`!(r:A->B) (u:B->bool) (gw:B->real) (d:A frag).
        sum {b | b IN frag_support (frag_extend (frag_of o r) d) /\ b IN u}
            (\b. real_of_int(dest_frag (frag_extend (frag_of o r) d) b) *
                 gw b) =
        sum {a | a IN frag_support d /\ r a IN u}
            (\a. real_of_int(dest_frag d a) * gw (r a))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{a:A | (r:A->B) a IN u}`; `\a:A. (gw:B->real) (r a)`]
    FRAG_WEIGHT_SUB) THEN
  MP_TAC(ISPECL [`{a:A | (r:A->B) a IN u}`; `\a:A. (gw:B->real) (r a)`]
    FRAG_WEIGHT_OF) THEN
  MP_TAC(ISPECL [`{a:A | (r:A->B) a IN u}`; `\a:A. (gw:B->real) (r a)`]
    FRAG_WEIGHT_0) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
  SPEC_TAC(`d:A frag`,`d:A frag`) THEN
  MATCH_MP_TAC(MESON[SUBSET_UNIV]
   `(!c:A frag. frag_support c SUBSET (:A) ==> P c) ==> (!c. P c)`) THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  ASM_REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF; FRAG_EXTEND_SUB; o_THM;
                  IN_UNIV; FRAG_WEIGHT_0; FRAG_WEIGHT_OF; FRAG_WEIGHT_SUB] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for the sums of the coefficients themselves (the mass of a frag  *)
(* on a set).                                                                *)
(* ------------------------------------------------------------------------- *)

let FRAG_MASS_SUPERSET = prove
 (`!(d:A frag) u t.
        frag_support d SUBSET t
        ==> isum {a | a IN frag_support d /\ a IN u} (dest_frag d) =
            isum {a | a IN t /\ a IN u} (dest_frag d)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ISUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[]);;

let FRAG_MASS_0 = prove
 (`!u:A->bool.
        isum {a | a IN frag_support (frag_0:A frag) /\ a IN u}
             (dest_frag (frag_0:A frag)) = &0`,
  REWRITE_TAC[FRAG_SUPPORT_0; NOT_IN_EMPTY; EMPTY_GSPEC; ISUM_CLAUSES]);;

let FRAG_MASS_OF = prove
 (`!(u:A->bool) c.
        isum {a | a IN frag_support (frag_of c) /\ a IN u}
             (dest_frag (frag_of c)) = if c IN u then &1 else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FRAG_SUPPORT_OF; IN_SING] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `{a:A | a = c /\ a IN u} = {c}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ISUM_SING; DEST_FRAG_OF];
    SUBGOAL_THEN `{a:A | a = c /\ a IN u} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[ISUM_CLAUSES]]]);;

let FRAG_MASS_SUB = prove
 (`!(u:A->bool) c1 c2.
        isum {a | a IN frag_support (frag_sub c1 c2) /\ a IN u}
             (dest_frag (frag_sub c1 c2)) =
        isum {a | a IN frag_support c1 /\ a IN u} (dest_frag c1) -
        isum {a | a IN frag_support c2 /\ a IN u} (dest_frag c2)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `t = frag_support (c1:A frag) UNION frag_support c2` THEN
  SUBGOAL_THEN
   `frag_support (frag_sub c1 c2) SUBSET (t:A->bool) /\
    frag_support (c1:A frag) SUBSET t /\ frag_support c2 SUBSET t /\
    FINITE {a:A | a IN t /\ a IN u}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FRAG_SUPPORT_SUB] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[]; SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_RESTRICT THEN
    REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  MAP_EVERY (fun d -> MP_TAC(ISPECL
    [d; `u:A->bool`; `t:A->bool`] FRAG_MASS_SUPERSET))
   [`c2:A frag`; `c1:A frag`; `frag_sub c1 (c2:A frag)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GSYM ISUM_SUB; DEST_FRAG_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Nonnegative integers n(x) with weights w(x) in a band lq < w(x) < 0: the  *)
(* weighted sum lies between (sum n) * lq and 0, and it is 0 only when every *)
(* n(x) is 0.                                                                *)
(* ------------------------------------------------------------------------- *)

let ISUM_WEIGHT_BAND = prove
 (`!(ps:A->bool) (n:A->int) (w:A->real) lq.
        FINITE ps /\
        (!x. x IN ps ==> &0 <= n x /\ lq < w x /\ w x < &0)
        ==> real_of_int(isum ps n) * lq <=
            sum ps (\x. real_of_int(n x) * w x) /\
            sum ps (\x. real_of_int(n x) * w x) <= &0 /\
            (sum ps (\x. real_of_int(n x) * w x) = &0
             ==> !x. x IN ps ==> n x = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ps
          ==> &0 <= real_of_int(n x) /\ lq <= w x /\ w x <= &0 /\ w x < &0`
  (LABEL_TAC "bd") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN
    ASM_REWRITE_TAC[int_le; int_of_num_th] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ps ==> &0 <= --(real_of_int(n x) * w x)`
  (LABEL_TAC "pos") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_RNEG] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    USE_THEN "bd" (MP_TAC o C MATCH_MP (ASSUME `(x:A) IN ps`)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[int_isum; GSYM SUM_RMUL] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    USE_THEN "bd" (MP_TAC o C MATCH_MP (ASSUME `(x:A) IN ps`)) THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= --x ==> x <= &0`) THEN
    REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_POS_LE THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:A. --(real_of_int(n x) * w x)`; `ps:A->bool`]
      SUM_POS_EQ_0) THEN
    ASM_REWRITE_TAC[SUM_NEG; REAL_NEG_0] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ps` THEN
    ASM_REWRITE_TAC[REAL_NEG_EQ_0; REAL_ENTIRE; int_eq; int_of_num_th] THEN
    USE_THEN "bd" (MP_TAC o C MATCH_MP (ASSUME `(x:A) IN ps`)) THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* General position for finitely many divisors at once.                      *)
(* For a divisor d with ell(d) > 0 all but finitely many places w lower ell  *)
(* by one: a nonzero section z of d is not a section of d - w unless w lies  *)
(* in the support of d + div z.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_DROP_FINITE = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d)) /\
        ~(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d)) = 0)
        ==> FINITE
             {w | curve_place (k,l) h w /\
                  ~(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h (frag_sub d (frag_of w)))) + 1 =
                    module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d)))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier l /\
    !w. curve_place (k,l) (h:A->B) w
        ==> &0 <= curve_ord l w z + dest_frag d w`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:B) IN curve_lspace (k,l) (h:A->B) d` THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPEC `z:B` (REWRITE_RULE[curve_has_principal_divisors]
   (ASSUME `curve_has_principal_divisors (k,l) (h:A->B)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\
        ~(w IN frag_support (frag_add d p))
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_sub d (frag_of w)))) + 1 =
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_LSPACE_DIMENSION_DROP THEN EXISTS_TAC `z:B` THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((w:B->bool) IN frag_support (frag_add d p))` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM; DEST_FRAG_ADD] THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `frag_support (frag_add d (p:(B->bool)frag))` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let CURVE_GENERAL_POSITION_PLACE = prove
 (`!k l (h:A->B) ds s.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> curve_place_degree (k,l) h w = 1) /\
        FINITE ds /\
        (!d. d IN ds
             ==> d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                 finitely_generated_module k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h d)) /\
                 ~(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d)) = 0)) /\
        s SUBSET {w | curve_place (k,l) h w} /\ INFINITE s
        ==> ?w. w IN s /\
                !d. d IN ds
                    ==> module_dimension k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h
                             (frag_sub d (frag_of w)))) + 1 =
                        module_dimension k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h d))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `bad = UNIONS (IMAGE
      (\d. {w | curve_place (k,l) (h:A->B) w /\
                ~(module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h (frag_sub d (frag_of w)))) + 1 =
                  module_dimension k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h d)))}) ds)` THEN
  SUBGOAL_THEN `FINITE(bad:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "bad" THEN REWRITE_TAC[FINITE_UNIONS] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_LSPACE_DROP_FINITE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:(B->bool)->bool`; `bad:(B->bool)->bool`]
    INFINITE_DIFF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "bad" THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `d:(B->bool)frag` THEN
  ASM_CASES_TAC `(d:(B->bool)frag) IN ds` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) w`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM SET_TAC[]);;

let CURVE_GENERAL_POSITION_FAMILY = prove
 (`!k l (h:A->B) ds r s.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        FINITE ds /\
        (!d. d IN ds
             ==> d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                 r <= module_dimension k
                       (submodule_generated k (algebra_module (k,l) h)
                         (curve_lspace (k,l) h d))) /\
        s SUBSET {w | curve_place (k,l) h w} /\ INFINITE s
        ==> ?t. FINITE t /\ t SUBSET s /\ CARD t = r /\
                !d. d IN ds
                    ==> module_dimension k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h
                             (frag_sub d (iterate frag_add t frag_of)))) +
                        r =
                        module_dimension k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac fe co fg fin fam sub inf" THEN
  USE_THEN "co" (STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
  (LABEL_TAC "d1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_LSPACE_ZERO_FINITE_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`
  (LABEL_TAC "fgm") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CURVE_LSPACE_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (!d. d IN ds
             ==> n <= module_dimension k
                       (submodule_generated k (algebra_module (k,l) (h:A->B))
                         (curve_lspace (k,l) h d)))
        ==> ?t. FINITE t /\ t SUBSET s /\ CARD t = n /\
                !d. d IN ds
                    ==> module_dimension k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h
                             (frag_sub d (iterate frag_add t frag_of)))) +
                        n =
                        module_dimension k
                         (submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) h d))`
   (fun th -> MATCH_MP_TAC th THEN ASM_SIMP_TAC[]) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `{}:(B->bool)->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CARD_CLAUSES; ADD_CLAUSES] THEN
    REWRITE_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD;
                NEUTRAL_FRAG_ADD;
                FRAG_MODULE `frag_sub (d:(B->bool)frag) frag_0 = d`];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN DISCH_THEN(LABEL_TAC "big") THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    USE_THEN "big" (MP_TAC o C MATCH_MP
     (ASSUME `(d:(B->bool)frag) IN ds`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tt"))))) THEN
  ABBREV_TAC
   `tt = iterate frag_add t (frag_of:(B->bool)->(B->bool)frag)` THEN
  SUBGOAL_THEN
   `tt IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN
    MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE (\d:(B->bool)frag. frag_sub d tt) ds) /\
    (s DIFF t) SUBSET {w | curve_place (k,l) (h:A->B) w} /\
    INFINITE (s DIFF t:(B->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; INFINITE_DIFF_FINITE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN IMAGE (\d:(B->bool)frag. frag_sub d tt) ds
        ==> d IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
            finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) /\
            ~(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d)) = 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    USE_THEN "fam" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(d:(B->bool)frag) IN ds`)) THEN
    SUBGOAL_THEN
     `frag_sub d tt IN group_carrier
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "tt" (MP_TAC o C MATCH_MP
     (ASSUME `(d:(B->bool)frag) IN ds`)) THEN
    USE_THEN "big" (MP_TAC o C MATCH_MP
     (ASSUME `(d:(B->bool)frag) IN ds`)) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `IMAGE (\d:(B->bool)frag. frag_sub d tt) ds`;
    `s DIFF t:(B->bool)->bool`] CURVE_GENERAL_POSITION_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one"))) THEN
  SUBGOAL_THEN `(w:B->bool) IN s /\ ~(w IN t)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `(w:B->bool) INSERT t` THEN
  ASM_SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; INSERT_SUBSET] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD] THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_sub d (frag_add (frag_of w) tt) =
    frag_sub (frag_sub d tt) (frag_of (w:B->bool))`] THEN
  USE_THEN "one" (MP_TAC o SPEC `frag_sub d (tt:(B->bool)frag)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `d:(B->bool)frag` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "tt" (MP_TAC o C MATCH_MP
   (ASSUME `(d:(B->bool)frag) IN ds`)) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General position for finitely many divisors r of one negative degree -j:  *)
(* there are g + j - 1 places t off a given finite set with L(t + r) = 0     *)
(* for all of them at once. By Riemann-Roch ell(kc - r) = g + j - 1 for      *)
(* each r; the places lower all these dimensions to 0; Riemann-Roch again.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_GENERAL_POSITION_NEGATIVE = prove
 (`!k l (h:A->B) rs j c.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        FINITE rs /\ 0 < j /\
        (!r. r IN rs
             ==> r IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                 curve_divisor_degree (k,l) h r = -- &j) /\
        FINITE c
        ==> ?t. FINITE t /\
                (!y. y IN t ==> curve_place (k,l) h y /\ ~(y IN c)) /\
                CARD t + 1 = curve_genus (k,l) h + j /\
                !r. r IN rs
                    ==> curve_lspace (k,l) h
                         (frag_add (iterate frag_add t frag_of) r) =
                        {ring_0 l}`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac fe co fg pl fin j0 fam fc" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `kc:(B->bool)frag`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rr")))) THEN
  ABBREV_TAC `gn = curve_genus (k,l) (h:A->B)` THEN
  USE_THEN "co" (STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
  (LABEL_TAC "d1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_LSPACE_ZERO_FINITE_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`
  (LABEL_TAC "fgm") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CURVE_LSPACE_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `gn:num`] CURVE_RR_HYPOTHESIS_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_PLACES_INFINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE]; DISCH_TAC] THEN
  SUBGOAL_THEN `?nn. gn + j = nn + 1` (X_CHOOSE_TAC `nn:num`) THENL
   [EXISTS_TAC `(gn + j) - 1` THEN UNDISCH_TAC `0 < j` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&gn:int) + &j = &nn + &1` (LABEL_TAC "nn") THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN rs
        ==> frag_sub kc r IN group_carrier
              (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_sub kc r))) = nn`
  (LABEL_TAC "el") THENL
   [X_GEN_TAC `r:(B->bool)frag` THEN DISCH_TAC THEN
    USE_THEN "fam" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(r:(B->bool)frag) IN rs`)) THEN
    SUBGOAL_THEN
     `frag_sub kc r IN group_carrier
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                   `gn:num`; `frag_sub kc (r:(B->bool)frag)`]
      CURVE_RR_HYPOTHESIS_ELL) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `0 < j` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "nn" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `IMAGE (\r:(B->bool)frag. frag_sub kc r) rs`; `nn:num`;
    `{w | curve_place (k,l) (h:A->B) w} DIFF c`]
   CURVE_GENERAL_POSITION_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; SUBSET_DIFF; INFINITE_DIFF_FINITE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `r:(B->bool)frag` THEN DISCH_TAC THEN
    USE_THEN "el" (STRIP_ASSUME_TAC o C MATCH_MP
     (ASSUME `(r:(B->bool)frag) IN rs`)) THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tt"))))) THEN
  EXISTS_TAC `t:(B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `tt = iterate frag_add t (frag_of:(B->bool)->(B->bool)frag)` THEN
  SUBGOAL_THEN
   `tt IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h tt = &nn`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
      ASM SET_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `t:(B->bool)->bool`]
       CURVE_DIVISOR_DEGREE_ITERATE_SET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      USE_THEN "d1" MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `r:(B->bool)frag` THEN DISCH_TAC THEN
  USE_THEN "fam" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(r:(B->bool)frag) IN rs`)) THEN
  USE_THEN "el" (STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(r:(B->bool)frag) IN rs`)) THEN
  SUBGOAL_THEN
   `frag_add tt r IN group_carrier
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0_SING THEN ASM_SIMP_TAC[] THEN
  USE_THEN "tt" (MP_TAC o SPEC `frag_sub kc (r:(B->bool)frag)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `r:(B->bool)frag` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "rr" (MP_TAC o C MATCH_MP (ASSUME
   `frag_add tt r IN group_carrier
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`)) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_sub kc (frag_add tt r) =
    frag_sub (frag_sub kc r) (tt:(B->bool)frag)`] THEN
  USE_THEN "nn" MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The band of an annulus: at every place of an annulus with modulus q, q    *)
(* not 0, the absolute value of the parameter lies strictly between abv q    *)
(* and 1.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_ANNULUS_PLACE_BAND = prove
 (`!k l (h:A->B) v (abv:A->real) dom t q P.
        field k /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        (!a. a IN v ==> a IN ring_carrier k) /\
        curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k) /\ P IN dom
        ==> &0 < abv q /\
            abv q < abv(curve_eval (k,l) h P t) /\
            abv(curve_eval (k,l) h P t) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_annulus]) THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool` o el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P t` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `mm:A` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (mm:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(mm:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(q:A = ring_0 k)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (mm:A) IN v)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) q = abv c * abv (mm:A)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `c:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `mm:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A divisor with given integer coefficients at finitely many distinct       *)
(* places of degree 1.                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_OF_FAMILY = prove
 (`!k l (h:A->B) m (xs:num->B->bool) (c:num->int).
        (!e. e < m
             ==> curve_place (k,l) h (xs e) /\
                 curve_place_degree (k,l) h (xs e) = 1) /\
        (!e e'. e < m /\ e' < m /\ xs e = xs e' ==> e = e')
        ==> ?z. z IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w}) /\
                curve_divisor_degree (k,l) h z = isum {e | e < m} c /\
                (!e. e < m ==> dest_frag z (xs e) = c e) /\
                (!y. (!e. e < m ==> ~(xs e = y)) ==> dest_frag z y = &0)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `iterate frag_add {e | e < m}
      (\e. frag_cmul (c e) (frag_of ((xs:num->B->bool) e)))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`\e:num. frag_cmul (c e) (frag_of ((xs:num->B->bool) e))`;
      `{e:num | e < m}`] FRAG_SUPPORT_SUM) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] SUBSET_TRANS) THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (frag_of ((xs:num->B->bool) e))` THEN
    REWRITE_TAC[FRAG_SUPPORT_CMUL; FRAG_SUPPORT_OF; SING_SUBSET;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[CURVE_DIVISOR_DEGREE_ITERATE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
    ASM_SIMP_TAC[INT_MUL_RID];
    X_GEN_TAC `e0:num` THEN DISCH_TAC THEN
    SIMP_TAC[DEST_FRAG_SUM; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `isum {e:num | e < m} (\e. if e = e0 then (c:num->int) e0 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `e:num = e0` THENL
       [ASM_REWRITE_TAC[INT_MUL_RID]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((xs:num->B->bool) e0 = xs e)`
       (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:B->bool` THEN DISCH_TAC THEN
    SIMP_TAC[DEST_FRAG_SUM; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
    MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(y = (xs:num->B->bool) e)`
     (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two divisors that differ by a principal divisor have the same degree      *)
(* and the same class.                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_COSET_EQ_OF_SUB = prove
 (`!k l (h:A->B) x y.
        field l /\ curve_has_principal_divisors (k,l) h /\
        y IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        frag_sub x y IN curve_principal_divisors (k,l) h
        ==> x IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h x = curve_divisor_degree (k,l) h y /\
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) x =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `frag_sub x y IN
    group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_sub x y) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[IN_CURVE_PRINCIPAL_DIVISORS];
      MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_DEGREE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN group_carrier
          (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `x = frag_add (frag_sub x y) (y:(B->bool)frag)`
    SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `curve_divisor_degree (k,l) (h:A->B) (frag_sub x y) = &0` THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `x:(B->bool)frag`; `y:(B->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM;
              FRAG_MODULE
               `frag_add x (frag_neg y):(B->bool)frag = frag_sub x y`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 1. THE DEGREE OF A DIVISOR ON THE PARTS OF THE COVERING.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The degree of a divisor is the sum of the degrees of its two reductions   *)
(* and of its masses on the annuli (the covering is full, H7).               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_DEGREE_SPLIT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_divisor_degree (k,l) h d =
                 curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
                   (curve_chart_reduction (dom1,pm1) d) +
                 curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
                   (curve_chart_reduction (dom2,pm2) d) +
                 isum {e | e < m}
                      (\e. isum {P | P IN frag_support d /\ P IN adom e}
                                (dest_frag d))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 4 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    MAP_EVERY (fun c ->
      ASSUME_TAC(el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c))))
     [c1; c2]) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC FRAG_INDUCTION THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CURVE_DIVISOR_DEGREE_0; CURVE_CHART_REDUCTION_0;
                FRAG_MASS_0; ISUM_0; INT_ADD_LID];
    X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF; CURVE_CHART_REDUCTION_OF;
                FRAG_MASS_OF] THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "pl" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) a`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `isum {e | e < m}
             (\e. if (a:B->bool) IN adom e then &1 else &0:int) = &0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF; CURVE_DIVISOR_DEGREE_0;
                  INT_ADD_RID] THEN
      SUBGOAL_THEN
       `curve_place_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
          ((pm1:(B->bool)->(C->bool)) a) = 1`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `isum {e | e < m}
             (\e. if (a:B->bool) IN adom e then &1 else &0:int) = &0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF; CURVE_DIVISOR_DEGREE_0;
                  INT_ADD_RID; INT_ADD_LID] THEN
      SUBGOAL_THEN
       `curve_place_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
          ((pm2:(B->bool)->(C->bool)) a) = 1`
       (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `isum {e | e < m}
             (\e. if (a:B->bool) IN adom e then &1 else &0:int) = &1`
      SUBST1_TAC THENL
       [MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC
         `isum {i:num | i < m} (\i. if i = e then &1 else &0:int)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          ASM_SMT_TAC[];
          REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN INT_ARITH_ALPHA_TAC]];
    MAP_EVERY X_GEN_TAC [`c1:(B->bool)frag`; `c2:(B->bool)frag`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_CHART_REDUCTION_SUB;
                FRAG_MASS_SUB] THEN
    ASM_SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT] THEN INT_ARITH_ALPHA_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A place lies on at most one annulus; a place of a chart domain lies on    *)
(* none.                                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ANNULUS_UNIQUE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> (!e e' P. e < m /\ e' < m /\ P IN adom e /\ P IN adom e'
                   ==> e' = e) /\
         (!e P. e < m /\ (P IN dom1 \/ P IN dom2) ==> ~(P IN adom e))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `e':num`; `P:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "anp" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
    USE_THEN "pl" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e0:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
        MP_TAC(SPEC `e:num` th) THEN MP_TAC(SPEC `e':num` th))))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`e:num`; `P:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[TAUT `a \/ b ==> ~c <=> c ==> ~a /\ ~b`] THEN DISCH_TAC THEN
    USE_THEN "anp" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))])]);;

(* ========================================================================= *)
(* 2. GENERAL POSITION ON THE RESIDUE CURVE FOR TWISTED REDUCTIONS.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a divisor d of l and integers a e, b e at the nodes with              *)
(* deg (red_1 d) + sum a = 0 and deg (red_2 d) + sum b = 0, put R1 = red_1 d *)
(* + sum a e [xs e] and R2 = red_2 d + sum b e [xt e] (divisors of degree 0  *)
(* of the residue curve). There are places u1 off nodes1 and u2 off nodes2,  *)
(* genus l in all, with L(u1 + R1 - sum [xs e]) = 0 and L(u2 + R2 - [xt e0]) *)
(* = 0 for EVERY e0 < m. The statement has the two L-spaces unfolded.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_POSITION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (d:(B->bool)frag)
    (a:num->int) (b:num->int).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
       (curve_chart_reduction (dom1,pm1) d) + isum {e | e < m} a = &0 /\
     curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
       (curve_chart_reduction (dom2,pm2) d) + isum {e | e < m} b = &0
     ==> ?u1 u2.
           FINITE u1 /\ FINITE u2 /\
           (!y. y IN u1
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes1)) /\
           (!y. y IN u2
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes2)) /\
           CARD u1 + CARD u2 = curve_genus (k,l) h /\
           (!x. x IN ring_carrier fb /\
                (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                     ~(y IN nodes1)
                     ==> &0 <= curve_ord fb y x +
                               dest_frag
                                (curve_chart_reduction (dom1,pm1) d) y +
                               (if y IN u1 then &1 else &0)) /\
                (!e. e < m ==> &1 <= curve_ord fb (xs e) x + a e)
                ==> x = ring_0 fb) /\
           (!x e0. x IN ring_carrier fb /\ e0 < m /\
                   (!y. curve_place
                         (subfield_generated fb (IMAGE s v),fb) I y /\
                        ~(y IN nodes2)
                        ==> &0 <= curve_ord fb y x +
                                  dest_frag
                                   (curve_chart_reduction (dom2,pm2) d) y +
                                  (if y IN u2 then &1 else &0)) /\
                   (!e. e < m ==> &0 <= curve_ord fb (xt e) x + b e) /\
                   &1 <= curve_ord fb (xt e0) x + b e0
                   ==> x = ring_0 fb)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dd s1 s2" THEN
  USE_THEN "cov" (fun th ->
    MAP_EVERY ASSUME_TAC
     (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_RESIDUE_CURVE th))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 8 ths; el 9 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "n1" (el 1 ths) THEN
    LABEL_TAC "n2" (el 2 ths) THEN LABEL_TAC "i1" (el 3 ths) THEN
    LABEL_TAC "i2" (el 4 ths) THEN LABEL_TAC "nn" (el 5 ths)) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    ASSUME_TAC c1 THEN ASSUME_TAC c2 THEN
    MAP_EVERY (fun c ->
      let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c) in
      ASSUME_TAC(el 2 ths) THEN ASSUME_TAC(el 3 ths)) [c1; c2]) THEN
  USE_THEN "cov" (LABEL_TAC "ge" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GENUS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `d:(B->bool)frag`] COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN nodes1
         ==> dest_frag (curve_chart_reduction
               ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) d) x =
             &0) /\
    (!x. x IN nodes2
         ==> dest_frag (curve_chart_reduction
               ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) d) x =
             &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:C->bool` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `x:C->bool`] COMPONENT_CHART_REDUCTION_AT_NODE);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `x:C->bool`]
       COMPONENT_CHART_REDUCTION_AT_NODE)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `kb = subfield_generated fb (IMAGE (s:A->C) v)` THEN
  ABBREV_TAC
   `ra = curve_chart_reduction
          ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) d` THEN
  ABBREV_TAC
   `rb = curve_chart_reduction
          ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) d` THEN
  SUBGOAL_THEN
   `(!e. e < m
         ==> curve_place (kb,fb) I ((xs:num->C->bool) e) /\
             curve_place_degree (kb,fb) I (xs e) = 1) /\
    (!e. e < m
         ==> curve_place (kb,fb) I ((xt:num->C->bool) e) /\
             curve_place_degree (kb,fb) I (xt e) = 1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "nn" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `m:num`; `xs:num->C->bool`;
    `\e:num. (a:num->int) e - &1`] CURVE_DIVISOR_OF_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:(C->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "z1d")
     (CONJUNCTS_THEN2 (LABEL_TAC "z1n") (LABEL_TAC "z1o"))))) THEN
  SUBGOAL_THEN
   `curve_divisor_degree (kb,fb) I (z1:(C->bool)frag) =
    isum {e | e < m} a - &m`
  ASSUME_TAC THENL
   [REMOVE_THEN "z1d" SUBST1_TAC THEN
    SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT; ISUM_CONST; CARD_NUMSEG_LT] THEN
    REWRITE_TAC[ETA_AX; INT_MUL_RID];
    REMOVE_THEN "z1d" (K ALL_TAC)] THEN
  ABBREV_TAC `r1t = frag_add ra (z1:(C->bool)frag)` THEN
  SUBGOAL_THEN
   `r1t IN group_carrier
            (free_abelian_group {w | curve_place (kb,fb) I (w:C->bool)}) /\
    curve_divisor_degree (kb,fb) I r1t = -- &m`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r1t" THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_ADD] THEN
    REMOVE_THEN "s1" MP_TAC THEN INT_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?w:C->bool. curve_place (kb,fb) I w` ASSUME_TAC THENL
   [EXISTS_TAC `(xs:num->C->bool) 0` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN {r1t:(C->bool)frag}
        ==> r IN group_carrier
                  (free_abelian_group {w | curve_place (kb,fb) I w}) /\
            curve_divisor_degree (kb,fb) I r = -- &m`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:(C->bool)frag` THEN REWRITE_TAC[IN_SING] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`; `{r1t:(C->bool)frag}`; `m:num`;
    `nodes1:(C->bool)->bool`] CURVE_GENERAL_POSITION_NEGATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_SING]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(C->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "o1")
     (CONJUNCTS_THEN2 (LABEL_TAC "c1")
       (MP_TAC o SPEC `r1t:(C->bool)frag`))))) THEN
  REWRITE_TAC[IN_SING] THEN DISCH_THEN(LABEL_TAC "l1") THEN
  SUBGOAL_THEN
   `?zf. !e0:num.
          zf e0 IN group_carrier
            (free_abelian_group {w | curve_place (kb,fb) I (w:C->bool)}) /\
          curve_divisor_degree (kb,fb) I (zf e0) =
          isum {e | e < m}
               (\e. (b:num->int) e - (if e = e0 then &1 else &0)) /\
          (!e. e < m
               ==> dest_frag (zf e0) ((xt:num->C->bool) e) =
                   b e - (if e = e0 then &1 else &0)) /\
          (!y. (!e. e < m ==> ~(xt e = y)) ==> dest_frag (zf e0) y = &0)`
  (X_CHOOSE_THEN `zf:num->(C->bool)frag` (LABEL_TAC "zz")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `e0:num` THEN
    MP_TAC(ISPECL
     [`kb:C ring`; `fb:C ring`; `I:C->C`; `m:num`; `xt:num->C->bool`;
      `\e:num. (b:num->int) e - (if e = e0 then &1 else &0)`]
     CURVE_DIVISOR_OF_FAMILY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e0. e0 < m
         ==> curve_divisor_degree (kb,fb) I
               ((zf:num->(C->bool)frag) e0) = isum {e | e < m} b - &1`
  (LABEL_TAC "zd") THENL
   [X_GEN_TAC `e0:num` THEN DISCH_TAC THEN
    USE_THEN "zz" (fun th ->
      REWRITE_TAC[el 1 (CONJUNCTS(SPEC `e0:num` th))]) THEN
    SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM; ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN IMAGE (\e0:num. frag_add rb ((zf:num->(C->bool)frag) e0))
                   {e0 | e0 < m}
        ==> r IN group_carrier
                  (free_abelian_group {w | curve_place (kb,fb) I w}) /\
            curve_divisor_degree (kb,fb) I r = -- &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `e0:num` THEN DISCH_TAC THEN
    USE_THEN "zz" (ASSUME_TAC o CONJUNCT1 o SPEC `e0:num`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD] THEN
    USE_THEN "zd" (SUBST1_TAC o C MATCH_MP (ASSUME `(e0:num) < m`)) THEN
    REMOVE_THEN "s2" MP_TAC THEN INT_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE (\e0:num. frag_add rb ((zf:num->(C->bool)frag) e0))
                  {e0 | e0 < m}) /\ 0 < 1`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:C ring`; `fb:C ring`; `I:C->C`;
    `IMAGE (\e0:num. frag_add rb ((zf:num->(C->bool)frag) e0))
           {e0 | e0 < m}`;
    `1`; `nodes2:(C->bool)->bool`] CURVE_GENERAL_POSITION_NEGATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:(C->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "o2")
     (CONJUNCTS_THEN2 (LABEL_TAC "c2")
       (LABEL_TAC "l2" o REWRITE_RULE[FORALL_IN_IMAGE; IN_ELIM_THM]))))) THEN
  MAP_EVERY EXISTS_TAC [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "c1" MP_TAC THEN USE_THEN "c2" MP_TAC THEN
    USE_THEN "ge" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hy") (LABEL_TAC "hn"))) THEN
    SUBGOAL_THEN
     `(x:C) IN curve_lspace (kb,fb) I
        (frag_add (iterate frag_add u1 frag_of) r1t)`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "r1t" THEN
    ASM_SIMP_TAC[DEST_FRAG_ADD; DEST_FRAG_ITERATE_FRAG_OF] THEN
    ASM_CASES_TAC `(y:C->bool) IN nodes1` THENL
     [USE_THEN "n1" (MP_TAC o C MATCH_MP
       (ASSUME `(y:C->bool) IN nodes1`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `e:num`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      SUBGOAL_THEN `~((xs:num->C->bool) e IN u1)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "o1" (MP_TAC o C MATCH_MP
         (ASSUME `(xs:num->C->bool) e IN u1`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "hn" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      INT_ARITH_ALPHA_TAC;
      SUBGOAL_THEN `dest_frag (z1:(C->bool)frag) y = &0` SUBST1_TAC THENL
       [USE_THEN "z1o" MATCH_MP_TAC THEN
        X_GEN_TAC `e:num` THEN DISCH_TAC THEN DISCH_TAC THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
        USE_THEN "nn" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "hy" (MP_TAC o C MATCH_MP (CONJ
       (ASSUME `curve_place (kb,fb) (I:C->C) y`)
       (ASSUME `~((y:C->bool) IN nodes1)`))) THEN
      COND_CASES_TAC THEN INT_ARITH_ALPHA_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `e0:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hy")
     (CONJUNCTS_THEN2 (LABEL_TAC "hn") (LABEL_TAC "h0"))))) THEN
  SUBGOAL_THEN
   `(x:C) IN curve_lspace (kb,fb) I
      (frag_add (iterate frag_add u2 frag_of)
                (frag_add rb ((zf:num->(C->bool)frag) e0)))`
  MP_TAC THENL
   [ALL_TAC;
    USE_THEN "l2" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(e0:num) < m`); IN_SING])] THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[DEST_FRAG_ADD; DEST_FRAG_ITERATE_FRAG_OF] THEN
  ASM_CASES_TAC `(y:C->bool) IN nodes2` THENL
   [USE_THEN "n2" (MP_TAC o C MATCH_MP (ASSUME `(y:C->bool) IN nodes2`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    SUBGOAL_THEN `~((xt:num->C->bool) e IN u2)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "o2" (MP_TAC o C MATCH_MP
       (ASSUME `(xt:num->C->bool) e IN u2`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "zz" (fun th -> ASSUME_TAC(MATCH_MP
      (el 2 (CONJUNCTS(SPEC `e0:num` th))) (ASSUME `(e:num) < m`))) THEN
    ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `e:num = e0` THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "h0" MP_TAC THEN INT_ARITH_ALPHA_TAC;
      USE_THEN "hn" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      INT_ARITH_ALPHA_TAC];
    SUBGOAL_THEN `dest_frag ((zf:num->(C->bool)frag) e0) y = &0`
    SUBST1_TAC THENL
     [USE_THEN "zz" (fun th ->
        MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC `e0:num` th)))) THEN
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      USE_THEN "nn" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "hy" (MP_TAC o C MATCH_MP (CONJ
     (ASSUME `curve_place (kb,fb) (I:C->C) y`)
     (ASSUME `~((y:C->bool) IN nodes2)`))) THEN
    COND_CASES_TAC THEN INT_ARITH_ALPHA_TAC]);;

(* ========================================================================= *)
(* 3. THE KERNEL THEOREM.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One annulus. Let f have the scalings c1, c2 on the two charts, and let d  *)
(* be a divisor with d + div f effective on the annulus e and with the       *)
(* logarithmic sum lam + b log abv(q e) there. Put Lam = log abv c1 - log    *)
(* abv c2 + lam, al = ord_(xs e) r1(c1 f) + n_e(d) - b and be = ord_(xt e)   *)
(* r2(c2 f) + b. By the two end sums of the annulus for f, d + div f has the *)
(* mass al + be and the logarithmic sum Lam + be log abv(q e) on the         *)
(* annulus; as abv(q e) < abv(t1 e at P) < 1 there: Lam > 0 gives be >= 1,   *)
(* Lam < 0 gives al >= 1, and Lam = 0 gives be >= 0, with be = 0 only if al  *)
(* = 0 and d + div f has no place on the annulus.                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_ANNULUS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt e f c1 c2
    (d:(B->bool)frag) (df:(B->bool)frag) (b:int) lam.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     e < m /\ f IN ring_carrier l /\
     c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
     ring_mul l (h c1) f IN w1 /\
     ~(r1(ring_mul l (h c1) f) = ring_0 fb) /\
     ring_mul l (h c2) f IN w2 /\
     ~(r2(ring_mul l (h c2) f) = ring_0 fb) /\
     (!P. P IN adom e ==> dest_frag df P = curve_ord l P f) /\
     (!P. P IN adom e ==> &0 <= dest_frag d P + curve_ord l P f) /\
     sum {P | P IN frag_support d /\ P IN adom e}
         (\P. real_of_int(dest_frag d P) *
              log(abv(curve_eval (k,l) h P (t1 e)))) =
     lam + real_of_int b * log(abv(q e))
     ==> (&0 < (log(abv c1) - log(abv c2)) + lam
          ==> &1 <= curve_ord fb (xt e) (r2(ring_mul l (h c2) f)) + b) /\
         ((log(abv c1) - log(abv c2)) + lam < &0
          ==> &1 <= curve_ord fb (xs e) (r1(ring_mul l (h c1) f)) +
                    isum {P | P IN frag_support d /\ P IN adom e}
                         (dest_frag d) - b) /\
         ((log(abv c1) - log(abv c2)) + lam = &0
          ==> &0 <= curve_ord fb (xt e) (r2(ring_mul l (h c2) f)) + b /\
              (curve_ord fb (xt e) (r2(ring_mul l (h c2) f)) + b = &0
               ==> curve_ord fb (xs e) (r1(ring_mul l (h c1) f)) +
                   isum {P | P IN frag_support d /\ P IN adom e}
                        (dest_frag d) - b = &0 /\
                   !P. P IN adom e
                       ==> dest_frag d P + curve_ord l P f = &0))`,
  let rl1 = prove
   (`!x lq:real. lq < &0 /\ x * lq < &0 ==> &0 < x`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `~(x <= &0) ==> &0 < x`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x:real`; `--lq:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC)
  and rl2 = prove
   (`!x lq:real. lq < &0 /\ x * lq <= &0 ==> &0 <= x`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `~(x < &0) ==> &0 <= x`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--x:real`; `--lq:real`] REAL_LT_MUL) THEN
    ASM_REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov em fc c1c c2c f1 n1 f2 n2 dfp eff t1" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 5 ths; el 6 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 13 ths]) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th)
      (ASSUME `(e:num) < m`)) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 2 ths]) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(last(CONJUNCTS(MATCH_MP
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_MODULUS th)
      (ASSUME `(e:num) < m`))))) THEN
  ABBREV_TAC
   `ps = {P:B->bool | P IN frag_support d UNION frag_support df /\
                      P IN adom (e:num)}` THEN
  SUBGOAL_THEN
   `FINITE (ps:(B->bool)->bool) /\ ps SUBSET adom (e:num) /\
    (!P. P IN adom e /\ ~(P IN ps)
         ==> dest_frag (d:(B->bool)frag) P = &0 /\
             curve_ord l P (f:B) = &0)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "off"))) THENL
   [EXPAND_TAC "ps" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN
      REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT];
      SET_TAC[];
      X_GEN_TAC `P:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_UNION; frag_support] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
      USE_THEN "dfp" (SUBST1_TAC o SYM o C MATCH_MP
       (ASSUME `(P:B->bool) IN adom (e:num)`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o
    SPECL [`e:num`; `f:B`; `c1:A`; `c2:A`; `ps:(B->bool)->bool`] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `oa = curve_ord fb ((xs:num->C->bool) e)
           ((r1:B->C)(ring_mul l (h(c1:A)) f))` THEN
  ABBREV_TAC
   `ob = curve_ord fb ((xt:num->C->bool) e)
           ((r2:B->C)(ring_mul l (h(c2:A)) f))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bi") (LABEL_TAC "br")) THEN
  MP_TAC(ISPECL
   [`d:(B->bool)frag`; `(adom:num->(B->bool)->bool) e`;
    `\P:B->bool. log((abv:A->real)(curve_eval (k,l) (h:A->B) P
                                    (t1 (e:num))))`;
    `frag_support (d:(B->bool)frag) UNION
     frag_support (df:(B->bool)frag)`] FRAG_WEIGHT_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNION] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "dr" o SYM) THEN
  MP_TAC(ISPECL
   [`d:(B->bool)frag`; `(adom:num->(B->bool)->bool) e`;
    `frag_support (d:(B->bool)frag) UNION
     frag_support (df:(B->bool)frag)`] FRAG_MASS_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNION] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `nd = isum {P:B->bool | P IN frag_support d /\ P IN adom (e:num)}
              (dest_frag d)` THEN
  DISCH_THEN(LABEL_TAC "di" o SYM) THEN
  SUBGOAL_THEN
   `isum ps (\P:B->bool. dest_frag (d:(B->bool)frag) P +
                         curve_ord l P (f:B)) = nd + oa + ob`
  (LABEL_TAC "ei") THENL
   [REWRITE_TAC[MATCH_MP ISUM_ADD (ASSUME `FINITE (ps:(B->bool)->bool)`);
                ETA_AX] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum ps (\P:B->bool.
              real_of_int(dest_frag (d:(B->bool)frag) P +
                          curve_ord l P (f:B)) *
              log((abv:A->real)(curve_eval (k,l) (h:A->B) P (t1 (e:num))))) =
    ((log(abv c1) - log(abv c2)) + lam) +
    real_of_int(ob + b) * log(abv((q:num->A) e))`
  (LABEL_TAC "er") THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `sum ps (\P:B->bool.
                real_of_int(dest_frag (d:(B->bool)frag) P) *
                log((abv:A->real)(curve_eval (k,l) (h:A->B) P
                                    (t1 (e:num))))) +
      sum ps (\P:B->bool.
                real_of_int(curve_ord l P (f:B)) *
                log((abv:A->real)(curve_eval (k,l) (h:A->B) P
                                    (t1 (e:num)))))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM(MATCH_MP SUM_ADD
        (ASSUME `FINITE (ps:(B->bool)->bool)`))] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[int_add_th] THEN REAL_ARITH_ALPHA_TAC;
      ASM_REWRITE_TAC[int_add_th] THEN REAL_ARITH_ALPHA_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool.
        P IN ps
        ==> &0 <= dest_frag (d:(B->bool)frag) P + curve_ord l P (f:B) /\
            log((abv:A->real)(q (e:num))) <
            log(abv(curve_eval (k,l) (h:A->B) P (t1 e))) /\
            log(abv(curve_eval (k,l) h P (t1 e))) < &0`
  (LABEL_TAC "band") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(P:B->bool) IN adom (e:num)` ASSUME_TAC THENL
     [UNDISCH_TAC `(ps:(B->bool)->bool) SUBSET adom (e:num)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "eff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `(adom:num->(B->bool)->bool) e`; `(t1:num->B) e`; `(q:num->A) e`;
      `P:B->bool`] CURVE_ANNULUS_PLACE_BAND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN
      MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ps:(B->bool)->bool`;
    `\P:B->bool. dest_frag (d:(B->bool)frag) P + curve_ord l P (f:B)`;
    `\P:B->bool. log((abv:A->real)(curve_eval (k,l) (h:A->B) P
                                    (t1 (e:num))))`;
    `log((abv:A->real)(q (e:num)))`] ISUM_WEIGHT_BAND) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1")
   (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b3"))) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "lp") THEN
    MATCH_MP_TAC(INT_ARITH `&0 < x ==> &1 <= x:int`) THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN MATCH_MP_TAC rl1 THEN
    EXISTS_TAC `log((abv:A->real)(q (e:num)))` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lp" MP_TAC THEN USE_THEN "b2" MP_TAC THEN REAL_ARITH_ALPHA_TAC;
    DISCH_THEN(LABEL_TAC "lp") THEN
    MATCH_MP_TAC(INT_ARITH `&0 < x ==> &1 <= x:int`) THEN
    REWRITE_TAC[int_lt; int_of_num_th] THEN MATCH_MP_TAC rl1 THEN
    EXISTS_TAC `log((abv:A->real)(q (e:num)))` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lp" MP_TAC THEN USE_THEN "b1" MP_TAC THEN
    REWRITE_TAC[int_add_th; int_sub_th] THEN REAL_ARITH_ALPHA_TAC;
    DISCH_THEN(LABEL_TAC "lz") THEN CONJ_TAC THENL
     [REWRITE_TAC[int_le; int_of_num_th] THEN MATCH_MP_TAC rl2 THEN
      EXISTS_TAC `log((abv:A->real)(q (e:num)))` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "lz" MP_TAC THEN USE_THEN "b2" MP_TAC THEN REAL_ARITH_ALPHA_TAC;
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "oz") THEN
    SUBGOAL_THEN
     `!P:B->bool. P IN ps
                  ==> dest_frag (d:(B->bool)frag) P + curve_ord l P (f:B) =
                      &0`
    (LABEL_TAC "ez") THENL
     [USE_THEN "b3" MATCH_MP_TAC THEN USE_THEN "lz" MP_TAC THEN
      USE_THEN "oz" (fun th -> REWRITE_TAC[th; int_of_num_th]) THEN
      REAL_ARITH_ALPHA_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "ei" MP_TAC THEN
      SUBGOAL_THEN
       `isum ps (\P:B->bool. dest_frag (d:(B->bool)frag) P +
                             curve_ord l P (f:B)) = &0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC ISUM_EQ_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "oz" MP_TAC THEN INT_ARITH_ALPHA_TAC;
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(P:B->bool) IN ps` THENL
       [USE_THEN "ez" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "off" (MP_TAC o C MATCH_MP (CONJ
         (ASSUME `(P:B->bool) IN adom (e:num)`)
         (ASSUME `~((P:B->bool) IN ps)`))) THEN
        DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
        INT_ARITH_ALPHA_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* THE KERNEL THEOREM, in its strong form. A divisor d of degree 0 whose     *)
(* logarithmic sums along the annuli are lam + b e * log abv(q e), with      *)
(* integers b e of sum - deg (red_2 d), differs from an admissible divisor   *)
(* d' by the divisor of a function f: d' = d + div f. Moreover f has         *)
(* scalings c1, c2 on the two charts with log abv c1 - log abv c2 = - lam,   *)
(* the residues have the orders b e - n_e(d) at xs e and - b e at xt e       *)
(* (n_e(d) the mass of d on the annulus e), and off the nodes the divisor    *)
(* of the residue on chart i is red_i d' - red_i d.                          *)
(*                                                                           *)
(* Proof. Put a e = n_e(d) - b e. General position for the twisted           *)
(* reductions gives places u1, u2 of the residue curve, genus l in all;      *)
(* lift them to a divisor ez on the charts; Riemann's inequality gives f     *)
(* with d + ez + div f effective. With Lam = log abv c1 - log abv c2 + lam   *)
(* the three cases of the annulus lemma: Lam > 0 puts the residue on chart   *)
(* 2 into L(u2 + R2 - [xt 0]) = 0, Lam < 0 puts the residue on chart 1 into  *)
(* L(u1 + R1 - sum [xs e]) = 0, and for Lam = 0 an annulus with be >= 1      *)
(* puts the residue on chart 2 into L(u2 + R2 - [xt e]) = 0. So Lam = 0,     *)
(* every be and al is 0, and d + div f has no place on an annulus.           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d b lam.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     (!e. e < m
          ==> sum {P | P IN frag_support d /\ P IN adom e}
                  (\P. real_of_int(dest_frag d P) *
                       log(abv(curve_eval (k,l) h P (t1 e)))) =
              lam + real_of_int(b e) * log(abv(q e))) /\
     isum {e | e < m} b =
     --(curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
          (curve_chart_reduction (dom2,pm2) d))
     ==> ?f c1 c2 d'.
           f IN ring_carrier l /\ ~(f = ring_0 l) /\
           c1 IN ring_carrier k /\ ~(c1 = ring_0 k) /\
           c2 IN ring_carrier k /\ ~(c2 = ring_0 k) /\
           ring_mul l (h c1) f IN w1 /\
           ~(r1(ring_mul l (h c1) f) = ring_0 fb) /\
           ring_mul l (h c2) f IN w2 /\
           ~(r2(ring_mul l (h c2) f) = ring_0 fb) /\
           log(abv c1) - log(abv c2) = --lam /\
           (!e. e < m
                ==> curve_ord fb (xs e) (r1(ring_mul l (h c1) f)) =
                    b e - isum {P | P IN frag_support d /\ P IN adom e}
                               (dest_frag d) /\
                    curve_ord fb (xt e) (r2(ring_mul l (h c2) f)) =
                    --(b e)) /\
           d' IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
           (!P. curve_place (k,l) h P
                ==> dest_frag d' P = dest_frag d P + curve_ord l P f) /\
           curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d' /\
           frag_sub d d' IN curve_principal_divisors (k,l) h /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN nodes1)
                ==> curve_ord fb y (r1(ring_mul l (h c1) f)) =
                    dest_frag (curve_chart_reduction (dom1,pm1) d') y -
                    dest_frag (curve_chart_reduction (dom1,pm1) d) y) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN nodes2)
                ==> curve_ord fb y (r2(ring_mul l (h c2) f)) =
                    dest_frag (curve_chart_reduction (dom2,pm2) d') y -
                    dest_frag (curve_chart_reduction (dom2,pm2) d) y)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dd dz t1 t2" THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths; el 4 ths])
  THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 1 ths; el 3 ths; el 4 ths; el 5 ths; el 6 ths; el 11 ths;
      el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th)))) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    ASSUME_TAC c1 THEN ASSUME_TAC c2 THEN
    MAP_EVERY (fun c ->
      ASSUME_TAC(el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c))))
     [c1; c2]) THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISCS) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  USE_THEN "cov" (fun th ->
    let th1,th2 = CONJ_PAIR
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ISUM_NODES th) in
    LABEL_TAC "in1" th1 THEN LABEL_TAC "in2" th2) THEN
  USE_THEN "cov" (MP_TAC o C MATCH_MP (ASSUME
   `(d:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`) o
    MATCH_MP CURVE_COVER_DEGREE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ds" o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `d:(B->bool)frag`;
    `\e:num. isum {P:B->bool | P IN frag_support d /\ P IN adom e}
                  (dest_frag d) - (b:num->int) e`;
    `b:num->int`] CURVE_COVER_KERNEL_POSITION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ISUM_SUB; FINITE_NUMSEG_LT] THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "ds" MP_TAC THEN USE_THEN "t2" MP_TAC THEN INT_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(C->bool)->bool`
   (X_CHOOSE_THEN `u2:(C->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "o1") (CONJUNCTS_THEN2 (LABEL_TAC "o2")
       (CONJUNCTS_THEN2 (LABEL_TAC "cu")
         (CONJUNCTS_THEN2 (LABEL_TAC "v1") (LABEL_TAC "v2"))))))))) THEN
  SUBGOAL_THEN
   `?lf1 lf2.
        (!y. y IN u1
             ==> (lf1:(C->bool)->(B->bool)) y IN dom1 /\
                 (pm1:(B->bool)->(C->bool)) (lf1 y) = y) /\
        (!y. y IN u2
             ==> (lf2:(C->bool)->(B->bool)) y IN dom2 /\
                 (pm2:(B->bool)->(C->bool)) (lf2 y) = y)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\y:C->bool. @P:B->bool.
          P IN dom1 /\ (pm1:(B->bool)->(C->bool)) P = y` THEN
    EXISTS_TAC
     `\y:C->bool. @P:B->bool.
          P IN dom2 /\ (pm2:(B->bool)->(C->bool)) P = y` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN
    DISCH_TAC THEN CONV_TAC SELECT_CONV THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `y:C->bool`]
       COMPONENT_CHART_DISCS_LIFT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "o1" (fun th -> REWRITE_TAC
         [MATCH_MP th (ASSUME `(y:C->bool) IN u1`)]);
        REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`; `y:C->bool`]
       COMPONENT_CHART_DISCS_LIFT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "o2" (fun th -> REWRITE_TAC
         [MATCH_MP th (ASSUME `(y:C->bool) IN u2`)]);
        REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `lf1:(C->bool)->(B->bool)`;
    `lf2:(C->bool)->(B->bool)`] CURVE_COVER_LIFT_DIVISOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ez:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gz")
     (CONJUNCTS_THEN2 (LABEL_TAC "z0") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "rz1")
         (CONJUNCTS_THEN2 (LABEL_TAC "rz2") (LABEL_TAC "dgz"))))))))) THEN
  SUBGOAL_THEN
   `frag_add d (ez:(B->bool)frag) IN
    group_carrier (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_add d (ez:(B->bool)frag)`]
   CURVE_RIEMANN_NONZERO_SECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[DEST_FRAG_ADD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eff")) THEN
  MP_TAC(SPEC `f:B` (REWRITE_RULE[curve_has_principal_divisors]
   (ASSUME `curve_has_principal_divisors (k,l) (h:A->B)`))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dfp") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w2:B->bool`; `r2:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `fz1 = ring_mul l ((h:A->B) c1) f` THEN
  ABBREV_TAC `fz2 = ring_mul l ((h:A->B) c2) f` THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> curve_ord l P (fz1:B) = curve_ord l P f) /\
    (!P. curve_place (k,l) (h:A->B) P
         ==> curve_ord l P (fz2:B) = curve_ord l P f)`
  (CONJUNCTS_THEN2 (LABEL_TAC "of1") (LABEL_TAC "of2")) THENL
   [MAP_EVERY EXPAND_TAC ["fz1"; "fz2"] THEN CONJ_TAC THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:B->C) fz1 IN ring_carrier fb /\ (r2:B->C) fz2 IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
       (ASSUME `regular_prolongation (k,l) (h:A->B) v
                  ((fb:C ring),s) (w1,r1)`))));
      MP_TAC(el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
       (ASSUME `regular_prolongation (k,l) (h:A->B) v
                  ((fb:C ring),s) (w2,r2)`))))] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         ~(y IN nodes1)
         ==> dest_frag (curve_chart_reduction
               ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) df) y =
             curve_ord fb y ((r1:B->C) fz1)) /\
    (!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         ~(y IN nodes2)
         ==> dest_frag (curve_chart_reduction
               ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) df) y =
             curve_ord fb y ((r2:B->C) fz2))`
  (CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `df:(B->bool)frag`; `fz1:B`; `y:C->bool`]
       COMPONENT_CHART_REDUCTION_ORD_RESIDUE);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `df:(B->bool)frag`; `fz2:B`; `y:C->bool`]
       COMPONENT_CHART_REDUCTION_ORD_RESIDUE)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     (curve_chart_reduction
       ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) df) =
    --(isum {e | e < m}
            (\e. curve_ord fb ((xs:num->C->bool) e) ((r1:B->C) fz1))) /\
    curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     (curve_chart_reduction
       ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) df) =
    --(isum {e | e < m}
            (\e. curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "g1") (LABEL_TAC "g2")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
        `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `df:(B->bool)frag`; `fz1:B`] COMPONENT_CHART_REDUCTION_DEGREE);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
        `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `df:(B->bool)frag`; `fz2:B`] COMPONENT_CHART_REDUCTION_DEGREE)] THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL
      [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
       ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "in1" (fun th1 -> USE_THEN "in2" (fun th2 ->
      REWRITE_TAC[th1; th2]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> (&0 < (log((abv:A->real) c1) - log(abv c2)) + lam
             ==> &1 <= curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2) +
                       (b:num->int) e) /\
            ((log(abv c1) - log(abv c2)) + lam < &0
             ==> &1 <= curve_ord fb ((xs:num->C->bool) e) ((r1:B->C) fz1) +
                       isum {P:B->bool | P IN frag_support d /\ P IN adom e}
                            (dest_frag d) - b e) /\
            ((log(abv c1) - log(abv c2)) + lam = &0
             ==> &0 <= curve_ord fb (xt e) (r2 fz2) + b e /\
                 (curve_ord fb (xt e) (r2 fz2) + b e = &0
                  ==> curve_ord fb (xs e) (r1 fz1) +
                      isum {P | P IN frag_support d /\ P IN adom e}
                           (dest_frag d) - b e = &0 /\
                      !P. P IN adom e
                          ==> dest_frag d P + curve_ord l P (f:B) = &0))`
  (LABEL_TAC "ann") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "t1" (ASSUME_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
    SUBGOAL_THEN
     `!P. P IN adom (e:num)
          ==> curve_place (k,l) (h:A->B) P /\
              dest_frag (ez:(B->bool)frag) P = &0`
    (LABEL_TAC "ap") THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "anp" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ
       (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "gan" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!P. P IN adom (e:num)
           ==> dest_frag (df:(B->bool)frag) P = curve_ord l P (f:B)) /\
      (!P. P IN adom (e:num)
           ==> &0 <= dest_frag (d:(B->bool)frag) P + curve_ord l P (f:B))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "ap" (STRIP_ASSUME_TAC o C MATCH_MP
       (ASSUME `(P:B->bool) IN adom (e:num)`)) THENL
       [USE_THEN "dfp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "eff" (MP_TAC o C MATCH_MP
         (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_ALPHA_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`; `e:num`; `f:B`; `c1:A`; `c2:A`;
      `d:(B->bool)frag`; `df:(B->bool)frag`; `(b:num->int) e`; `lam:real`]
     CURVE_COVER_KERNEL_ANNULUS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `de = frag_add df (frag_add d (ez:(B->bool)frag))` THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P ==> &0 <= dest_frag (de:(B->bool)frag) P`
  (LABEL_TAC "de0") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "de" THEN
    REWRITE_TAC[DEST_FRAG_ADD] THEN
    USE_THEN "dfp" (SUBST1_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    USE_THEN "eff" (ACCEPT_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         ~(y IN nodes1)
         ==> &0 <= curve_ord fb y ((r1:B->C) fz1) +
                   dest_frag (curve_chart_reduction
                     ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) d)
                     y +
                   (if y IN u1 then &1 else &0)) /\
    (!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         ~(y IN nodes2)
         ==> &0 <= curve_ord fb y ((r2:B->C) fz2) +
                   dest_frag (curve_chart_reduction
                     ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) d)
                     y +
                   (if y IN u2 then &1 else &0))`
  (CONJUNCTS_THEN2 (LABEL_TAC "q1") (LABEL_TAC "q2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THENL
     [MP_TAC(ISPECL
       [`dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`] CURVE_CHART_REDUCTION_NONNEG) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
        USE_THEN "de0" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN EXPAND_TAC "de" THEN
      REWRITE_TAC[CURVE_CHART_REDUCTION_ADD; DEST_FRAG_ADD] THEN
      USE_THEN "a1" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `curve_place
                 (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                 (y:C->bool)`)
       (ASSUME `~((y:C->bool) IN nodes1)`))]) THEN
      USE_THEN "rz1" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MATCH_MP DEST_FRAG_ITERATE_FRAG_OF
       (ASSUME `FINITE (u1:(C->bool)->bool)`)];
      MP_TAC(ISPECL
       [`dom2:(B->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
        `de:(B->bool)frag`] CURVE_CHART_REDUCTION_NONNEG) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
        USE_THEN "de0" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN EXPAND_TAC "de" THEN
      REWRITE_TAC[CURVE_CHART_REDUCTION_ADD; DEST_FRAG_ADD] THEN
      USE_THEN "a2" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `curve_place
                 (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                 (y:C->bool)`)
       (ASSUME `~((y:C->bool) IN nodes2)`))]) THEN
      USE_THEN "rz2" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[MATCH_MP DEST_FRAG_ITERATE_FRAG_OF
       (ASSUME `FINITE (u2:(C->bool)->bool)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(log((abv:A->real) c1) - log(abv c2)) + lam = &0`
  (LABEL_TAC "lz") THENL
   [MATCH_MP_TAC(REAL_ARITH `~(&0 < x) /\ ~(x < &0) ==> x = &0`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `(!e. e < m
             ==> &0 <= curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2) +
                       (b:num->int) e) /\
        &1 <= curve_ord fb (xt 0) (r2 fz2) + b 0`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
          USE_THEN "ann" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o CONJUNCT1) THEN INT_ARITH_ALPHA_TAC;
          USE_THEN "ann" (MP_TAC o C MATCH_MP (ASSUME `0 < m`)) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
        ALL_TAC] THEN
      REMOVE_THEN "v2" (MP_TAC o SPECL [`(r2:B->C) fz2`; `0`]) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `!e. e < m
            ==> &1 <= curve_ord fb ((xs:num->C->bool) e) ((r1:B->C) fz1) +
                      isum {P:B->bool | P IN frag_support d /\ P IN adom e}
                           (dest_frag d) - (b:num->int) e`
      ASSUME_TAC THENL
       [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        USE_THEN "ann" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
        ALL_TAC] THEN
      REMOVE_THEN "v1" (MP_TAC o SPEC `(r1:B->C) fz1`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> &0 <= curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2) +
                  (b:num->int) e /\
            (curve_ord fb (xt e) (r2 fz2) + b e = &0
             ==> curve_ord fb ((xs:num->C->bool) e) ((r1:B->C) fz1) +
                 isum {P:B->bool | P IN frag_support d /\ P IN adom e}
                      (dest_frag d) - b e = &0 /\
                 !P. P IN adom e
                     ==> dest_frag d P + curve_ord l P (f:B) = &0)`
  (LABEL_TAC "az") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "ann" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "lz" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2) +
            (b:num->int) e = &0`
  (LABEL_TAC "bz") THENL
   [X_GEN_TAC `e0:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= x /\ ~(&1 <= x) ==> x = &0:int`) THEN
    CONJ_TAC THENL
     [USE_THEN "az" (ACCEPT_TAC o CONJUNCT1 o C MATCH_MP
       (ASSUME `(e0:num) < m`));
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!e. e < m
          ==> &0 <= curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2) +
                    (b:num->int) e`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "az" (ACCEPT_TAC o CONJUNCT1 o C MATCH_MP
       (ASSUME `(e:num) < m`));
      ALL_TAC] THEN
    REMOVE_THEN "v2" (MP_TAC o SPECL [`(r2:B->C) fz2`; `e0:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_ord fb ((xs:num->C->bool) e) ((r1:B->C) fz1) +
            isum {P:B->bool | P IN frag_support d /\ P IN adom e}
                 (dest_frag d) - (b:num->int) e = &0 /\
            !P. P IN adom e ==> dest_frag d P + curve_ord l P (f:B) = &0`
  (LABEL_TAC "cz") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "az" (MP_TAC o CONJUNCT2 o C MATCH_MP
     (ASSUME `(e:num) < m`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "bz" (ACCEPT_TAC o C MATCH_MP (ASSUME `(e:num) < m`));
    ALL_TAC] THEN
  REMOVE_THEN "v1" (K ALL_TAC) THEN REMOVE_THEN "v2" (K ALL_TAC) THEN
  SUBGOAL_THEN `log((abv:A->real) c1) - log(abv c2) = --lam`
  ASSUME_TAC THENL
   [USE_THEN "lz" MP_TAC THEN REAL_ARITH_ALPHA_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_ord fb ((xs:num->C->bool) e) ((r1:B->C) fz1) =
            (b:num->int) e -
            isum {P:B->bool | P IN frag_support d /\ P IN adom e}
                 (dest_frag d) /\
            curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2) = --(b e)`
  (LABEL_TAC "k12") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "cz" (MP_TAC o CONJUNCT1 o C MATCH_MP
     (ASSUME `(e:num) < m`)) THEN
    USE_THEN "bz" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
    INT_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_add d (df:(B->bool)frag) IN
    group_carrier (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> dest_frag (frag_add d (df:(B->bool)frag)) P =
            dest_frag d P + curve_ord l P (f:B)`
  (LABEL_TAC "k14") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_ADD] THEN AP_TERM_TAC THEN
    USE_THEN "dfp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> dest_frag (frag_add d (df:(B->bool)frag)) P = &0`
  (LABEL_TAC "k0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "anp" (STRIP_ASSUME_TAC o C MATCH_MP (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
    USE_THEN "k14" (SUBST1_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    USE_THEN "cz" (MP_TAC o CONJUNCT2 o C MATCH_MP
     (ASSUME `(e:num) < m`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor ((dom1:(B->bool)->bool),dom2)
      (frag_add d (df:(B->bool)frag))`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_cover_good_divisor; SUBSET; IN_UNION] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
     [MP_TAC(ASSUME
       `frag_add d (df:(B->bool)frag) IN
        group_carrier
         (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pl" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(P:B->bool) IN frag_support (frag_add d df)` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    USE_THEN "k0" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible v ((fb:C ring),(s:A->C))
      ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) (dom2,pm2)
      (frag_add d (df:(B->bool)frag))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[curve_cover_admissible; CURVE_CHART_REDUCTION_ADD;
                    CURVE_DIVISOR_DEGREE_ADD] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `isum {e | e < m}
             (\e. curve_ord fb ((xs:num->C->bool) e) ((r1:B->C) fz1)) =
        isum {e | e < m} (b:num->int) -
        isum {e | e < m}
             (\e. isum {P:B->bool | P IN frag_support d /\ P IN adom e}
                       (dest_frag d))`
      SUBST1_TAC THENL
       [SIMP_TAC[GSYM ISUM_SUB; FINITE_NUMSEG_LT] THEN
        MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        USE_THEN "k12" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(e:num) < m`)]);
        ALL_TAC] THEN
      USE_THEN "ds" MP_TAC THEN USE_THEN "t2" MP_TAC THEN INT_ARITH_ALPHA_TAC;
      SUBGOAL_THEN
       `isum {e | e < m}
             (\e. curve_ord fb ((xt:num->C->bool) e) ((r2:B->C) fz2)) =
        --(isum {e | e < m} (b:num->int))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM ISUM_NEG] THEN
        MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        USE_THEN "k12" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(e:num) < m`)]);
        ALL_TAC] THEN
      USE_THEN "t2" MP_TAC THEN INT_ARITH_ALPHA_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub d (frag_add d (df:(B->bool)frag)) IN
    curve_principal_divisors (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
    EXISTS_TAC `ring_inv l (f:B)` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `f:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "dfp" (SUBST1_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) w`)) THEN
    INT_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         ~(y IN nodes1)
         ==> curve_ord fb y ((r1:B->C) fz1) =
             dest_frag (curve_chart_reduction
               ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool)))
               (frag_add d df)) y -
             dest_frag (curve_chart_reduction (dom1,pm1) d) y) /\
    (!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
         ~(y IN nodes2)
         ==> curve_ord fb y ((r2:B->C) fz2) =
             dest_frag (curve_chart_reduction
               ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool)))
               (frag_add d df)) y -
             dest_frag (curve_chart_reduction (dom2,pm2) d) y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[CURVE_CHART_REDUCTION_ADD; DEST_FRAG_ADD] THENL
     [USE_THEN "a1" (SUBST1_TAC o C MATCH_MP (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool) /\ ~(y IN nodes1)`));
      USE_THEN "a2" (SUBST1_TAC o C MATCH_MP (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool) /\ ~(y IN nodes2)`))] THEN
    INT_ARITH_ALPHA_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`f:B`; `c1:A`; `c2:A`; `frag_add d (df:(B->bool)frag)`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel theorem in its weak forms: the divisor differs from an         *)
(* admissible divisor by a principal divisor; its class is good.             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_ADMISSIBLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d b lam.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     (!e. e < m
          ==> sum {P | P IN frag_support d /\ P IN adom e}
                  (\P. real_of_int(dest_frag d P) *
                       log(abv(curve_eval (k,l) h P (t1 e)))) =
              lam + real_of_int(b e) * log(abv(q e))) /\
     isum {e | e < m} b =
     --(curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
          (curve_chart_reduction (dom2,pm2) d))
     ==> ?d'. curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d' /\
              frag_sub d d' IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CURVE_COVER_KERNEL) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (X_CHOOSE_THEN `c1:A`
   (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `d':(B->bool)frag`
     STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `d':(B->bool)frag` THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_KERNEL_GOOD_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d b lam.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     (!e. e < m
          ==> sum {P | P IN frag_support d /\ P IN adom e}
                  (\P. real_of_int(dest_frag d P) *
                       log(abv(curve_eval (k,l) h P (t1 e)))) =
              lam + real_of_int(b e) * log(abv(q e))) /\
     isum {e | e < m} b =
     --(curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
          (curve_chart_reduction (dom2,pm2) d))
     ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(MATCH_MP CURVE_COVER_KERNEL_ADMISSIBLE th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `d':(B->bool)frag` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[curve_cover_good_class] THEN
  EXISTS_TAC `d':(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 3 ths]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
    `d':(B->bool)frag`] CURVE_PIC0_COSET_EQ_OF_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o
      MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_cover_admissible]) THEN
    SIMP_TAC[];
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* 4. THE CONVERSE, AND THE KERNEL STATEMENT ON CLASSES.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The divisor df of a function f with scalings c1, c2: on every annulus its *)
(* logarithmic sum is log abv c1 - log abv c2 + b log abv(q e) and its mass  *)
(* is a + b, with a, b the orders of the two residues at the ends; the       *)
(* degrees of its reductions are minus the sums of these orders (the two     *)
(* end sums and the mass law, in the form of the kernel theorem).            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PRINCIPAL_SLOPES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt f c1 c2 df.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     f IN ring_carrier l /\
     c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
     ring_mul l (h c1) f IN w1 /\
     ~(r1(ring_mul l (h c1) f) = ring_0 fb) /\
     ring_mul l (h c2) f IN w2 /\
     ~(r2(ring_mul l (h c2) f) = ring_0 fb) /\
     df IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     (!P. curve_place (k,l) h P ==> dest_frag df P = curve_ord l P f)
     ==> (!e. e < m
              ==> sum {P | P IN frag_support df /\ P IN adom e}
                      (\P. real_of_int(dest_frag df P) *
                           log(abv(curve_eval (k,l) h P (t1 e)))) =
                  (log(abv c1) - log(abv c2)) +
                  real_of_int(curve_ord fb (xt e)
                                (r2(ring_mul l (h c2) f))) *
                  log(abv(q e)) /\
                  isum {P | P IN frag_support df /\ P IN adom e}
                       (dest_frag df) =
                  curve_ord fb (xs e) (r1(ring_mul l (h c1) f)) +
                  curve_ord fb (xt e) (r2(ring_mul l (h c2) f))) /\
         curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
           (curve_chart_reduction (dom1,pm1) df) =
         --(isum {e | e < m}
                 (\e. curve_ord fb (xs e) (r1(ring_mul l (h c1) f)))) /\
         curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
           (curve_chart_reduction (dom2,pm2) df) =
         --(isum {e | e < m}
                 (\e. curve_ord fb (xt e) (r2(ring_mul l (h c2) f))))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov fc c1c c2c f1 n1 f2 n2 dfc dfp" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC
     [el 3 ths; el 4 ths; el 5 ths; el 6 ths; el 11 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    ASSUME_TAC c1 THEN ASSUME_TAC c2 THEN
    MAP_EVERY (fun c ->
      ASSUME_TAC(el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c))))
     [c1; c2]) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (fun th ->
    let th1,th2 = CONJ_PAIR
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ISUM_NODES th) in
    LABEL_TAC "in1" th1 THEN LABEL_TAC "in2" th2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`; `f:B`; `c1:A`]
    REGULAR_PROLONGATION_SCALED_NONZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w2:B->bool`; `r2:B->C`; `f:B`; `c2:A`]
    REGULAR_PROLONGATION_SCALED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `fz1 = ring_mul l ((h:A->B) c1) f` THEN
  ABBREV_TAC `fz2 = ring_mul l ((h:A->B) c2) f` THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P
         ==> curve_ord l P (fz1:B) = curve_ord l P f) /\
    (!P. curve_place (k,l) (h:A->B) P
         ==> curve_ord l P (fz2:B) = curve_ord l P f)`
  (CONJUNCTS_THEN2 (LABEL_TAC "of1") (LABEL_TAC "of2")) THENL
   [MAP_EVERY EXPAND_TAC ["fz1"; "fz2"] THEN CONJ_TAC THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    ABBREV_TAC
     `ps = {P:B->bool | P IN frag_support df /\ P IN adom (e:num)}` THEN
    SUBGOAL_THEN
     `FINITE (ps:(B->bool)->bool) /\ ps SUBSET adom (e:num) /\
      (!P. P IN ps
           ==> dest_frag (df:(B->bool)frag) P = curve_ord l P (f:B)) /\
      (!P. P IN adom e /\ ~(P IN ps) ==> curve_ord l P f = &0)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN REWRITE_TAC[FINITE_FRAG_SUPPORT];
        SIMP_TAC[];
        X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
        USE_THEN "dfp" MATCH_MP_TAC THEN
        USE_THEN "anp" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
          (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))]);
        X_GEN_TAC `P:B->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
        USE_THEN "anp" (fun th -> USE_THEN "dfp" (fun dth ->
          SUBST1_TAC(SYM(MATCH_MP dth (CONJUNCT1(MATCH_MP th (CONJ
            (ASSUME `(e:num) < m`)
            (ASSUME `(P:B->bool) IN adom (e:num)`)))))))) THEN
        REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "cov" (MP_TAC o
      SPECL [`e:num`; `f:B`; `c1:A`; `c2:A`; `ps:(B->bool)->bool`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_TWO_END_SUMS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bi") (LABEL_TAC "br")) THEN
    CONJ_TAC THENL
     [USE_THEN "br" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      USE_THEN "bi" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
      `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
      `df:(B->bool)frag`; `fz1:B`] COMPONENT_CHART_REDUCTION_DEGREE);
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
      `s:A->C`; `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
      `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
      `df:(B->bool)frag`; `fz2:B`] COMPONENT_CHART_REDUCTION_DEGREE)] THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "in1" (fun th1 -> USE_THEN "in2" (fun th2 ->
    REWRITE_TAC[th1; th2])));;

(* ------------------------------------------------------------------------- *)
(* A good divisor has no place on an annulus: its sums there are 0.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ADMISSIBLE_SLOPES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_good_divisor (dom1,dom2) d
     ==> !e. e < m
             ==> sum {P | P IN frag_support d /\ P IN adom e}
                     (\P. real_of_int(dest_frag d P) *
                          log(abv(curve_eval (k,l) h P (t1 e)))) = &0 /\
                 isum {P | P IN frag_support d /\ P IN adom e}
                      (dest_frag d) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{P:B->bool | P IN frag_support d /\ P IN adom (e:num)} = {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; frag_support] THEN
    X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[TAUT `~(~p /\ q) <=> q ==> p`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUM_CLAUSES; ISUM_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* THE KERNEL STATEMENT ON CLASSES: the class of a divisor d of degree 0 is  *)
(* good exactly when the logarithmic sums of d along the annuli are lam +    *)
(* b e * log abv(q e) with integers b e of sum - deg (red_2 d).              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_GOOD_CLASS_SLOPES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0
     ==> (curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d) <=>
          ?b lam.
            (!e. e < m
                 ==> sum {P | P IN frag_support d /\ P IN adom e}
                         (\P. real_of_int(dest_frag d P) *
                              log(abv(curve_eval (k,l) h P (t1 e)))) =
                     lam + real_of_int(b e) * log(abv(q e))) /\
            isum {e | e < m} b =
            --(curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
                 (curve_chart_reduction (dom2,pm2) d)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dd dz" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 ths; el 3 ths; el 5 ths; el 6 ths]) THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `b:num->int`
     (X_CHOOSE_THEN `lam:real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
      `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
      `xs:num->C->bool`; `xt:num->C->bool`; `d:(B->bool)frag`;
      `b:num->int`; `lam:real`] CURVE_COVER_KERNEL_GOOD_CLASS) THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[curve_cover_good_class] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "adm") (LABEL_TAC "ce"))) THEN
  USE_THEN "adm" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_admissible] th) in
    LABEL_TAC "gd" (el 0 ths) THEN LABEL_TAC "rd2" (el 2 ths)) THEN
  SUBGOAL_THEN
   `d' IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [USE_THEN "cov" (fun th -> MATCH_MP_TAC
     (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `d:(B->bool)frag`; `d':(B->bool)frag`] RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM;
              FRAG_MODULE
               `frag_add x (frag_neg y):(B->bool)frag = frag_sub x y`] THEN
  ABBREV_TAC `p = frag_sub d (d':(B->bool)frag)` THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `fx:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pp")))))
   ASSUME_TAC) THEN
  SUBGOAL_THEN `d = frag_add p (d':(B->bool)frag)` (LABEL_TAC "deq") THENL
   [EXPAND_TAC "p" THEN CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`; `fx:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w2:B->bool`; `r2:B->C`; `fx:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `fx:B`; `c1:A`; `c2:A`;
    `p:(B->bool)frag`] CURVE_COVER_PRINCIPAL_SLOPES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ps1")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "pd2"))) THEN
  USE_THEN "cov" (fun th -> USE_THEN "gd" (fun gth ->
    LABEL_TAC "as1"
     (MATCH_MP CURVE_COVER_ADMISSIBLE_SLOPES (CONJ th gth)))) THEN
  MAP_EVERY EXISTS_TAC
   [`\e:num. curve_ord fb ((xt:num->C->bool) e)
               ((r2:B->C)(ring_mul l (h(c2:A)) fx))`;
    `log((abv:A->real) c1) - log(abv c2)`] THEN
  REWRITE_TAC[] THEN USE_THEN "deq" SUBST1_TAC THEN
  REWRITE_TAC[FRAG_WEIGHT_ADD; CURVE_CHART_REDUCTION_ADD;
              CURVE_DIVISOR_DEGREE_ADD] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "ps1" (fun th -> REWRITE_TAC
     [CONJUNCT1(MATCH_MP th (ASSUME `(e:num) < m`))]) THEN
    USE_THEN "as1" (fun th -> REWRITE_TAC
     [CONJUNCT1(MATCH_MP th (ASSUME `(e:num) < m`))]) THEN
    REAL_ARITH_ALPHA_TAC;
    USE_THEN "pd2" SUBST1_TAC THEN USE_THEN "rd2" SUBST1_TAC THEN
    INT_ARITH_ALPHA_TAC]);;

(* ========================================================================= *)
(* 5. COROLLARIES OF THE KERNEL THEOREM.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A map u of the places that carries each chart domain and each annulus     *)
(* into itself and keeps the absolute value of the parameter on the annuli:  *)
(* for EVERY divisor d the class of u d - d is good. No hypothesis on the    *)
(* value group is needed: u d - d has the logarithmic sums 0 and the same    *)
(* mass on chart 2 as 0.                                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KERNEL_DEPTH_MAP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt u.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!P. P IN dom1 ==> u P IN dom1) /\
     (!P. P IN dom2 ==> u P IN dom2) /\
     (!e P. e < m /\ P IN adom e
            ==> u P IN adom e /\
                abv(curve_eval (k,l) h (u P) (t1 e)) =
                abv(curve_eval (k,l) h P (t1 e)))
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P})
             ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                   (dom2,pm2)
                   (right_coset
                     (free_abelian_group {w | curve_place (k,l) h w})
                     (curve_principal_divisors (k,l) h INTER
                      {c | curve_divisor_degree (k,l) h c = &0})
                     (frag_sub (frag_extend (frag_of o u) d) d))`,
  let u_parts = prove
   (`!(dom1:(B->bool)->bool) dom2 (adom:num->(B->bool)->bool) m
      (u:(B->bool)->(B->bool)) P.
        (P IN dom1 /\ ~(P IN dom2) /\ (!e. e < m ==> ~(P IN adom e)) \/
         P IN dom2 /\ ~(P IN dom1) /\ (!e. e < m ==> ~(P IN adom e)) \/
         ~(P IN dom1) /\ ~(P IN dom2) /\
         (?e. e < m /\ P IN adom e /\
              !e'. e' < m /\ P IN adom e' ==> e' = e)) /\
        (u P IN dom1 /\ ~(u P IN dom2) /\
         (!e. e < m ==> ~(u P IN adom e)) \/
         u P IN dom2 /\ ~(u P IN dom1) /\
         (!e. e < m ==> ~(u P IN adom e)) \/
         ~(u P IN dom1) /\ ~(u P IN dom2) /\
         (?e. e < m /\ u P IN adom e /\
              !e'. e' < m /\ u P IN adom e' ==> e' = e)) /\
        (P IN dom1 ==> u P IN dom1) /\ (P IN dom2 ==> u P IN dom2) /\
        (!e. e < m /\ P IN adom e ==> u P IN adom e)
        ==> (u P IN dom2 <=> P IN dom2) /\ (u P IN dom1 <=> P IN dom1) /\
            (!e. e < m ==> (u P IN adom e <=> P IN adom e))`,
    REPEAT GEN_TAC THEN SMT_TAC[]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov u1 u2 ua" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 4 ths; el 12 ths]) THEN
  USE_THEN "cov" (fun th ->
    let c2 = CONJUNCT2(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) in
    LABEL_TAC "pp2" (el 4 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2)))) THEN
  USE_THEN "cov" (fun th ->
    let d1,d2 = CONJ_PAIR
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISJOINT th) in
    LABEL_TAC "dj1" d1 THEN LABEL_TAC "dj2" d2) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "pl" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_PLACES) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_place (k,l) h ((u:(B->bool)->(B->bool)) P)`
  (LABEL_TAC "u0") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "pl" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    STRIP_TAC THENL
     [USE_THEN "u1" (fun uth -> USE_THEN "dj1" (fun th -> REWRITE_TAC
       [MATCH_MP th (MATCH_MP uth (ASSUME `(P:B->bool) IN dom1`))]));
      USE_THEN "u2" (fun uth -> USE_THEN "dj2" (fun th -> REWRITE_TAC
       [MATCH_MP th (MATCH_MP uth (ASSUME `(P:B->bool) IN dom2`))]));
      USE_THEN "ua" (fun uth -> USE_THEN "anp" (fun th -> REWRITE_TAC
       [MATCH_MP th (CONJ (ASSUME `(e:num) < m`)
         (CONJUNCT1(MATCH_MP uth (CONJ (ASSUME `(e:num) < m`)
           (ASSUME `(P:B->bool) IN adom (e:num)`)))))]))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> ((u:(B->bool)->(B->bool)) P IN dom2 <=> P IN dom2) /\
            (u P IN dom1 <=> P IN dom1) /\
            (!e. e < m ==> (u P IN adom e <=> P IN adom e))`
  (LABEL_TAC "uu") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN MATCH_MP_TAC u_parts THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pl" (ACCEPT_TAC o C MATCH_MP
       (ASSUME `curve_place (k,l) (h:A->B) P`));
      USE_THEN "u0" (fun uth -> USE_THEN "pl" (fun th -> ACCEPT_TAC
       (MATCH_MP th (MATCH_MP uth
         (ASSUME `curve_place (k,l) (h:A->B) P`)))));
      USE_THEN "u1" (ACCEPT_TAC o SPEC `P:B->bool`);
      USE_THEN "u2" (ACCEPT_TAC o SPEC `P:B->bool`);
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      USE_THEN "ua" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(e:num) < m /\ (P:B->bool) IN adom e`)])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN frag_support (d:(B->bool)frag)
        ==> curve_place (k,l) (h:A->B) P`
  (LABEL_TAC "dsup") THENL
   [MP_TAC(ASSUME
     `(d:(B->bool)frag) IN
      group_carrier
       (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `ud = frag_extend (frag_of o (u:(B->bool)->(B->bool)))
                     (d:(B->bool)frag)` THEN
  SUBGOAL_THEN
   `ud IN group_carrier
           (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h ud = curve_divisor_degree (k,l) h d`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ud" THEN CONJ_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `IMAGE (u:(B->bool)->(B->bool)) (frag_support (d:(B->bool)frag))` THEN
      REWRITE_TAC[FRAG_SUPPORT_EXTEND_OF_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "u0" MATCH_MP_TAC THEN USE_THEN "dsup" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CURVE_DIVISOR_DEGREE_LIFT THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "u0" (ASSUME_TAC o C MATCH_MP
       (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> sum {P | P IN frag_support (ud:(B->bool)frag) /\ P IN adom e}
                (\P. real_of_int(dest_frag ud P) *
                     log((abv:A->real)(curve_eval (k,l) (h:A->B) P (t1 e)))) =
            sum {P | P IN frag_support (d:(B->bool)frag) /\ P IN adom e}
                (\P. real_of_int(dest_frag d P) *
                     log(abv(curve_eval (k,l) h P (t1 e))))`
  (LABEL_TAC "we") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN EXPAND_TAC "ud" THEN
    REWRITE_TAC[FRAG_WEIGHT_EXTEND] THEN
    MATCH_MP_TAC(MESON[]
     `!(s:(B->bool)->bool) t (f:(B->bool)->real) gw.
          s = t /\ sum t f = sum t gw ==> sum s f = sum t gw`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN
      ASM_CASES_TAC `(P:B->bool) IN frag_support d` THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "dsup" (ASSUME_TAC o C MATCH_MP
       (ASSUME `(P:B->bool) IN frag_support d`)) THEN
      USE_THEN "uu" (fun th -> MATCH_MP_TAC(el 2 (CONJUNCTS(MATCH_MP th
       (ASSUME `curve_place (k,l) (h:A->B) P`))))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ua" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:(B->bool)frag.
        frag_support c SUBSET {P | curve_place (k,l) (h:A->B) P}
        ==> curve_divisor_degree
              (subfield_generated fb (IMAGE (s:A->C) v),fb) I
              (curve_chart_reduction
                ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool)))
                (frag_extend (frag_of o (u:(B->bool)->(B->bool))) c)) =
            curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
              (curve_chart_reduction (dom2,pm2) c)`
  (LABEL_TAC "r2") THENL
   [MATCH_MP_TAC FRAG_INDUCTION THEN
    REWRITE_TAC[FRAG_EXTEND_0; FRAG_EXTEND_OF; FRAG_EXTEND_SUB; o_THM;
                CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_OF;
                CURVE_DIVISOR_DEGREE_SUB; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "uu" (fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
     (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF] THEN
    USE_THEN "u0" (ASSUME_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    USE_THEN "pp2" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
      ASSUME_TAC(MATCH_MP th (ASSUME
       `curve_place (k,l) (h:A->B) ((u:(B->bool)->(B->bool)) P)`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (curve_chart_reduction
        ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool)))
        (ud:(B->bool)frag)) =
    curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
      (curve_chart_reduction (dom2,pm2) (d:(B->bool)frag))`
  ASSUME_TAC THENL
   [EXPAND_TAC "ud" THEN USE_THEN "r2" MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN USE_THEN "dsup" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `frag_sub ud (d:(B->bool)frag)`; `\e:num. (&0:int)`; `&0:real`]
   CURVE_COVER_KERNEL_GOOD_CLASS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_CHART_REDUCTION_SUB;
                  FRAG_WEIGHT_SUB; ISUM_0; INT_SUB_REFL; INT_NEG_0] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "we" (fun th -> REWRITE_TAC[MATCH_MP th
   (ASSUME `(e:num) < m`)]) THEN
  REWRITE_TAC[int_of_num_th] THEN REAL_ARITH_ALPHA_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_ker_saved_interface;;
type_invention_error := mg_cover_ker_saved_tie;;
