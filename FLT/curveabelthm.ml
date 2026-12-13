(* ========================================================================= *)
(* The converse direction of the Abel-Jacobi theorem on compact complex      *)
(* algebraic curves: a divisor of degree 0 whose Abel-Jacobi image lies in   *)
(* the period lattice is principal.                                          *)
(*                                                                           *)
(* Main theorem:                                                             *)
(*   CURVE_DIVISOR_PRINCIPAL_OF_ABEL_JACOBI_DIV_LATTICE                      *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 25 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The converse of Abel's theorem (CURVE_DIVISOR_PRINCIPAL_OF_ABEL_JACOBI_   *)
(* DIV_LATTICE), the discreteness of the period lattice with its real span,  *)
(* the isomorphism of the group of divisor classes of degree 0 with C^g      *)
(* modulo the lattice and the finite spanning set of the lattice are         *)
(* derived below from the inverse of the Abel-Jacobi map, that is, from      *)
(* CURVE_ABEL_JACOBI_DIV_LATTICE_IMP_PRINCIPAL, CURVE_PERIOD_LATTICE_        *)
(* DISCRETE, CURVE_PERIOD_LATTICE_REAL_BASIS and CURVE_PIC0_ISOMORPHIC_      *)
(* PERIOD_LATTICE_QUOTIENT of FLT/curveabelperiods.ml. Their proofs by the   *)
(* path integrals along the loops of a dissection of the curve into cells    *)
(* (CURVE_LOOPS_PATH_INTEGRAL_RECIPROCITY of FLT/curvecellperiods.ml) are    *)
(* kept, under the names that end in _BY_DISSECTION, in the file             *)
(* FLT/curveabeldissect.ml.                                                  *)
(* ------------------------------------------------------------------------- *)

needs "FLT/curvecomplex.ml";;
needs "FLT/curvebcreduction.ml";;
needs "Multivariate/complex_field.ml";;
needs "100/green.ml";;
needs "FLT/curvepathintegral.ml";;
needs "FLT/curveperiods.ml";;
needs "FLT/curvecfdescent.ml";;
needs "FLT/curvebctorsiongen.ml";;
needs "FLT/curvemaps.ml";;
needs "FLT/curvebcdivisible.ml";;
needs "FLT/curveabelperiods.ml";;

(* ------------------------------------------------------------------------- *)
(* Divisors of degree 0 with Abel-Jacobi image in the period lattice are     *)
(* principal.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PRINCIPAL_OF_ABEL_JACOBI_DIV_LATTICE =
  prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
     (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_has_canonical_divisor (complex_ring,l) h /\
          curve_complex_charts l h (tp,src,cmap,cinv) /\
          complex_manifold (tp,src,cmap,cinv) /\
          compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
          curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
          (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
          module_basis complex_ring
           (submodule_generated complex_ring
             (FST(kahler_module (complex_ring,l) h),
              \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
             {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               om = SND(kahler_module (complex_ring,l) h) f
                                     (kahler_d (complex_ring,l) h
                                       (curve_uniformizer l w))})
           (IMAGE b {i | i < n}) /\
          curve_place (complex_ring,l) h p0 /\
          d IN group_carrier
                (free_abelian_group {w | curve_place (complex_ring,l) h w}) /\
          curve_divisor_degree (complex_ring,l) h d = &0 /\
          curve_abel_jacobi_div l h (tp,src,cmap,cinv) n b p0 d IN
          curve_period_lattice l h (tp,src,cmap,cinv) n b
          ==> d IN curve_principal_divisors (complex_ring,l) h`,
    MATCH_ACCEPT_TAC CURVE_ABEL_JACOBI_DIV_LATTICE_IMP_PRINCIPAL);;

(* ------------------------------------------------------------------------- *)
(* Discrete subgroups of C^n (the product group of n copies of the additive  *)
(* group of the complex numbers) and integer bases. A subgroup with no       *)
(* element other than 0 whose coordinates all have norm below some r0 > 0    *)
(* has the discrete topology as a subspace of the product. A set that        *)
(* consists of the integer combinations of m vectors that are independent    *)
(* over the reals is a subgroup, free abelian on m generators, and it is     *)
(* generated by m elements.                                                  *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_PRODUCT_INTEGER_BASIS_FREE = prove
 (`!(n:num) (m:num) (lb:num->num->complex) (L:(num->complex)->bool).
        (!r:num->real.
            (!i. i < n
                 ==> vsum {k | k < m} (\k. Cx(r k) * lb k i) = Cx(&0))
            ==> !k. k < m ==> r k = &0) /\
        (!u. u IN L <=>
             ?c:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < m}
                            (\k. Cx(real_of_int(c k)) * lb k i)))
        ==> L subgroup_of
            product_group {i | i < n} (\i. ring_additive_group complex_ring) /\
            subgroup_generated
             (product_group {i | i < n} (\i. ring_additive_group complex_ring))
             L isomorphic_group free_abelian_group {k | k < m} /\
            ?s. FINITE s /\ CARD s <= m /\
                s SUBSET
                group_carrier
                 (product_group {i | i < n}
                   (\i. ring_additive_group complex_ring)) /\
                group_carrier
                 (subgroup_generated
                   (product_group {i | i < n}
                     (\i. ring_additive_group complex_ring)) s) = L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "zs")) THEN
  ABBREV_TAC
   `f = \x:num frag. RESTRICTION {i:num | i < n}
          (\i. vsum {k:num | k < m}
                (\k. Cx(real_of_int(dest_frag x k)) *
                     (lb:num->num->complex) k i))` THEN
  ABBREV_TAC `G = product_group {i:num | i < n}
                   (\i. ring_additive_group complex_ring)` THEN
  SUBGOAL_THEN
   `!s. group_homomorphism (free_abelian_group s,G)
          (f:num frag->num->complex)`
   (LABEL_TAC "hom") THENL
   [GEN_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[group_homomorphism; FREE_ABELIAN_GROUP; PRODUCT_GROUP;
      RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    REWRITE_TAC[DEST_FRAG_0; DEST_FRAG_NEG; DEST_FRAG_ADD;
      int_add_th; int_neg_th; int_of_num_th; CX_NEG; CX_ADD] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; VSUM_0] THEN
    SIMP_TAC[GSYM VSUM_NEG; GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[COMPLEX_VEC_0; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN SIMPLE_COMPLEX_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:num frag->num->complex)
          (group_carrier(free_abelian_group {k:num | k < m})) = L`
   (LABEL_TAC "img") THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `u:num->complex` THEN
    USE_THEN "zs" (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:num frag` (SUBST1_TAC o CONJUNCT1)) THEN
      EXISTS_TAC `dest_frag (x:num frag)` THEN REFL_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
    EXISTS_TAC `mk_frag (\k. if k < m then (c:num->int) k else &0)` THEN
    SUBGOAL_THEN
     `dest_frag(mk_frag (\k. if k < m then (c:num->int) k else &0)) =
      (\k. if k < m then c k else &0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{k:num | k < m}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[frag_support; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "zs" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(free_abelian_group {k:num | k < m}) /\
          y IN group_carrier(free_abelian_group {k:num | k < m}) /\
          (f:num frag->num->complex) x = f y
          ==> x = y`
   (LABEL_TAC "inj") THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; frag_support; SUBSET] THEN
    MAP_EVERY X_GEN_TAC [`x:num frag`; `y:num frag`] THEN
    EXPAND_TAC "f" THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sx")
     (CONJUNCTS_THEN2 (LABEL_TAC "sy") (LABEL_TAC "fe"))) THEN
    REMOVE_THEN "ind" (MP_TAC o SPEC
     `\k. real_of_int(dest_frag (x:num frag) k) -
          real_of_int(dest_frag (y:num frag) k)`) THEN
    REWRITE_TAC[REAL_SUB_0; GSYM int_eq] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REMOVE_THEN "fe" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
       (COMPLEX_RING `a:complex = b ==> a - b = Cx(&0)`)) THEN
      SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC(MESON[] `a:complex = b ==> a = c ==> b = c`) THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[CX_SUB] THEN
      SIMPLE_COMPLEX_ARITH_TAC;
      DISCH_THEN(LABEL_TAC "eq")] THEN
    REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
    ASM_CASES_TAC `k:num < m` THENL
     [USE_THEN "eq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REMOVE_THEN "sx" (MP_TAC o SPEC `k:num`) THEN
      REMOVE_THEN "sy" (MP_TAC o SPEC `k:num`) THEN
      UNDISCH_TAC `~(k:num < m)` THEN MESON_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "ind" (K ALL_TAC) THEN
  SUBGOAL_THEN `(L:(num->complex)->bool) subgroup_of G` (LABEL_TAC "sg")
  THENL
   [USE_THEN "img" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `free_abelian_group {k:num | k < m}` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "sg" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[isomorphic_group] THEN
    EXISTS_TAC `f:num frag->num->complex` THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    USE_THEN "sg" (fun th -> REWRITE_TAC
     [MATCH_MP GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ th;
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    USE_THEN "hom" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "img" (fun th -> REWRITE_TAC[th; SUBSET_REFL]) THEN
    USE_THEN "inj" ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  EXISTS_TAC `IMAGE (\k:num. (f:num frag->num->complex) (frag_of k))
                    {k | k < m}` THEN
  SUBGOAL_THEN
   `IMAGE (\k:num. (f:num frag->num->complex) (frag_of k)) {k | k < m}
    SUBSET L`
   (LABEL_TAC "sL") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "img" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `L SUBSET group_carrier(G:(num->complex)group)`
   (LABEL_TAC "LG") THENL
   [USE_THEN "sg" (fun th -> MESON_TAC[th; subgroup_of]); ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\k:num. (f:num frag->num->complex) (frag_of k)) {k | k < m}
    SUBSET group_carrier(G:(num->complex)group)`
   (LABEL_TAC "sG") THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `L:(num->complex)->bool` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD {k:num | k < m}` THEN
    SIMP_TAC[CARD_IMAGE_LE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL];
    USE_THEN "sG" ACCEPT_TAC;
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]] THEN
  USE_THEN "img" (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  USE_THEN "hom" (MP_TAC o SPEC `(:num)`) THEN
  REWRITE_TAC[group_homomorphism; FREE_ABELIAN_GROUP; IN_ELIM_THM;
              SUBSET_UNIV] THEN
  STRIP_TAC THEN MATCH_MP_TAC FRAG_INDUCTION THEN
  MP_TAC(ISPECL [`G:(num->complex)group`;
    `IMAGE (\k:num. (f:num frag->num->complex) (frag_of k)) {k | k < m}`]
    SUBGROUP_SUBGROUP_GENERATED) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    CONJ_TAC THENL [USE_THEN "sG" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `k:num` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c1:num frag`; `c2:num frag`] THEN STRIP_TAC THEN
    SUBST1_TAC(FRAG_MODULE
     `frag_sub (c1:num frag) c2 = frag_add c1 (frag_neg c2)`) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helpers shared by the period lattice and Pic^0 theorems.                  *)
(* ------------------------------------------------------------------------- *)

(* The members of a module basis of the regular differentials are            *)
(* regular differentials, locally of the form f dz.                          *)
let CURVE_REGULAR_DIFFERENTIALS_BASIS_ELEMENTS =
  let an299_basis_in = prove
       (`!(r:A ring) (M:B group#(A->B->B)) (s:B->bool) (b:B->bool).
           module_basis r (submodule_generated r M s) b
           ==> module r M ==> submodule r M s ==> b SUBSET s`,
        REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
        SUBGOAL_THEN `group_carrier(FST(submodule_generated r (M:B
          group#(A->B->B))
          s)) = s`
         (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THENL
         [ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_SPAN_EQ_SELF];
           ALL_TAC]
           THEN
        MATCH_MP_TAC MODULE_BASIS_SUBSET THEN EXISTS_TAC `r:A ring` THEN
        EXISTS_TAC `SND(submodule_generated r (M:B group#(A->B->B)) s)` THEN
        ASM_REWRITE_TAC[PAIR]) in
  prove
     (`!(l:B ring) (h:complex->B) (x:B) (n:num) (b:num->(B->B)->bool).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          module_basis complex_ring
           (submodule_generated complex_ring
             (FST(kahler_module (complex_ring,l) h),
              \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
             {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               om = SND(kahler_module (complex_ring,l) h) f
                                     (kahler_d (complex_ring,l) h
                                       (curve_uniformizer l w))})
           (IMAGE b {i | i < n})
          ==> (!i. i < n
                   ==> b i IN
                       group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                       (!q. curve_place (complex_ring,l) h q
                            ==> &0 <= curve_ord l q
                                       (curve_kahler_coeff (complex_ring,l) h
                                         (curve_uniformizer l q) (b i)))) /\
              (!i w. i < n /\ curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             b i = SND(kahler_module (complex_ring,l) h) f
                                     (kahler_d (complex_ring,l) h
                                       (curve_uniformizer l w)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `perfect_field complex_ring` ASSUME_TAC THENL
       [SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING] THEN
        ASM_SMT_TAC[field_extension];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP an299_basis_in) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC KAHLER_MODULE_RESTRICT_SCALARS THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC CURVE_REGULAR_DIFFS_SUBMODULE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
        CURVE_REGULAR_DIFF_AT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
        ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
        DISCH_TAC] THEN
      ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pic^0 of a compact Riemann surface is C^g modulo the period lattice.      *)
(* ------------------------------------------------------------------------- *)

(* Hyps as CURVE_PERIOD_LATTICE_DISCRETE_REAL_SPAN without the basis b.    *)
let CURVE_PIC0_ISOMORPHIC_PERIOD_QUOTIENT =
  let an309_fbas = prove
   (`!r (M:B group#(A->B->B)) n.
          field r /\ module r M /\ finitely_generated_module r M /\
          module_dimension r M = n
          ==> ?b. (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
                  module_basis r M (IMAGE b {i | i < n})`,
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `n:num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
      MODULE_DIMENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:B->bool`; `n:num`] HAS_SIZE_INDEX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:num->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f:num->B` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];
      SUBGOAL_THEN `IMAGE (f:num->B) {i:num | i < n} = c`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]]) in
  let an309_basis = prove
   (`!(l:B ring) (h:complex->B) (x:B).
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_has_canonical_divisor (complex_ring,l) h
          ==> ?b. (!i j. i < curve_genus (complex_ring,l) h /\
                         j < curve_genus (complex_ring,l) h /\ b i = b j
                         ==> i = j) /\
                  module_basis complex_ring
                   (submodule_generated complex_ring
                     (FST(kahler_module (complex_ring,l) h),
                      \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
                     {om | om IN group_carrier(FST(kahler_module
                                                    (complex_ring,l) h)) /\
                           !w. curve_place (complex_ring,l) h w
                               ==> ?f. f IN w /\
                                       om = SND(kahler_module (complex_ring,l)
                                         h)
                                             f (kahler_d (complex_ring,l) h
                                                 (curve_uniformizer l w))})
                   (IMAGE b {i | i < curve_genus (complex_ring,l) h})`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `finitely_generated_extension (complex_ring,l) (h:complex->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
        TRANSCENDENTAL_OVER_IN_CARRIER);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
      CURVE_REGULAR_DIFFERENTIALS_DIMENSION) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
    MATCH_MP_TAC an309_fbas THEN ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC KAHLER_MODULE_RESTRICT_SCALARS THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv.
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv)
        ==> ?L. L subgroup_of
                 (product_group {i | i < curve_genus (complex_ring,l) h}
                     (\i. ring_additive_group complex_ring)) /\
                subgroup_generated
                 (product_group {i | i < curve_genus (complex_ring,l) h}
                     (\i. ring_additive_group complex_ring)) L
                isomorphic_group
                free_abelian_group
                 {i | i < 2 * curve_genus (complex_ring,l) h} /\
                curve_pic0 (complex_ring,l) h isomorphic_group
                quotient_group
                 (product_group {i | i < curve_genus (complex_ring,l) h}
                     (\i. ring_additive_group complex_ring)) L`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe tr fin co can ch man cpt hau con mer" THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`] an309_basis) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `b:num->(B->B)->bool`
        (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "bas")))] THEN
    EXISTS_TAC `curve_period_lattice (l:B ring) (h:complex->B)
      (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
       cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
      (curve_genus (complex_ring,l) h) (b:num->(B->B)->bool)` THEN
    MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
          `src:(B->bool)->(B->bool)->bool`;
            `cmap:(B->bool)->(B->bool)->complex`;
          `cinv:(B->bool)->complex->(B->bool)`;
          `curve_genus (complex_ring,l:B ring) (h:complex->B)`;
          `b:num->(B->B)->bool`] CURVE_PERIOD_LATTICE_REAL_BASIS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `lb:num->num->complex` (MP_TAC o CONJUNCT2)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_PRODUCT_INTEGER_BASIS_FREE) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_PIC0_ISOMORPHIC_PERIOD_LATTICE_QUOTIENT THEN
    EXISTS_TAC `x:B` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Pic0 of a complex curve is C^g modulo a lattice of rank 2 g.              *)
(* ------------------------------------------------------------------------- *)

(* Hyps as CURVE_PIC0_ISOMORPHIC_PERIOD_QUOTIENT without the complex charts  *)
(* (tp,src,cmap,cinv) (they exist by CURVE_COMPLEX_CHARTS_EXIST).            *)
let CURVE_PIC0_ISOMORPHIC_LATTICE_QUOTIENT = prove
 (`!(l:B ring) (h:complex->B) (x:B).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h
        ==> ?L. L subgroup_of
                 (product_group {i | i < curve_genus (complex_ring,l) h}
                     (\i. ring_additive_group complex_ring)) /\
                subgroup_generated
                 (product_group {i | i < curve_genus (complex_ring,l) h}
                     (\i. ring_additive_group complex_ring)) L
                isomorphic_group
                free_abelian_group
                 {i | i < 2 * curve_genus (complex_ring,l) h} /\
                curve_pic0 (complex_ring,l) h isomorphic_group
                quotient_group
                 (product_group {i | i < curve_genus (complex_ring,l) h}
                     (\i. ring_additive_group complex_ring)) L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:B ring`; `h:complex->B`; `x:B`] CURVE_COMPLEX_CHARTS_EXIST)
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PIC0_ISOMORPHIC_PERIOD_QUOTIENT THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pic0 of a complex curve is divisible.                                     *)
(* ------------------------------------------------------------------------- *)

(* Pic0 of a complex curve is n-divisible for ~(n = 0) (hyps as              *)
(* CURVE_PIC0_TORSION_CARD_COMPLEX), from the lattice quotient C^g / L       *)
(* of CURVE_PIC0_ISOMORPHIC_LATTICE_QUOTIENT.                                *)
let CURVE_PIC0_DIVISIBLE_COMPLEX =
  let an315_cxpow = prove
   (`!z n. group_pow (ring_additive_group complex_ring) z n = Cx(&n) * z`,
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN CONV_TAC COMPLEX_RING) in
  let an315_proddiv = prove
   (`!(k:K->bool) n.
       ~(n = 0)
       ==> !y. y IN group_carrier
                    (product_group k (\i. ring_additive_group complex_ring))
               ==> ?z. z IN group_carrier
                        (product_group k (\i. ring_additive_group complex_ring))
                            /\
                       group_pow
                        (product_group k (\i. ring_additive_group complex_ring))
                        z n = y`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[PRODUCT_GROUP; GROUP_POW_PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES; an315_cxpow] THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM; IN_UNIV; EXTENSIONAL] THEN
    X_GEN_TAC `y:K->complex` THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION k (\i:K. (y:K->complex) i / Cx(&n))` THEN
    REWRITE_TAC[RESTRICTION; FUN_EQ_THM] THEN SIMP_TAC[] THEN
    X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[COMPLEX_DIV_LMUL; CX_INJ; REAL_OF_NUM_EQ]) in
  let an314_isodiv = prove
   (`!(G:A group) (H:B group) n.
       G isomorphic_group H /\
       (!y. y IN group_carrier H
            ==> ?z. z IN group_carrier H /\ group_pow H z n = y)
       ==> !y. y IN group_carrier G
               ==> ?z. z IN group_carrier G /\ group_pow G z n = y`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[isomorphic_group; group_isomorphism; group_isomorphisms] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f:A->B` (X_CHOOSE_THEN `g:B->A` STRIP_ASSUME_TAC))
     ASSUME_TAC) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:A->B) y`) THEN ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `(g:B->A) z` THEN CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[];
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW]]) in
  let an314_quodiv = prove
   (`!(G:A group) L n.
       abelian_group G /\ L subgroup_of G /\
       (!y. y IN group_carrier G
            ==> ?z. z IN group_carrier G /\ group_pow G z n = y)
       ==> !y. y IN group_carrier (quotient_group G L)
               ==> ?z. z IN group_carrier (quotient_group G L) /\
                       group_pow (quotient_group G L) z n = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(L:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
     [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN
    ASM_MESON_TAC[QUOTIENT_GROUP_POW]) in
  prove
   (`!(l:B ring) (h:complex->B) (x:B) n y.
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_has_canonical_divisor (complex_ring,l) h /\
          ~(n = 0) /\
          y IN group_carrier (curve_pic0 (complex_ring,l) h)
          ==> ?z. z IN group_carrier (curve_pic0 (complex_ring,l) h) /\
                  group_pow (curve_pic0 (complex_ring,l) h) z n = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`]
    CURVE_PIC0_ISOMORPHIC_LATTICE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P = product_group {i | i < curve_genus (complex_ring,l) (h:complex->B)}
         (\i. ring_additive_group complex_ring)` THEN
  DISCH_THEN(X_CHOOSE_THEN `L:(num->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `abelian_group (P:(num->complex) group)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[ABELIAN_PRODUCT_GROUP; ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier P
        ==> ?z. z IN group_carrier P /\
                group_pow (P:(num->complex) group) z n = y`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC an315_proddiv THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:(num->complex) group`; `L:(num->complex)->bool`;
                 `n:num`] an314_quodiv) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`curve_pic0 (complex_ring,l) (h:complex->B)`;
                 `quotient_group (P:(num->complex) group) L`; `n:num`]
    an314_isodiv) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Hyps as CURVE_PIC0_DIVISIBLE_COMPLEX; places P Q.                         *)
let CURVE_PLACE_DIFFERENCE_ORD_CONGRUENCE_COMPLEX =
  let an315_pic0pow = prove
   (`!k l (h:A->B) e n.
       field l /\
       e IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h e = &0
       ==> group_pow (curve_pic0 (k,l) h)
            (right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) e) n =
           right_coset (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {c | curve_divisor_degree (k,l) h c = &0}) (frag_cmul (&n) e)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
    REWRITE_TAC[GSYM(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `{d | curve_divisor_degree (k,l) (h:A->B) d = &0}`]
     RIGHT_COSET_SUBGROUP_GENERATED)] THEN
    MP_TAC(ISPECL
     [`subgroup_generated
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        {d | curve_divisor_degree (k,l) h d = &0}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {c | curve_divisor_degree (k,l) h c = &0}`;
      `e:(B->bool)frag`; `n:num`] QUOTIENT_GROUP_POW) THEN
    ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
                 GROUP_POW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_POW]) in
  prove
   (`!(l:B ring) (h:complex->B) (x:B) n P Q.
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_has_canonical_divisor (complex_ring,l) h /\
          ~(n = 0) /\
          curve_place (complex_ring,l) h P /\ curve_place (complex_ring,l) h Q
          ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                  !v. curve_place (complex_ring,l) h v
                      ==> (&n:int) divides
                          (curve_ord l v f -
                           dest_frag (frag_sub (frag_of P) (frag_of Q)) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_sub (frag_of (P:B->bool)) (frag_of Q) IN
    group_carrier
     (free_abelian_group {w | curve_place (complex_ring,l) (h:complex->B) w}) /\
    curve_divisor_degree (complex_ring,l) h
     (frag_sub (frag_of P) (frag_of Q)) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`frag_of (P:B->bool)`; `frag_of (Q:B->bool)`]
        FRAG_SUPPORT_SUB) THEN
      REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                   CURVE_PLACE_DEGREE_COMPLEX; INT_SUB_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `n:num`;
    `right_coset
      (free_abelian_group {w | curve_place (complex_ring,l) (h:complex->B) w})
      (curve_principal_divisors (complex_ring,l) h INTER
       {c | curve_divisor_degree (complex_ring,l) h c = &0})
      (frag_sub (frag_of (P:B->bool)) (frag_of Q))`]
    CURVE_PIC0_DIVISIBLE_COMPLEX) THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(B->bool)frag->bool`
   (fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_cmul (&n) E IN
    group_carrier
     (free_abelian_group {w | curve_place (complex_ring,l) (h:complex->B) w})`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ISPEC
     `{w | curve_place (complex_ring,l) (h:complex->B) w}`
     FREE_ABELIAN_GROUP_POW)] THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[an315_pic0pow] THEN DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; CURVE_PIC0_SUBGROUP] THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER;
              curve_principal_divisors; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN
  ASM_REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_NEG; DEST_FRAG_CMUL;
                  DEST_FRAG_SUB] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The m-torsion of Pic0 of a complex curve has m EXP (2 g) elements.        *)
(* ------------------------------------------------------------------------- *)

(* As CURVE_PIC0_PRIME_TORSION_CARD_COMPLEX with ~(m = 0) for prime p (the   *)
(* m-torsion of curve_pic0 over C).                                          *)
let CURVE_PIC0_TORSION_CARD_COMPLEX =
  let an311_isotor = prove
   (`!(G:A group) (H:B group) p n.
       G isomorphic_group H /\
       {z | z IN group_carrier H /\ group_pow H z p = group_id H} HAS_SIZE n
       ==> {y | y IN group_carrier G /\ group_pow G y p = group_id G} HAS_SIZE
         n`,
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[isomorphic_group; GROUP_ISOMORPHISM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:B->A` (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))) ASSUME_TAC)
        THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SUBGOAL_THEN
     `{y | y IN group_carrier G /\ group_pow G y p = group_id G} =
      IMAGE (f:B->A)
       {z | z IN group_carrier H /\ group_pow H z p = group_id H}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN
        SUBGOAL_THEN `?z:B. z IN group_carrier H /\ (y:A) = (f:B->A) z`
        (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW; GROUP_ID];
        DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `group_pow G ((f:B->A) x) p = f(group_pow H x p)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]];
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]) in
  let an311_digit = prove
   (`!p a b (t:int). a < p /\ b < p /\ &a - &b = &p * t ==> a = b`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN
    STRIP_TAC THEN
    ASSUME_TAC(SPEC `a:num` INT_POS) THEN ASSUME_TAC(SPEC `b:num` INT_POS) THEN
    ASSUME_TAC(SPEC `p:num` INT_POS) THEN
    SUBGOAL_THEN `t:int = &0 \/ &1 <= t \/ t <= -- &1` STRIP_ASSUME_TAC THENL
     [INT_ARITH_TAC;
      UNDISCH_TAC `&a - &b:int = &p * t` THEN
      ASM_REWRITE_TAC[INT_MUL_RZERO] THEN INT_ARITH_TAC;
      MP_TAC(ISPECL [`&p:int`; `&1:int`; `t:int`] INT_LE_LMUL) THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
      MP_TAC(ISPECL [`&p:int`; `t:int`; `-- &1:int`] INT_LE_LMUL) THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]) in
  let an311_mkfrag = prove
   (`!n (c:num->int).
       (!k. ~(k < n) ==> c k = &0)
       ==> mk_frag c IN group_carrier (free_abelian_group {i | i < n}) /\
           dest_frag (mk_frag c) = c`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `dest_frag(mk_frag (c:num->int)) = c` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN MATCH_MP_TAC FINITE_SUBSET
       THEN
      EXISTS_TAC `{i:num | i < n}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; frag_support; SUBSET; IN_ELIM_THM]
        THEN
      ASM_MESON_TAC[]]) in
  let an311_cinj = prove
   (`!(G:A group) L n p (psi:num frag->A) (c1:num->num) c2 u1 u2.
       abelian_group G /\ L subgroup_of G /\
       group_homomorphism (free_abelian_group {i | i < n},G) psi /\
       IMAGE psi (group_carrier (free_abelian_group {i | i < n})) = L /\
       (!k. k < n ==> c1 k < p /\ c2 k < p) /\
       (!k. ~(k < n) ==> c1 k = 0 /\ c2 k = 0) /\
       u1 IN group_carrier G /\ u2 IN group_carrier G /\
       group_pow G u1 p = psi(mk_frag(\k. &(c1 k))) /\
       group_pow G u2 p = psi(mk_frag(\k. &(c2 k))) /\
       right_coset G L u1 = right_coset G L u2 /\
       (!a b. a IN group_carrier (free_abelian_group {i | i < n}) /\
              b IN group_carrier (free_abelian_group {i | i < n}) /\
              psi a = psi b ==> a = b)
       ==> c1 = c2`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "inj" (last(CONJUNCTS th)) THEN
      STRIP_ASSUME_TAC th) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`n:num`; `\k. &((c1:num->num) k):int`] an311_mkfrag) THEN
    MP_TAC(ISPECL [`n:num`; `\k. &((c2:num->num) k):int`] an311_mkfrag) THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?b. b IN group_carrier (free_abelian_group {i | i < n}) /\
          (psi:num frag->A) b = group_div G u1 u2`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `group_div G (u1:A) u2 IN L` MP_TAC THENL
       [ASM_SMT_TAC[RIGHT_COSET_EQ];
        EXPAND_TAC "L" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (free_abelian_group {i | i < n})
       (mk_frag(\k. &((c1:num->num) k))) (mk_frag(\k. &(c2 k))) =
      group_pow (free_abelian_group {i | i < n}) b p`
    MP_TAC THENL
     [USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV; GROUP_POW] THEN
      REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW];
      ALL_TAC] THEN
    REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; FREE_ABELIAN_GROUP_POW] THEN
    DISCH_THEN(MP_TAC o AP_TERM `dest_frag:num frag->num->int`) THEN
    ASM_REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_NEG; DEST_FRAG_CMUL] THEN
    REWRITE_TAC[FUN_EQ_THM; BETA_THM] THEN DISCH_TAC THEN X_GEN_TAC `k:num` THEN
    ASM_CASES_TAC `(k:num) < n` THENL
     [MATCH_MP_TAC an311_digit THEN EXISTS_TAC `p:num` THEN
      EXISTS_TAC `dest_frag (b:num frag) k` THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[]]) in
  let an311_conto = prove
   (`!(G:A group) L n p (psi:num frag->A) v.
       abelian_group G /\ L subgroup_of G /\ ~(p = 0) /\
       group_homomorphism (free_abelian_group {i | i < n},G) psi /\
       IMAGE psi (group_carrier (free_abelian_group {i | i < n})) = L /\
       (!x y. x IN group_carrier G /\ y IN group_carrier G /\
              group_pow G x p = group_pow G y p ==> x = y) /\
       v IN group_carrier G /\ group_pow G v p IN L
       ==> ?c:num->num.
             (!k. k < n ==> c k < p) /\ (!k. ~(k < n) ==> c k = 0) /\
             !u. u IN group_carrier G /\
                 group_pow G u p = psi(mk_frag(\k. &(c k)))
                 ==> right_coset G L v = right_coset G L u`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "pinj" (el 5 (CONJUNCTS th)) THEN
      STRIP_ASSUME_TAC th) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
      THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier (free_abelian_group {i | i < n}) /\
          group_pow G (v:A) p = (psi:num frag->A) a`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_pow G (v:A) p IN L` THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. ~((k:num) < n) ==> dest_frag (a:num frag) k = &0`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(a:num frag) IN group_carrier (free_abelian_group {i | i < n})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; frag_support; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. &0 <= dest_frag (a:num frag) k rem &p /\ dest_frag a k rem &p < &p /\
          dest_frag a k div &p * &p + dest_frag a k rem &p = dest_frag a k`
    (LABEL_TAC "dv") THENL
     [GEN_TAC THEN
      MP_TAC(SPECL [`dest_frag (a:num frag) k`; `&p:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c:num->num. (!k. k < n ==> &(c k) = dest_frag (a:num frag) k rem &p) /\
                   (!k. ~(k < n) ==> c k = 0)`
    (X_CHOOSE_THEN `c:num->num` (CONJUNCTS_THEN2 (LABEL_TAC "cf")
       ASSUME_TAC)) THENL
     [EXISTS_TAC
       `\k. if (k:num) < n then num_of_int(dest_frag (a:num frag) k rem &p)
            else 0` THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      ALL_TAC] THEN
    EXISTS_TAC `c:num->num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`n:num`; `\k. &((c:num->num) k):int`] an311_mkfrag) THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`n:num`;
      `\k. if (k:num) < n then dest_frag (a:num frag) k div &p else &0`]
      an311_mkfrag) THEN
    ANTS_TAC THENL [SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `group_div (free_abelian_group {i | i < n}) (a:num frag)
       (mk_frag(\k. &((c:num->num) k))) =
      group_pow (free_abelian_group {i | i < n})
       (mk_frag(\k. if (k:num) < n then dest_frag a k div &p else &0)) p`
    MP_TAC THENL
     [REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; FREE_ABELIAN_GROUP_POW] THEN
      ASM_REWRITE_TAC[FRAG_EQ; DEST_FRAG_ADD; DEST_FRAG_NEG; DEST_FRAG_CMUL]
        THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
      ASM_CASES_TAC `(k:num) < n` THEN ASM_REWRITE_TAC[] THENL
       [ASM_SIMP_TAC[] THEN USE_THEN "dv" (MP_TAC o SPEC `k:num`) THEN
        INT_ARITH_TAC;
        ASM_SIMP_TAC[] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `psi:num frag->A`) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
    SUBGOAL_THEN
     `group_div G (v:A) u =
      psi(mk_frag(\k. if (k:num) < n then dest_frag (a:num frag) k div &p
                      else &0))`
    SUBST1_TAC THENL
     [USE_THEN "pinj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV] THEN
      REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW] THEN
      ASM_REWRITE_TAC[GSYM group_div];
      EXPAND_TAC "L" THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]]) in
  let an311_tc = prove
   (`!(G:A group) L n p.
       abelian_group G /\ L subgroup_of G /\ ~(p = 0) /\
       (!y. y IN group_carrier G
            ==> ?x. x IN group_carrier G /\ group_pow G x p = y) /\
       (!x y. x IN group_carrier G /\ y IN group_carrier G /\
              group_pow G x p = group_pow G y p ==> x = y) /\
       subgroup_generated G L isomorphic_group free_abelian_group {i | i < n}
       ==> {y | y IN group_carrier (quotient_group G L) /\
                group_pow (quotient_group G L) y p =
                group_id (quotient_group G L)}
           HAS_SIZE p EXP n`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "pinj" (el 4 (CONJUNCTS th)) THEN
      STRIP_ASSUME_TAC th) THEN
    SUBGOAL_THEN `(L:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
    UNDISCH_TAC
     `subgroup_generated G (L:A->bool) isomorphic_group
      free_abelian_group {i | i < (n:num)}` THEN
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    REWRITE_TAC[isomorphic_group; GROUP_ISOMORPHISM] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `psi:num frag->A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
      THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM])
      THEN
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `r:A->A`) THEN
    SUBGOAL_THEN
     `!c:num->num. (!k. ~((k:num) < n) ==> c k = 0)
         ==> mk_frag(\k. &(c k)) IN
             group_carrier (free_abelian_group {i | i < n}) /\
             (psi:num frag->A)(mk_frag(\k. &(c k))) IN L /\
             r(psi(mk_frag(\k. &(c k)))) IN group_carrier G /\
             group_pow G (r(psi(mk_frag(\k. &(c k))))) p =
             psi(mk_frag(\k. &(c k)))`
    (LABEL_TAC "mem") THENL
     [X_GEN_TAC `c:num->num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`n:num`; `\k. &((c:num->num) k):int`] an311_mkfrag) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      EXPAND_TAC "L" THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN group_carrier (quotient_group G L) /\
           group_pow (quotient_group G L) y p =
           group_id (quotient_group G L)} =
      IMAGE (\c:num->num. right_coset G L ((r:A->A)
                ((psi:num frag->A)(mk_frag(\k. &(c k))))))
       {c | (!k. k IN {i | i < (n:num)} ==> c k IN {j | j < (p:num)}) /\
            (!k. ~(k IN {i | i < n}) ==> c k = 0)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_ID; IN_ELIM_THM] THEN
      EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)
          MP_TAC) THEN
        ASM_SIMP_TAC[QUOTIENT_GROUP_POW; RIGHT_COSET_EQ_SUBGROUP; GROUP_POW]
          THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`G:A group`; `L:A->bool`; `n:num`; `p:num`;
                       `psi:num frag->A`; `v:A`] an311_conto) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:num->num` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `c:num->num` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        USE_THEN "mem" (MP_TAC o SPEC `c:num->num`) THEN ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `c:num->num` STRIP_ASSUME_TAC) THEN
        USE_THEN "mem" (MP_TAC o SPEC `c:num->num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_SIMP_TAC[QUOTIENT_GROUP_POW; RIGHT_COSET_EQ_SUBGROUP; GROUP_POW]
          THEN
        EXISTS_TAC
         `(r:A->A)((psi:num frag->A)(mk_frag(\k. &((c:num->num) k):int)))` THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`c1:num->num`; `c2:num->num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `L:A->bool`; `n:num`; `p:num`;
        `psi:num frag->A`; `c1:num->num`; `c2:num->num`;
        `(r:A->A)((psi:num frag->A)(mk_frag(\k. &((c1:num->num) k):int)))`;
        `(r:A->A)((psi:num frag->A)(mk_frag(\k. &((c2:num->num) k):int)))`]
        an311_cinj) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "mem" (MP_TAC o SPEC `c1:num->num`) THEN
      USE_THEN "mem" (MP_TAC o SPEC `c2:num->num`) THEN
      ASM_SIMP_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT]]) in
  let an311_vc = prove
   (`!(g:num) p.
       ~(p = 0)
       ==> abelian_group
            (product_group {i | i < g} (\i. ring_additive_group complex_ring))
              /\
           (!y. y IN group_carrier
                  (product_group {i | i < g}
                    (\i. ring_additive_group complex_ring))
                ==> ?x. x IN group_carrier
                          (product_group {i | i < g}
                            (\i. ring_additive_group complex_ring)) /\
                        group_pow (product_group {i | i < g}
                            (\i. ring_additive_group complex_ring)) x p = y) /\
           (!x y. x IN group_carrier
                    (product_group {i | i < g}
                      (\i. ring_additive_group complex_ring)) /\
                  y IN group_carrier
                    (product_group {i | i < g}
                      (\i. ring_additive_group complex_ring)) /\
                  group_pow (product_group {i | i < g}
                      (\i. ring_additive_group complex_ring)) x p =
                  group_pow (product_group {i | i < g}
                      (\i. ring_additive_group complex_ring)) y p
                  ==> x = y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x n. group_pow (ring_additive_group complex_ring) x n = Cx(&n) * x`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[group_pow; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN SIMPLE_COMPLEX_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ABELIAN_PRODUCT_GROUP; ABELIAN_RING_ADDITIVE_GROUP;
      PRODUCT_GROUP; GROUP_POW_PRODUCT_GROUP; RING_ADDITIVE_GROUP;
      COMPLEX_RING_CLAUSES; IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:num->complex` THEN STRIP_TAC THEN
      EXISTS_TAC `RESTRICTION {i | i < g} (\i. (y:num->complex) i / Cx(&p))`
        THEN
      ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
                      RESTRICTION_UNIQUE] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      MAP_EVERY X_GEN_TAC [`x:num->complex`; `y:num->complex`] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
      SUBGOAL_THEN `x:num->complex = RESTRICTION {i | i < g} x` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]) in
  prove
   (`!(l:B ring) (h:complex->B) (x:B) m.
          field_extension (complex_ring,l) h /\
          transcendental_over (complex_ring,l) h x /\
          finite_extension
           (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
            l) I /\
          curve_over (complex_ring,l) h /\
          curve_has_canonical_divisor (complex_ring,l) h /\
          ~(m = 0)
          ==> {y | y IN group_carrier (curve_pic0 (complex_ring,l) h) /\
                   group_pow (curve_pic0 (complex_ring,l) h) y m =
                   group_id (curve_pic0 (complex_ring,l) h)}
              HAS_SIZE m EXP (2 * curve_genus (complex_ring,l) h)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`l:B ring`; `h:complex->B`; `x:B`]
      CURVE_PIC0_ISOMORPHIC_LATTICE_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:(num->complex)->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL
     [`curve_pic0 (complex_ring,l) (h:complex->B)`;
      `quotient_group
        (product_group {i | i < curve_genus (complex_ring,l) (h:complex->B)}
          (\i. ring_additive_group complex_ring)) (L:(num->complex)->bool)`]
     an311_isotor) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`curve_genus (complex_ring,l) (h:complex->B)`; `m:num`]
      an311_vc) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC an311_tc THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The m-torsion of Pic0 over an algebraically closed field of char 0.       *)
(* ------------------------------------------------------------------------- *)

(* As CURVE_PIC0_PRIME_TORSION_CARD with ~(m = 0) for prime p (the           *)
(* m-torsion of curve_pic0, general k), by descent of the constant field     *)
(* and base change of the torsion card to the complex case.                  *)
let CURVE_PIC0_TORSION_CARD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (x:B) m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
          l) I /\
        curve_over (k,l) h /\
        curve_has_canonical_divisor (k,l) h /\
        ~(m = 0)
        ==> {y | y IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) y m =
                 group_id (curve_pic0 (k,l) h)}
            HAS_SIZE m EXP (2 * curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x. transcendental_over (k,l) (h:A->B) x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`
  ASSUME_TAC THENL [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_CONSTANT_FIELD_DESCENT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s0:A->bool`; `t0:B->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:A->complex`) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\
    field (subfield_generated k (s0:A->bool)) /\
    field (subfield_generated l (t0:B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `complex_ring`;
    `subfield_generated l (t0:B->bool)`; `e:A->complex`; `h:A->B`; `x0:B`]
   CURVE_CONSTANT_FIELD_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING;
                 FIELD_COMPLEX_RING] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `P:((complex#B->A)->bool)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `complex_ring`;
    `subfield_generated l (t0:B->bool)`; `e:A->complex`; `h:A->B`;
    `P:((complex#B->A)->bool)->bool`] CFEXT_BASE_CHANGE_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    STRIP_TAC] THEN
  ABBREV_TAC
   `R = tensor_ring (subfield_generated k (s0:A->bool),complex_ring,
                     subfield_generated l (t0:B->bool)) (e:A->complex,h:A->B)`
                       THEN
  ABBREV_TAC `Fc = residue_field R (P:((complex#B->A)->bool)->bool)` THEN
  ABBREV_TAC `hc = residue_hom R (P:((complex#B->A)->bool)->bool) o
     tensor_ring_inl (subfield_generated k (s0:A->bool),complex_ring,
                      subfield_generated l (t0:B->bool))
                        (e:A->complex,h:A->B)` THEN
  ABBREV_TAC `jc = residue_hom R (P:((complex#B->A)->bool)->bool) o
     tensor_ring_inr (subfield_generated k (s0:A->bool),complex_ring,
                      subfield_generated l (t0:B->bool))
                        (e:A->complex,h:A->B)` THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `k:A ring`; `l:B ring`; `h:A->B`; `h:A->B`; `I:A->A`; `I:B->B`; `m:num`]
   CURVE_BASE_CHANGE_PIC0_TORSION_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 RING_CHAR_SUBFIELD_GENERATED; IMAGE_I; I_THM; PRIME_IMP_NZ];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th])] THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `k:A ring`; `l:B ring`; `h:A->B`; `h:A->B`; `I:A->A`; `I:B->B`]
   CURVE_BASE_CHANGE_GENUS_EQ_CANONICAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
                 RING_CHAR_SUBFIELD_GENERATED; IMAGE_I; I_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `complex_ring`;
    `Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
    `h:A->B`;
    `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
    `e:A->complex`;
    `jc:B->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
    `m:num`]
   CURVE_BASE_CHANGE_PIC0_TORSION_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED; PRIME_IMP_NZ;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP CARD_HAS_SIZE_CONG th)])] THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `complex_ring`;
    `Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
    `h:A->B`;
    `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
    `e:A->complex`;
    `jc:B->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`]
   CURVE_BASE_CHANGE_GENUS_EQ_CANONICAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(ISPECL
   [`Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
    `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
    `residue_hom (R:((complex#B->A)->bool)ring)
       (P:((complex#B->A)->bool)->bool)
       (tensor_ring_inr (subfield_generated k (s0:A->bool),complex_ring,
                         subfield_generated l (t0:B->bool))
                        (e:A->complex,h:A->B) (x0:B))`;
    `m:num`] CURVE_PIC0_TORSION_CARD_COMPLEX) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PIC0_TORSION_FINITE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (x:B) n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
          l) I /\
        curve_over (k,l) h /\
        ~(n = 0)
        ==> FINITE {y | y IN group_carrier (curve_pic0 (k,l) h) /\
                        group_pow (curve_pic0 (k,l) h) y n =
                        group_id (curve_pic0 (k,l) h)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `n:num`]
    CURVE_PIC0_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT];
    SIMP_TAC[HAS_SIZE]]);;

(* ------------------------------------------------------------------------- *)
(* Pic0 over an algebraically closed field of char 0 is divisible.           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_DIFFERENCE_ORD_CONGRUENCE =
  let an316_ascent = prove
   (`!k0 l0 k l (h:A->B) n P Q P0 Q0 f.
       field_extension (k0,l0) h /\ field_extension (k,l) h /\
       field_extension (k0,k) I /\ field_extension (l0,l) I /\
       algebraically_closed_field k0 /\ ring_char k0 = 0 /\
       (?x. transcendental_over (k0,l0) h x /\
            finite_extension
             (subfield_generated l0 (x INSERT IMAGE h (ring_carrier k0)),l0) I)
                 /\
       (?x. transcendental_over (k,l) h x /\
            finite_extension
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) /\
       subfield_generated l
        (IMAGE h (ring_carrier k) UNION IMAGE I (ring_carrier l0)) = l /\
       curve_over (k0,l0) h /\
       curve_place (k,l) h P /\ curve_place (k,l) h Q /\
       curve_place (k0,l0) h P0 /\ curve_place (k0,l0) h Q0 /\
       {y | y IN ring_carrier l0 /\ y IN P} = P0 /\
       {y | y IN ring_carrier l0 /\ y IN Q} = Q0 /\
       f IN ring_carrier l0 /\ ~(f = ring_0 l0) /\
       ring_inv l f IN ring_carrier l0 /\
       (!v. curve_place (k0,l0) h v
            ==> (&n:int) divides
                (curve_ord l0 v f -
                 dest_frag (frag_sub (frag_of P0) (frag_of Q0)) v))
       ==> !v. curve_place (k,l) h v
               ==> (&n:int) divides
                   (curve_ord l v f -
                    dest_frag (frag_sub (frag_of P) (frag_of Q)) v)`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_carrier k0 SUBSET ring_carrier (k:A ring) /\
                  ring_carrier l0 SUBSET ring_carrier (l:B ring)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM IMAGE_I] THEN
      MATCH_MP_TAC FIELD_EXTENSION_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(P0:B->bool = ring_carrier l0) /\
                  ~(Q0:B->bool = ring_carrier l0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k0:A ring`; `l0:B ring`; `h:A->B`; `P0:B->bool`]
          CURVE_PLACE_IMP);
        MP_TAC(ISPECL [`k0:A ring`; `l0:B ring`; `h:A->B`; `Q0:B->bool`]
          CURVE_PLACE_IMP)] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `{y | y IN ring_carrier l0 /\ y IN v} = ring_carrier (l0:B ring)` THENL
     [SUBGOAL_THEN `~(v:B->bool = P) /\ ~(v = Q)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(fun b -> FIRST_X_ASSUM(fun a ->
          MP_TAC(TRANS (SYM a) b))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(P:B->bool = v) /\ ~(Q:B->bool = v)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(f:B) IN ring_carrier l` ASSUME_TAC THENL
       [MATCH_MP_TAC(SET_RULE `!s t x:B. s SUBSET t /\ x IN s ==> x IN t`) THEN
        EXISTS_TAC `ring_carrier (l0:B ring)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `{y | y IN ring_carrier l0 /\ y IN v} = ring_carrier (l0:B ring)` THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(fun th -> MP_TAC(SPEC `f:B` th) THEN
                           MP_TAC(SPEC `ring_inv l (f:B)` th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`]
        CURVE_ORD_INV) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`]
        CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                     `ring_inv l (f:B)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_INV; DEST_FRAG_SUB; DEST_FRAG_OF] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `curve_ord l v (f:B) = &0` SUBST1_TAC THENL
       [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier k0 ==> (h:A->B) c IN v` ASSUME_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o el 6 o CONJUNCTS) THEN
      MATCH_MP_TAC(SET_RULE `!s t x:A. s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC `ring_carrier (k0:A ring)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:A ring`; `l0:B ring`; `k:A ring`; `l:B ring`;
                   `h:A->B`; `h:A->B`; `I:B->B`; `v:B->bool`]
      CURVE_PLACE_RESTRICT_NE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_THM] THEN DISCH_TAC THEN
    ABBREV_TAC `v0 = {y | y IN ring_carrier l0 /\ (y:B) IN v}` THEN
    MP_TAC(ISPECL [`k0:A ring`; `l0:B ring`; `k:A ring`; `l:B ring`;
                   `h:A->B`; `h:A->B`; `I:A->A`; `I:B->B`; `v0:B->bool`]
      CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED_CHAR0) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U")))))
    THEN
    USE_THEN "U" (MP_TAC o SPEC `v:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST_ALL_TAC o SYM)] THEN
    SUBGOAL_THEN `(v:B->bool = P <=> v0:B->bool = P0) /\ (v = Q <=> v0 = Q0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN EQ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(fun b -> FIRST_X_ASSUM(fun a ->
          ACCEPT_TAC(TRANS (SYM a) b)));
        DISCH_TAC THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        USE_THEN "U" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(fun b -> FIRST_X_ASSUM(fun a ->
          ACCEPT_TAC(TRANS (SYM a) b)));
        DISCH_TAC THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        USE_THEN "U" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v0:B->bool` o check
     (fun th -> can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "int_divides")) (concl th) &&
                is_forall (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN
    SUBGOAL_THEN `curve_ord l v (f:B) = curve_ord l0 v0 f` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `v:B->bool = P <=> v0:B->bool = P0`;
                ASSUME `v:B->bool = Q <=> v0:B->bool = Q0`]) in
  let an316_restr = prove
   (`!k0 l0 k l (h:A->B) P t.
       field_extension (k0,l0) h /\ field_extension (k0,k) I /\
       field_extension (l0,l) I /\ curve_place (k,l) h P /\
       t IN ring_carrier l /\ ring_inv l t IN ring_carrier l0 /\
       curve_ord l P t = &1
       ==> curve_place (k0,l0) h {y | y IN ring_carrier l0 /\ y IN P}`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_carrier k0 SUBSET ring_carrier (k:A ring)` ASSUME_TAC
    THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM IMAGE_I] THEN
      MATCH_MP_TAC FIELD_EXTENSION_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k0:A ring`; `l0:B ring`; `k:A ring`; `l:B ring`;
                   `h:A->B`; `h:A->B`; `I:B->B`; `P:B->bool`]
      CURVE_PLACE_RESTRICT_NE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o el 6 o CONJUNCTS) THEN
      MATCH_MP_TAC(SET_RULE `!s t x:A. s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC `ring_carrier (k0:A ring)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_FORALL_THM] THEN
      EXISTS_TAC `ring_inv l (t:B)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `t:B`]
        CURVE_ORD_INV) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                     `ring_inv l (t:B)`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_INV] THEN INT_ARITH_TAC]) in
  let an316_dfrag = prove
   (`!k0 l0 k' l' (h:A->B) (h':C->D) (j:B->D) P0 Q0 Pc Qc.
       curve_place (k0,l0) h P0 /\ curve_place (k0,l0) h Q0 /\
       curve_place (k',l') h' Pc /\ curve_place (k',l') h' Qc /\
       {y | y IN ring_carrier l0 /\ j y IN Pc} = P0 /\
       {y | y IN ring_carrier l0 /\ j y IN Qc} = Q0 /\
       (!w'. curve_place (k',l') h' w' /\
             {y | y IN ring_carrier l0 /\ j y IN w'} = P0 ==> w' = Pc) /\
       (!w'. curve_place (k',l') h' w' /\
             {y | y IN ring_carrier l0 /\ j y IN w'} = Q0 ==> w' = Qc)
       ==> (!w v. curve_place (k',l') h' w /\ curve_place (k0,l0) h v /\
                  {y | y IN ring_carrier l0 /\ j y IN w} = v
                  ==> dest_frag (frag_sub (frag_of Pc) (frag_of Qc)) w =
                      dest_frag (frag_sub (frag_of P0) (frag_of Q0)) v) /\
           (!w. curve_place (k',l') h' w /\
                (!v. curve_place (k0,l0) h v
                     ==> ~({y | y IN ring_carrier l0 /\ j y IN w} = v))
                ==> dest_frag (frag_sub (frag_of Pc) (frag_of Qc)) w = &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_OF] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `(w:D->bool = Pc <=> v:B->bool = P0) /\ (w = Qc <=> v = Q0)`
        (fun th -> REWRITE_TAC[th]) THEN
      ASM_MESON_TAC[];
      SUBGOAL_THEN `~(w:D->bool = Pc) /\ ~(w = Qc)`
        (fun th -> REWRITE_TAC[th; INT_SUB_REFL]) THEN
      ASM_MESON_TAC[]]) in
  let an316_fagsub = prove
   (`!s (P:X) Q.
       P IN s /\ Q IN s
       ==> frag_sub (frag_of P) (frag_of Q) IN group_carrier (free_abelian_group
           s)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`frag_of (P:X)`; `frag_of (Q:X)`] FRAG_SUPPORT_SUB) THEN
    REWRITE_TAC[FRAG_SUPPORT_OF] THEN ASM SET_TAC[]) in
  prove
   (`!k l (h:A->B) (n:num) P Q.
          algebraically_closed_field k /\ ring_char k = 0 /\
          field_extension (k,l) h /\
          (?t. t IN ring_carrier l /\ transcendental_over (k,l) h t /\
               finite_extension
                (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                I) /\
          curve_over (k,l) h /\
          ~(n = 0) /\
          curve_place (k,l) h P /\ curve_place (k,l) h Q
          ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                  !v. curve_place (k,l) h v
                      ==> (&n:int) divides
                          (curve_ord l v f -
                           dest_frag (frag_sub (frag_of P) (frag_of Q)) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tP:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tQ:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `{tP:B,tQ}`]
    CURVE_CONSTANT_FIELD_DESCENT_FINSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
    EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`s0:A->bool`; `t0:B->bool`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `e:A->complex`) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (subfield_generated k (s0:A->bool)) /\
    field (subfield_generated l (t0:B->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (subfield_generated k (s0:A->bool),k) (I:A->A) /\
    field_extension (subfield_generated l (t0:B->bool),l) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (subfield_generated l (t0:B->bool))
        ==> ring_inv l y IN ring_carrier (subfield_generated l t0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBFIELD_INV THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  UNDISCH_TAC `{tP:B,tQ} SUBSET ring_carrier (subfield_generated l t0)` THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (s0:A->bool)`;
                 `subfield_generated l (t0:B->bool)`; `k:A ring`; `l:B ring`;
                 `h:A->B`; `P:B->bool`; `tP:B`] an316_restr) THEN
  MP_TAC(ISPECL [`subfield_generated k (s0:A->bool)`;
                 `subfield_generated l (t0:B->bool)`; `k:A ring`; `l:B ring`;
                 `h:A->B`; `Q:B->bool`; `tQ:B`] an316_restr) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `P0 = {y | y IN ring_carrier (subfield_generated l (t0:B->bool)) /\
                       y IN P}` THEN
  ABBREV_TAC `Q0 = {y | y IN ring_carrier (subfield_generated l (t0:B->bool)) /\
                       y IN Q}` THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `complex_ring`;
    `subfield_generated l (t0:B->bool)`; `e:A->complex`; `h:A->B`; `x0:B`]
   CURVE_CONSTANT_FIELD_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0; RING_CHAR_COMPLEX_RING;
                 FIELD_COMPLEX_RING] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `PP:((complex#B->A)->bool)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `complex_ring`;
    `subfield_generated l (t0:B->bool)`; `e:A->complex`; `h:A->B`;
    `PP:((complex#B->A)->bool)->bool`] CFEXT_BASE_CHANGE_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    STRIP_TAC] THEN
  ABBREV_TAC
   `R = tensor_ring (subfield_generated k (s0:A->bool),complex_ring,
                     subfield_generated l (t0:B->bool)) (e:A->complex,h:A->B)`
  THEN
  ABBREV_TAC `Fc = residue_field R (PP:((complex#B->A)->bool)->bool)` THEN
  ABBREV_TAC `hc = residue_hom R (PP:((complex#B->A)->bool)->bool) o
     tensor_ring_inl (subfield_generated k (s0:A->bool),complex_ring,
                      subfield_generated l (t0:B->bool))
                        (e:A->complex,h:A->B)` THEN
  ABBREV_TAC `jc = residue_hom R (PP:((complex#B->A)->bool)->bool) o
     tensor_ring_inr (subfield_generated k (s0:A->bool),complex_ring,
                      subfield_generated l (t0:B->bool))
                        (e:A->complex,h:A->B)` THEN
  SUBGOAL_THEN `ring_char (subfield_generated k (s0:A->bool)) = 0` ASSUME_TAC
  THENL [ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. transcendental_over
        (subfield_generated k (s0:A->bool),subfield_generated l (t0:B->bool))
        (h:A->B) x /\
        finite_extension
         (subfield_generated (subfield_generated l t0)
           (x INSERT IMAGE h (ring_carrier (subfield_generated k s0))),
          subfield_generated l t0) I`
  ASSUME_TAC THENL [EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?x. transcendental_over (complex_ring,Fc) hc x /\
        finite_extension
         (subfield_generated Fc (x INSERT IMAGE hc (ring_carrier complex_ring)),
          Fc) (I:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)
              ->((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool))`
  ASSUME_TAC THENL
   [EXISTS_TAC `residue_hom R PP
      (tensor_ring_inr
        (subfield_generated k (s0:A->bool),complex_ring,
         subfield_generated l (t0:B->bool)) (e:A->complex,h:A->B) (x0:B))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `complex_ring`;
        `Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
            `h:A->B`;
                `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)
                    ->bool)->bool`;
    `e:A->complex`;
        `jc:B->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
            `P0:B->bool`]
   CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `Pc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)->bool`
          STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `complex_ring`;
        `Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
            `h:A->B`;
                `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)
                    ->bool)->bool`;
    `e:A->complex`;
        `jc:B->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
            `Q0:B->bool`]
   CURVE_BASE_CHANGE_PLACE_EXTENSION_ALGCLOSED_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `Qc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)->bool`
          STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
       `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)
           ->bool`;
    `residue_hom R PP
      (tensor_ring_inr
        (subfield_generated k (s0:A->bool),complex_ring,
         subfield_generated l (t0:B->bool)) (e:A->complex,h:A->B) (x0:B))`;
    `n:num`; `Pc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)
        ->bool`; `Qc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)
            ->bool)->bool`]
   CURVE_PLACE_DIFFERENCE_ORD_CONGRUENCE_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `complex_ring`;
        `Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
            `h:A->B`;
                `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)
                    ->bool)->bool`;
    `jc:B->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
        `P0:B->bool`; `Q0:B->bool`;
            `Pc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)
                ->bool`;
    `Qc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)->bool`]
        an316_dfrag) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `?x. transcendental_over (k,l) (h:A->B) x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`
  ASSUME_TAC THENL [EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `complex_ring`;
        `Fc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)ring`;
            `h:A->B`;
                `hc:complex->(((complex#B->A)->bool)#((complex#B->A)->bool)
                    ->bool)->bool`;
    `e:A->complex`;
        `jc:B->(((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool`;
            `n:num`;
    `frag_sub (frag_of (P0:B->bool)) (frag_of Q0)`;
    `frag_sub (frag_of
        (Pc:((((complex#B->A)->bool)#((complex#B->A)->bool)->bool)->bool)
            ->bool)) (frag_of Qc)`]
   CURVE_BASE_CHANGE_ORD_SUB_DIVISIBLE_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[an316_fagsub; IN_ELIM_THM;
                 ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING];
    DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `f:B` THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s0:A->bool)`; `subfield_generated l (t0:B->bool)`;
    `k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `P:B->bool`;
    `Q:B->bool`; `P0:B->bool`; `Q0:B->bool`; `f:B`] an316_ascent) THEN
  ASM_SIMP_TAC[IMAGE_I] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t x:B. s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC `ring_carrier (subfield_generated l (t0:B->bool))` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM IMAGE_I] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`subfield_generated l (t0:B->bool)`; `l:B ring`; `I:B->B`]
      RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; I_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let CURVE_PIC0_DIVISIBLE =
  let an316_fragdiv = prove
   (`!c:A frag n.
       ~(n = 0) /\ (!x. (&n:int) divides dest_frag c x)
       ==> ?e. frag_support e SUBSET frag_support c /\ c = frag_cmul (&n) e`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[int_divides]) THEN
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `q:A->int`) THEN
    SUBGOAL_THEN `!x:A. dest_frag c x = &0 <=> (q:A->int) x = &0` ASSUME_TAC
        THENL
     [GEN_TAC THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
      ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
      ALL_TAC] THEN
    EXISTS_TAC `mk_frag(q:A->int)` THEN
    SUBGOAL_THEN `dest_frag(mk_frag(q:A->int)) = q` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM frag_tybij] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[GSYM frag_support; FINITE_FRAG_SUPPORT];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[frag_support; SUBSET; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FRAG_EQ; DEST_FRAG_CMUL; FUN_EQ_THM] THEN
      ASM_REWRITE_TAC[]]) in
  let an317_pair = prove
   (`!k l (h:A->B) n P Q.
       algebraically_closed_field k /\ ring_char k = 0 /\
       field_extension (k,l) h /\
       (?t. t IN ring_carrier l /\ transcendental_over (k,l) h t /\
            finite_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
             I) /\
       curve_over (k,l) h /\ ~(n = 0) /\
       curve_place (k,l) h P /\ curve_place (k,l) h Q
       ==> ?e. e IN group_carrier
                  (free_abelian_group {w | curve_place (k,l) h w}) /\
               curve_divisor_degree (k,l) h e = &0 /\
               frag_sub (frag_sub (frag_of P) (frag_of Q)) (frag_cmul (&n) e)
               IN curve_principal_divisors (k,l) h`,
    REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
    (LABEL_TAC "DEG1") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_over (k,l) (h:A->B)` THEN REWRITE_TAC[curve_over] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_has_principal_divisors (k,l) (h:A->B)` MP_TAC THENL
     [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `P:B->bool`;
                   `Q:B->bool`] CURVE_PLACE_DIFFERENCE_ORD_CONGRUENCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "D")))) THEN
    REWRITE_TAC[curve_has_principal_divisors] THEN
    DISCH_THEN(MP_TAC o SPEC `f:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "O") ASSUME_TAC))) THEN
    ABBREV_TAC `c = frag_sub (frag_sub (frag_of (P:B->bool)) (frag_of Q)) df`
        THEN
    SUBGOAL_THEN
     `frag_support (c:(B->bool)frag) SUBSET {w | curve_place (k,l) (h:A->B) w}`
    ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      MP_TAC(ASSUME `df IN group_carrier
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `frag_support (frag_sub (frag_of (P:B->bool)) (frag_of Q))
                  UNION frag_support (df:(B->bool)frag)` THEN
      REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `frag_support (frag_of (P:B->bool)) UNION
                  frag_support (frag_of (Q:B->bool))` THEN
      REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET; FRAG_SUPPORT_OF; SING_SUBSET;
                  IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. (&n:int) divides dest_frag (c:(B->bool)frag) x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B->bool` THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) x` THENL
       [EXPAND_TAC "c" THEN REWRITE_TAC[DEST_FRAG_SUB] THEN
        USE_THEN "D" (MP_TAC o SPEC `x:B->bool`) THEN
        USE_THEN "O" (MP_TAC o SPEC `x:B->bool`) THEN
        REWRITE_TAC[DEST_FRAG_SUB; ASSUME `curve_place (k,l) (h:A->B) x`] THEN
        DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE;
        SUBGOAL_THEN `dest_frag (c:(B->bool)frag) x = &0` SUBST1_TAC THENL
         [MP_TAC(ASSUME `frag_support (c:(B->bool)frag) SUBSET
                         {w | curve_place (k,l) (h:A->B) w}`) THEN
          REWRITE_TAC[frag_support; SUBSET; IN_ELIM_THM] THEN
          DISCH_THEN(MP_TAC o SPEC `x:B->bool`) THEN
          REWRITE_TAC[ASSUME `~curve_place (k,l) (h:A->B) x`];
          CONV_TAC INTEGER_RULE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:(B->bool)frag`; `n:num`] an316_fragdiv) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "CE"))) THEN
    EXISTS_TAC `e:(B->bool)frag` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `frag_support (c:(B->bool)frag)` THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) c = &0` MP_TAC THENL
       [EXPAND_TAC "c" THEN
        REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF] THEN
        USE_THEN "DEG1" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`);
                      MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) Q`)]) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
        USE_THEN "CE" SUBST1_TAC THEN
        REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_ENTIRE; INT_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `frag_sub (frag_sub (frag_of (P:B->bool)) (frag_of Q))
                 (frag_cmul (&n) e) = df`
      SUBST1_TAC THENL
       [USE_THEN "CE" (SUBST1_TAC o SYM) THEN EXPAND_TAC "c" THEN
        REWRITE_TAC[FRAG_MODULE
         `frag_sub a (frag_sub a b) = (b:(B->bool)frag)`];
        REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[]; EXISTS_TAC `f:B` THEN
                        ASM_REWRITE_TAC[]]]]) in
  let an317_divred = prove
   (`!k l (h:A->B) n P0.
       algebraically_closed_field k /\ ring_char k = 0 /\
       field_extension (k,l) h /\
       (?t. t IN ring_carrier l /\ transcendental_over (k,l) h t /\
            finite_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
             I) /\
       curve_over (k,l) h /\ ~(n = 0) /\ curve_place (k,l) h P0
       ==> !d. frag_support d SUBSET {w | curve_place (k,l) h w}
               ==> ?e. e IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w}) /\
                       curve_divisor_degree (k,l) h e = &0 /\
                       frag_sub
                        (frag_sub d (frag_cmul (curve_divisor_degree (k,l) h d)
                                               (frag_of P0)))
                        (frag_cmul (&n) e)
                       IN curve_principal_divisors (k,l) h`,
    REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_principal_divisors (k,l) (h:A->B) subgroup_of
      free_abelian_group {w | curve_place (k,l) h w}`
    (LABEL_TAC "SG") THENL
     [MATCH_MP_TAC CURVE_PRINCIPAL_DIVISORS_SUBGROUP THEN
      ASM_MESON_TAC[field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. curve_place (k,l) (h:A->B) w ==> curve_place_degree (k,l) h w = 1`
    (LABEL_TAC "DEG1") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_over (k,l) (h:A->B)` THEN REWRITE_TAC[curve_over] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC FRAG_INDUCTION THEN REPEAT CONJ_TAC THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THENL
     [EXISTS_TAC `frag_0:(B->bool)frag` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_0;
                  EMPTY_SUBSET; CURVE_DIVISOR_DEGREE_0] THEN
      REWRITE_TAC[FRAG_MODULE
       `frag_sub (frag_sub frag_0 (frag_cmul (&0) x)) (frag_cmul c frag_0) =
        (frag_0:(B->bool)frag)`] THEN
      USE_THEN "SG" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP];
      X_GEN_TAC `a:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_OF] THEN
      USE_THEN "DEG1" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) a`)]) THEN
      REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) x = (x:(B->bool)frag)`] THEN
      MATCH_MP_TAC an317_pair THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`c1:(B->bool)frag`; `c2:(B->bool)frag`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `e1:(B->bool)frag` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `e2:(B->bool)frag` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `frag_sub e1 e2:(B->bool)frag` THEN
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN ASM_REWRITE_TAC[INT_SUB_REFL]
          THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `(e1:(B->bool)frag) IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
                          THEN
        UNDISCH_TAC `(e2:(B->bool)frag) IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
                          THEN
        REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `frag_support (e1:(B->bool)frag) UNION frag_support e2` THEN
        ASM_REWRITE_TAC[FRAG_SUPPORT_SUB; UNION_SUBSET];
        REWRITE_TAC[FRAG_MODULE
         `frag_sub (frag_sub (frag_sub c1 c2) (frag_cmul (d1 - d2) p))
                   (frag_cmul m (frag_sub e1 e2)) =
          frag_sub (frag_sub (frag_sub c1 (frag_cmul d1 p)) (frag_cmul m e1))
                   (frag_sub (frag_sub c2 (frag_cmul d2 p))
                             (frag_cmul m (e2:(B->bool)frag)))`] THEN
        MP_TAC(ISPECL
         [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
          `curve_principal_divisors (k,l) (h:A->B)`] IN_SUBGROUP_DIV) THEN
        ASM_REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; FRAG_MODULE
         `frag_add x (frag_neg y) = frag_sub x (y:(B->bool)frag)`] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]) in
  let an315_pic0pow = prove
   (`!k l (h:A->B) e n.
       field l /\
       e IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
       curve_divisor_degree (k,l) h e = &0
       ==> group_pow (curve_pic0 (k,l) h)
            (right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) e) n =
           right_coset (free_abelian_group {w | curve_place (k,l) h w})
            (curve_principal_divisors (k,l) h INTER
             {c | curve_divisor_degree (k,l) h c = &0}) (frag_cmul (&n) e)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[curve_pic0] THEN
    REWRITE_TAC[GSYM(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `{d | curve_divisor_degree (k,l) (h:A->B) d = &0}`]
     RIGHT_COSET_SUBGROUP_GENERATED)] THEN
    MP_TAC(ISPECL
     [`subgroup_generated
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        {d | curve_divisor_degree (k,l) h d = &0}`;
      `curve_principal_divisors (k,l) (h:A->B) INTER
       {c | curve_divisor_degree (k,l) h c = &0}`;
      `e:(B->bool)frag`; `n:num`] QUOTIENT_GROUP_POW) THEN
    ASM_SIMP_TAC[CURVE_PIC0_NORMAL; CURVE_DIVISOR_DEGREE_ZERO; IN_ELIM_THM;
                 GROUP_POW_SUBGROUP_GENERATED; FREE_ABELIAN_GROUP_POW]) in
  prove
   (`!k l (h:A->B) (n:num) x.
          algebraically_closed_field k /\ ring_char k = 0 /\
          field_extension (k,l) h /\
          (?t. t IN ring_carrier l /\ transcendental_over (k,l) h t /\
               finite_extension
                (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
                I) /\
          curve_over (k,l) h /\
          ~(n = 0) /\
          x IN group_carrier(curve_pic0 (k,l) h)
          ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                  group_pow (curve_pic0 (k,l) h) y n = x`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `?P0:B->bool. curve_place (k,l) (h:A->B) P0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CURVE_PLACE_EXISTS_FUNCTION_FIELD THEN
    EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `x IN group_carrier(curve_pic0 (k,l) (h:A->B))` THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`; `P0:B->bool`]
    an317_divred) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `D:(B->bool)frag`) THEN
  ANTS_TAC THENL
   [MP_TAC(ASSUME `(D:(B->bool)frag) IN group_carrier
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `E:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
     (curve_principal_divisors (k,l) h INTER
      {c | curve_divisor_degree (k,l) h c = &0}) E` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `E:(B->bool)frag` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `E:(B->bool)frag`;
                 `n:num`] an315_pic0pow) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
  MP_TAC(ISPECL
   [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
    `curve_principal_divisors (k,l) (h:A->B) INTER
     {c | curve_divisor_degree (k,l) h c = &0}`;
    `D:(B->bool)frag`; `frag_cmul (&n) (E:(B->bool)frag)`] RIGHT_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP] THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `frag_support (E:(B->bool)frag)` THEN
    REWRITE_TAC[FRAG_SUPPORT_CMUL] THEN
    MP_TAC(ASSUME `(E:(B->bool)frag) IN group_carrier
      (free_abelian_group {w | curve_place (k,l) (h:A->B) w})`) THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_div; FREE_ABELIAN_GROUP; IN_INTER; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [MP_TAC(ASSUME
     `frag_sub (frag_sub D (frag_cmul (&0) (frag_of P0)))
               (frag_cmul (&n) E) IN curve_principal_divisors (k,l) (h:A->B)`)
                   THEN
    REWRITE_TAC[FRAG_MODULE
     `frag_sub (frag_sub d (frag_cmul (&0) p)) m =
      frag_add d (frag_neg (m:(B->bool)frag))`];
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_NEG;
                CURVE_DIVISOR_DEGREE_CMUL] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let CURVE_PIC0_ZDIVISIBLE = prove
 (`!k l (h:A->B) (n:int) x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?t. t IN ring_carrier l /\ transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\
        ~(n = &0) /\
        x IN group_carrier(curve_pic0 (k,l) h)
        ==> ?y. y IN group_carrier(curve_pic0 (k,l) h) /\
                group_zpow (curve_pic0 (k,l) h) y n = x`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `?y. y IN group_carrier(curve_pic0 (k,l) (h:A->B)) /\
        group_pow (curve_pic0 (k,l) h) y (num_of_int(abs(n:int))) = x`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_DIVISIBLE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS;
                 INT_ABS_ZERO];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_ABS_NUM; INT_ABS_NEG; NUM_OF_INT_OF_NUM])
  THENL
   [W(fun (asl,w) ->
      EXISTS_TAC(mk_var("y",type_of(rand(rand(snd(dest_exists w))))))) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_POW];
    EXISTS_TAC `group_inv (curve_pic0 (k,l) (h:A->B)) y` THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_ZPOW_INV; INT_NEG_NEG] THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The p^n-torsion of Pic0 has p EXP (2 g n) elements.                       *)
(* ------------------------------------------------------------------------- *)

(* Hyps as CURVE_PIC0_PRIME_TORSION_CARD.                                    *)
let CURVE_PIC0_ABEL_JACOBI_CARD_GENUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (x:B) p n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
          l) I /\
        curve_over (k,l) h /\
        curve_has_canonical_divisor (k,l) h /\
        prime p
        ==> {y | y IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) y (p EXP n) =
                 group_id (curve_pic0 (k,l) h)}
            HAS_SIZE p EXP (2 * curve_genus (k,l) h * n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `p EXP (2 * curve_genus (k,l) (h:A->B) * n) =
    (p EXP n) EXP (2 * curve_genus (k,l) h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXP_EXP] THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_AC];
    MATCH_MP_TAC CURVE_PIC0_TORSION_CARD THEN EXISTS_TAC `x:B` THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]]);;

let CURVE_PIC0_PRIME_POWER_TORSION_CARD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        prime p
        ==> {y | y IN group_carrier (curve_pic0 (k,l) h) /\
                 group_pow (curve_pic0 (k,l) h) y (p EXP e) =
                 group_id (curve_pic0 (k,l) h)}
            HAS_SIZE p EXP (2 * curve_genus (k,l) h * e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CHAR0_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p EXP e = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_canonical_divisor (k:A ring,l:B ring) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p EXP (2 * curve_genus (k:A ring,l:B ring) h * e) =
    (p EXP e) EXP (2 * curve_genus (k,l) h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXP_EXP] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PIC0_TORSION_CARD THEN
  EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]);;
