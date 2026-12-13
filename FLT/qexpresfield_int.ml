(* ========================================================================= *)
(* Integral forms for the base change of the q-expansion function field.     *)
(* For a field L with an algebra map h from Q, every f in the base change    *)
(* to L((q)) of qexp_function_field_c rational_field G is a quotient r / s   *)
(* of Laurent series whose coefficients lie in the Z-span of one finite      *)
(* subset of L; given a valuation subring v of L, a nonzero f satisfies      *)
(* f * y0 = c * x0 with c a nonzero constant and x0, y0 primitive series     *)
(* over v (all coefficients in v, one of them a unit of v).                  *)
(*                                                                           *)
(* General lemmas on Z-spans (additive subgroups generated) of products and  *)
(* integers.                                                                 *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is          *)
(* restored as the last line.                                                *)
(* ========================================================================= *)

let qexpresfield_int_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/completion.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/complex_conjugation.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/sunits.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/inertia_generators.ml";;
needs "ANT/discriminant_compositum.ml";;
needs "ANT/hermite.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/roots_of_unity.ml";;
needs "ANT/quadratic_units.ml";;
needs "ANT/stickelberger.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/sunit_rank.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/hilbert_formula.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/frobenius_density.ml";;
needs "ANT/make.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/representations.ml";;
needs "Library/rational_field.ml";;
needs "Elliptic/elliptic_base.ml";;
needs "Elliptic/algebra.ml";;
needs "Elliptic/ecgroup.ml";;
needs "Elliptic/polytop.ml";;
needs "Elliptic/ratheight.ml";;
needs "Elliptic/echeight.ml";;
needs "Elliptic/ecmorph.ml";;
needs "Elliptic/hasse.ml";;
needs "Elliptic/eccomp.ml";;
needs "Elliptic/ecend.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "FLT/valuationext.ml";;
needs "FLT/modcurve_x1.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Z-spans: in a ring, a product of an element of the additive subgroup      *)
(* generated by s and one of that generated by t lies in the additive        *)
(* subgroup generated by the products of elements of s and t.                *)
(* ------------------------------------------------------------------------- *)

let RING_ADDITIVE_SUBGROUP_GENERATED_MUL = prove
 (`!(r:A ring) s t a b.
        s SUBSET ring_carrier r /\ t SUBSET ring_carrier r /\
        a IN group_carrier(subgroup_generated (ring_additive_group r) s) /\
        b IN group_carrier(subgroup_generated (ring_additive_group r) t)
        ==> ring_mul r a b IN
            group_carrier(subgroup_generated (ring_additive_group r)
                          {ring_mul r x y | x IN s /\ y IN t})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = {ring_mul r x y | (x:A) IN s /\ y IN t}` THEN
  ABBREV_TAC
   `H = group_carrier(subgroup_generated (ring_additive_group r) (P:A->
     bool))` THEN
  SUBGOAL_THEN `H subgroup_of ring_additive_group(r:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:A->bool) SUBSET H` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET;
      FORALL_IN_GSPEC] THEN
    ASM_MESON_TAC[RING_MUL; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 r IN H /\ (!x:A. x IN H ==> ring_neg r x IN H) /\
    (!x y. x IN H /\ y IN H ==> ring_add r x y IN H) /\
    H SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `H subgroup_of ring_additive_group(r:A ring)` THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_additive_group(r:A ring)`; `t:A->bool`]
      SUBGROUP_SUBGROUP_GENERATED) THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN s
          ==> !y. y IN group_carrier(subgroup_generated
                                      (ring_additive_group r) t)
                  ==> ring_mul r x y IN H`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_additive_group(r:A ring)`;
                   `{y:A | y IN ring_carrier r /\ ring_mul r x y IN H}`;
                   `t:A->bool`] SUBGROUP_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
        DISCH_TAC THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        UNDISCH_TAC `(P:A->bool) SUBSET H` THEN EXPAND_TAC "P" THEN
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SMT_TAC[];
        REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL_RZERO;
                     RING_MUL_RNEG; RING_ADD_LDISTRIB]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_additive_group(r:A ring)`;
                 `{x:A | x IN ring_carrier r /\ ring_mul r x b IN H}`;
                 `s:A->bool`] SUBGROUP_GENERATED_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL_LZERO;
                   RING_MUL_LNEG; RING_ADD_RDISTRIB]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every integer multiple ring_of_int r n of the unit lies in the additive   *)
(* subgroup generated by ring_1 r.                                           *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INT_IN_ADDITIVE_SUBGROUP_GENERATED = prove
 (`!(r:A ring) n.
        ring_of_int r n IN
        group_carrier(subgroup_generated (ring_additive_group r) {ring_1 r})`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `H = group_carrier(subgroup_generated (ring_additive_group r)
                       {ring_1 r:A})` THEN
  SUBGOAL_THEN
   `ring_0 r IN H /\ (!x:A. x IN H ==> ring_neg r x IN H) /\
    (!x y. x IN H /\ y IN H ==> ring_add r x y IN H) /\ ring_1 r IN H`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_additive_group(r:A ring)`; `{ring_1 r:A}`]
      SUBGROUP_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN EXPAND_TAC "H" THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; IN_SING; SING_SUBSET; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_of_num r m IN (H:A->bool)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ring_of_num]; ALL_TAC] THEN
  SPEC_TAC(`n:int`,`n:int`) THEN
  ASM_SIMP_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Laurent products and Z-spans: if all coefficients of z and w lie in the   *)
(* additive subgroups generated by s and t, all coefficients of z * w lie    *)
(* in the additive subgroup generated by the products x * y, x in s and      *)
(* y in t.                                                                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_MUL_IN_ADDITIVE_SUBGROUP_GENERATED = prove
 (`!(k:A ring) s t z w.
        field k /\ s SUBSET ring_carrier k /\ t SUBSET ring_carrier k /\
        z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        (!i. laurent_coeff k i z IN
             group_carrier(subgroup_generated (ring_additive_group k) s)) /\
        (!i. laurent_coeff k i w IN
             group_carrier(subgroup_generated (ring_additive_group k) t))
        ==> !i. laurent_coeff k i (ring_mul (laurent_field k) z w) IN
                group_carrier(subgroup_generated (ring_additive_group k)
                               {ring_mul k x y | x IN s /\ y IN t})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b2:int`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:int`) THEN
  ABBREV_TAC `N = num_of_int(abs b1 + abs b2)` THEN
  SUBGOAL_THEN `--(&N:int) <= b1 /\ --(&N:int) <= b2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_LE_ADD; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`;
                 `w:((1->num)->A)#((1->num)->A)->bool`; `N:num`; `i:int`]
    LAURENT_COEFF_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INT_LTE_TRANS]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `H = group_carrier(subgroup_generated (ring_additive_group k)
                   {ring_mul k x y | (x:A) IN s /\ y IN t})` THEN
  MP_TAC(ISPECL [`ring_additive_group(k:A ring)`;
                 `{ring_mul k x y | (x:A) IN s /\ y IN t}`]
    SUBGROUP_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`k:A ring`; `\x:A. x IN H`] RING_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `j:int` THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
  MATCH_MP_TAC RING_ADDITIVE_SUBGROUP_GENERATED_MUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a valuation subring v of L and a nonzero c with t / c in v for all    *)
(* t in s, also x / c lies in v for x in the Z-span of s.                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_DIV_IN_OF_SUBGROUP_GENERATED = prove
 (`!(L:A ring) v s c x.
        valuation_subring L v /\ s SUBSET ring_carrier L /\
        c IN ring_carrier L /\ ~(c = ring_0 L) /\
        (!t. t IN s ==> ring_div L t c IN v) /\
        x IN group_carrier(subgroup_generated (ring_additive_group L) s)
        ==> ring_div L x c IN v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring; subring_of] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group(L:A ring)`;
                 `{y:A | y IN ring_carrier L /\ ring_div L y c IN v}`;
                 `s:A->bool`] SUBGROUP_GENERATED_MINIMAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[] THEN REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL_LZERO; RING_MUL_LNEG;
                 RING_ADD_RDISTRIB; RING_INV];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Primitive scaling: a nonzero Laurent series over L with coefficients in   *)
(* the Z-span of a finite s has a nonzero constant c such that all           *)
(* coefficients of x / c lie in v and one of them is a unit of v.            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EXISTS_PRIMITIVE_SCALING = prove
 (`!(L:A ring) v x s.
        valuation_subring L v /\
        x IN ring_carrier(laurent_field L) /\
        ~(x = ring_0(laurent_field L)) /\
        FINITE s /\ s SUBSET ring_carrier L /\
        (!n. laurent_coeff L n x IN
             group_carrier(subgroup_generated (ring_additive_group L) s))
        ==> ?c. c IN ring_carrier L /\ ~(c = ring_0 L) /\
                (!n. ring_div L (laurent_coeff L n x) c IN v) /\
                ?n0. laurent_coeff L n0 x = c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(L:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC `G = ring_additive_group(L:A ring)` THEN
  ABBREV_TAC `N = IMAGE (\n. laurent_coeff (L:A ring) n x) (:int)` THEN
  SUBGOAL_THEN `group_carrier(G:A group) = ring_carrier L` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:A group)` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `N SUBSET group_carrier(subgroup_generated (G:A group) s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `N SUBSET group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET_TRANS; SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->bool`;
                 `group_carrier(subgroup_generated (G:A group) N)`]
    FINITELY_GENERATED_ABELIAN_SUBGROUP_EXPLICIT) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                  SUBGROUP_SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_SUBGROUP_GENERATED]
    THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(subgroup_generated (G:A group) N)
        ==> ?u. FINITE u /\ u SUBSET N /\
                y IN group_carrier(subgroup_generated G u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:A` THEN STRIP_TAC THEN EXISTS_TAC `{y:A}` THEN
      ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
      MATCH_MP_TAC(SET_RULE `{y:A} SUBSET s ==> y IN s`) THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[SING_SUBSET];
      EXISTS_TAC `{}:A->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
      MESON_TAC[GROUP_ID; SUBGROUP_GENERATED];
      X_GEN_TAC `y:A` THEN MATCH_MP_TAC MONO_EXISTS THEN
      MESON_TAC[GROUP_INV; SUBGROUP_GENERATED];
      MAP_EVERY X_GEN_TAC [`y:A`; `z:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u1:A->bool` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `u2:A->bool` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `u1 UNION u2:A->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
      MP_TAC(ISPECL [`G:A group`; `u1:A->bool`; `u1 UNION u2:A->bool`]
        SUBGROUP_GENERATED_MONO) THEN
      MP_TAC(ISPECL [`G:A group`; `u2:A->bool`; `u1 UNION u2:A->bool`]
        SUBGROUP_GENERATED_MONO) THEN
      REWRITE_TAC[SUBSET_UNION; SUBSET] THEN
      ASM_SMT_TAC[GROUP_MUL; SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t'. FINITE t'
         ==> t' SUBSET group_carrier(subgroup_generated (G:A group) N)
             ==> ?u. FINITE u /\ u SUBSET N /\
                     t' SUBSET group_carrier(subgroup_generated G u)`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `{}:A->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET];
      MAP_EVERY X_GEN_TAC [`y:A`; `t1:A->bool`] THEN
      REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u1:A->bool` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u2:A->bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `u1 UNION u2:A->bool` THEN
      ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; INSERT_SUBSET] THEN
      MP_TAC(ISPECL [`G:A group`; `u1:A->bool`; `u1 UNION u2:A->bool`]
        SUBGROUP_GENERATED_MONO) THEN
      MP_TAC(ISPECL [`G:A group`; `u2:A->bool`; `u1 UNION u2:A->bool`]
        SUBGROUP_GENERATED_MONO) THEN
      REWRITE_TAC[SUBSET_UNION] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `t:A->bool`]
      SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. laurent_coeff L n x IN
        group_carrier(subgroup_generated (G:A group) u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:int` THEN
    SUBGOAL_THEN
     `group_carrier(subgroup_generated (G:A group) t) SUBSET
      group_carrier(subgroup_generated G u)`
    MP_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(y:A) IN s ==> s SUBSET t ==> y IN t`) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
             SUBGROUP_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`G:A group`; `N:A->bool`]
      SUBGROUP_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(y:A) IN s ==> s SUBSET t ==> y IN t`) THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n1. ~(laurent_coeff L n1 x = ring_0 (L:A ring))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM; CONTRAPOS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `L:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LRF_COEFF_0; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `v:A->bool`;
                 `{y:A | y IN u /\ ~(y = ring_0 L)}`]
    VALUATION_SUBRING_FINITE_MINIMUM) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[SUBSET]] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(MP_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPEC `G:A group` TRIVIAL_SUBGROUP_OF) THEN
    SUBGOAL_THEN `group_id(G:A group) = ring_0 L` SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[RING_ADDITIVE_GROUP]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `{ring_0 L:A}`; `u:A->bool`]
      SUBGROUP_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_SING] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:int` THEN
    MATCH_MP_TAC VALUATION_SUBRING_DIV_IN_OF_SUBGROUP_GENERATED THEN
    EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET_TRANS];
      ASM_SMT_TAC[SUBSET];
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `y = ring_0(L:A ring)` THENL
       [ASM_REWRITE_TAC[ring_div] THEN
        ASM_SMT_TAC[RING_MUL_LZERO; RING_INV; valuation_subring; subring_of;
                      SUBSET];
        ASM_SMT_TAC[]]];
    UNDISCH_TAC `(a:A) IN u` THEN UNDISCH_TAC `u SUBSET (N:A->bool)` THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[SUBSET; IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Primitive form: such a series is c * x0 with c a nonzero constant and     *)
(* x0 a series with coefficients in v, one of them a unit of v.              *)
(* ------------------------------------------------------------------------- *)

let LAURENT_EXISTS_PRIMITIVE_FORM =
  let xri_cmulb = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) n i.
     field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k) /\
     (!j. j < --(&n) ==> laurent_coeff k j z = ring_0 k)
     ==> laurent_coeff k i (ring_mul (laurent_field k) (laurent_const k c) z) =
         ring_mul k c (laurent_coeff k i z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zb"))))
     THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  SUBGOAL_THEN `!j. j < --(&n) ==> laurent_coeff k j (laurent_const k (c:A)) =
    ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `j < --(&n):int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `laurent_const k (c:A)`;
                 `z:((1->num)->A)#((1->num)->A)->bool`; `n:num`; `i:int`]
        LAURENT_COEFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN
    SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (k:A ring) {j:int | --(&n) <= j /\ j <= i + &n}
      (\j. if j = &0 then ring_mul k (c:A) (laurent_coeff k i
        (z:((1->num)->A)#((1->num)->A)->bool)) else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "zb" (MP_TAC o SPEC `i:int`) THEN
    ANTS_TAC THENL
     [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_MUL; LAURENT_COEFF_IN_CARRIER]
       THEN
      INT_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]) in
  let xri_cmul = prove
   (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
       field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
       ==> laurent_coeff k i (ring_mul (laurent_field k) (laurent_const k c)
         z) =
           ring_mul k c (laurent_coeff k i z)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_COEFF_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    MATCH_MP_TAC xri_cmulb THEN EXISTS_TAC `num_of_int(abs
        b)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    INT_ARITH_TAC) in
  prove
   (`!(L:A ring) v x s.
        valuation_subring L v /\
        x IN ring_carrier(laurent_field L) /\
        ~(x = ring_0(laurent_field L)) /\
        FINITE s /\ s SUBSET ring_carrier L /\
        (!n. laurent_coeff L n x IN
             group_carrier(subgroup_generated (ring_additive_group L) s))
        ==> ?c x0. c IN ring_carrier L /\ ~(c = ring_0 L) /\
                   x0 IN ring_carrier(laurent_field L) /\
                   (!n. laurent_coeff L n x0 IN v) /\
                   (?n. ring_unit (subring_generated L v)
                                  (laurent_coeff L n x0)) /\
                   x = ring_mul (laurent_field L) (laurent_const L c) x0`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LAURENT_EXISTS_PRIMITIVE_SCALING) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `field(L:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `(v:A->bool) subring_of L` ASSUME_TAC THENL
     [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv L (c:A) IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`c:A`; `ring_mul (laurent_field (L:A ring))
        (laurent_const L (ring_inv L (c:A))) x`] THEN
    ASM_SIMP_TAC[RING_MUL; LAURENT_CONST; xri_cmul] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:int` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:int` o check (is_forall o concl)) THEN
      REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_SYM; LAURENT_COEFF_IN_CARRIER];
      EXISTS_TAC `n0:int` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul L (ring_inv L c) (c:A) = ring_1 L`
      SUBST1_TAC THENL [ASM_MESON_TAC[FIELD_MUL_LINV]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_1 L = ring_1(subring_generated L (v:A->bool))`
      SUBST1_TAC THENL
       [REWRITE_TAC[SUBRING_GENERATED]; REWRITE_TAC[RING_UNIT_1]];
      MATCH_MP_TAC(ISPEC `L:A ring` LAURENT_COEFF_EQ) THEN
      ASM_SIMP_TAC[RING_MUL; LAURENT_CONST; xri_cmul; LAURENT_COEFF_IN_CARRIER;
                   RING_MUL_ASSOC] THEN
      SUBGOAL_THEN `ring_mul L c (ring_inv L c) = ring_1 (L:A ring)`
      SUBST1_TAC THENL
       [ASM_MESON_TAC[FIELD_MUL_RINV];
        ASM_SIMP_TAC[RING_MUL_LID; LAURENT_COEFF_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* Every f in the base change to L((q)) of the q-expansion function field    *)
(* of G over Q satisfies f * s = r with r, s Laurent series, s nonzero,      *)
(* whose coefficients lie in the Z-span of one finite subset of L.           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C_FINITE_COEFF_SPAN =
  let xr4_span = prove
 (`!(L:B ring) t.
     ring_0 L IN group_carrier(subgroup_generated (ring_additive_group L) t) /\
     (!x. x IN group_carrier(subgroup_generated (ring_additive_group L) t)
          ==> ring_neg L x IN
              group_carrier(subgroup_generated (ring_additive_group L) t)) /\
     (!x y. x IN group_carrier(subgroup_generated (ring_additive_group L) t) /\
            y IN group_carrier(subgroup_generated (ring_additive_group L) t)
            ==> ring_add L x y IN
                group_carrier(subgroup_generated (ring_additive_group L) t))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group(L:B ring)`; `t:B->bool`]
    SUBGROUP_SUBGROUP_GENERATED) THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]) in
  let xr4_mono = prove
 (`!(L:B ring) t u x.
     t SUBSET u /\
     x IN group_carrier(subgroup_generated (ring_additive_group L) t)
     ==> x IN group_carrier(subgroup_generated (ring_additive_group L) u)`,
  MESON_TAC[SUBGROUP_GENERATED_MONO; SUBSET]) in
  let xr4_fin = prove
 (`!(L:B ring) u.
     FINITE u /\ u SUBSET ring_carrier L
     ==> FINITE(u UNION {ring_mul L a b | a IN u /\ b IN u}) /\
         (u UNION {ring_mul L a b | a IN u /\ b IN u}) SUBSET ring_carrier L`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[UNION_SUBSET] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_MESON_TAC[RING_MUL;
      SUBSET]]) in
  let xr4_prod = prove
 (`!(L:B ring) u z w.
     field L /\ u SUBSET ring_carrier L /\
     z IN ring_carrier(laurent_field L) /\ w IN ring_carrier(laurent_field L) /\
     (!n. laurent_coeff L n z IN
          group_carrier(subgroup_generated (ring_additive_group L) u)) /\
     (!n. laurent_coeff L n w IN
          group_carrier(subgroup_generated (ring_additive_group L) u))
     ==> !n. laurent_coeff L n (ring_mul (laurent_field L) z w) IN
             group_carrier(subgroup_generated (ring_additive_group L)
                            (u UNION {ring_mul L a b | a IN u /\ b IN u}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:int` THEN
  MATCH_MP_TAC xr4_mono THEN
  EXISTS_TAC `{ring_mul L a b | (a:B) IN u /\ b IN u}` THEN
  REWRITE_TAC[SUBSET_UNION] THEN
  MP_TAC(ISPECL [`L:B ring`; `u:B->bool`; `u:B->bool`;
                 `z:((1->num)->B)#((1->num)->B)->bool`;
                 `w:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFF_MUL_IN_ADDITIVE_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in
  let xr4_prodn = REWRITE_RULE[RIGHT_IMP_FORALL_THM] xr4_prod in
  let xr4_int = prove
 (`!(L:B ring) p n.
     field L
     ==> laurent_coeff L n (int_series_c L p) IN
         group_carrier(subgroup_generated (ring_additive_group L) {ring_1 L})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
  SUBGOAL_THEN
   `(\m:1->num. ring_of_int (L:B ring) ((p:(1->num)->int) m)) IN
    ring_carrier(powser_ring L (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; RING_OF_INT;
                SUBSET_UNIV; INFINITE] THEN
    MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COEFF; RING_OF_INT_IN_ADDITIVE_SUBGROUP_GENERATED; xr4_span]) in
  let xr4_const = prove
 (`!(L:B ring) c n.
     field L /\ c IN ring_carrier L
     ==> laurent_coeff L n (laurent_const L c) IN
         group_carrier(subgroup_generated (ring_additive_group L) {c})`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_CONST] THEN
  COND_CASES_TAC THEN REWRITE_TAC[xr4_span] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; IN_SING; SING_SUBSET]) in
  let xr4_ra = RING_RULE
 `ring_mul (r:A ring) (ring_add r a b) (ring_mul r c d) =
  ring_add r (ring_mul r (ring_mul r a c) d) (ring_mul r (ring_mul r b d) c)` in
  let xr4_rm = RING_RULE
 `ring_mul (r:A ring) (ring_mul r a b) (ring_mul r c d) =
  ring_mul r (ring_mul r a c) (ring_mul r b d)` in
  prove
   (`!(L:B ring) (h:real->B) G f.
     field L /\ ring_homomorphism(rational_field,L) h /\
     f IN ring_carrier(laurent_base_change (rational_field,L) h
                        (qexp_function_field_c rational_field G))
     ==> ?r s t. FINITE t /\ t SUBSET ring_carrier L /\
                 r IN ring_carrier(laurent_field L) /\
                 s IN ring_carrier(laurent_field L) /\
                 ~(s = ring_0(laurent_field L)) /\
                 (!n. laurent_coeff L n r IN
                      group_carrier(subgroup_generated
                                     (ring_additive_group L) t)) /\
                 (!n. laurent_coeff L n s IN
                      group_carrier(subgroup_generated
                                     (ring_additive_group L) t)) /\
                 ring_mul (laurent_field L) f s = r`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(laurent_field(L:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. laurent_coeff L n (ring_1(laurent_field L)) IN
          group_carrier(subgroup_generated (ring_additive_group L)
                         {ring_1(L:B ring)})`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(laurent_field L) = laurent_const L (ring_1(L:B ring))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_1];
        ASM_SIMP_TAC[xr4_const; RING_1]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `f IN ring_carrier(laurent_base_change (rational_field,L:B ring) h
                          (qexp_function_field_c rational_field G))` THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ABBREV_TAC
     `Q = {x | x IN ring_carrier(laurent_field L) /\
               ?r s t. FINITE t /\ t SUBSET ring_carrier(L:B ring) /\
                       r IN ring_carrier(laurent_field L) /\
                       s IN ring_carrier(laurent_field L) /\
                       ~(s = ring_0(laurent_field L)) /\
                       (!n. laurent_coeff L n r IN
                            group_carrier(subgroup_generated
                                           (ring_additive_group L) t)) /\
                       (!n. laurent_coeff L n s IN
                            group_carrier(subgroup_generated
                                           (ring_additive_group L) t)) /\
                       ring_mul (laurent_field L) x s = r}` THEN
    SUBGOAL_THEN `Q SUBSET ring_carrier(laurent_field(L:B ring))` ASSUME_TAC
    THENL [EXPAND_TAC "Q" THEN SIMP_TAC[SUBSET; IN_ELIM_THM]; ALL_TAC] THEN
    (* constants *)
    SUBGOAL_THEN `!c. c IN ring_carrier L ==> laurent_const (L:B ring) c IN Q`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!n. laurent_coeff L n (laurent_const L c) IN
            group_carrier(subgroup_generated (ring_additive_group L)
                           {c:B, ring_1 L}) /\
            laurent_coeff L n (ring_1(laurent_field L)) IN
            group_carrier(subgroup_generated (ring_additive_group L)
                           {c:B, ring_1 L})`
      MP_TAC THENL
       [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC xr4_mono THENL
         [EXISTS_TAC `{c:B}` THEN ASM_SIMP_TAC[xr4_const] THEN SET_TAC[];
          EXISTS_TAC `{ring_1 L:B}` THEN ASM_REWRITE_TAC[] THEN SET_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
      EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[LAURENT_CONST] THEN
      MAP_EVERY EXISTS_TAC
       [`laurent_const (L:B ring) c`; `ring_1(laurent_field(L:B ring))`;
        `{c:B, ring_1 L}`] THEN
      ASM_SIMP_TAC[LAURENT_CONST; RING_1; RING_MUL_RID; FINITE_INSERT;
                   FINITE_EMPTY; INSERT_SUBSET; EMPTY_SUBSET; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    (* ratios of integral series *)
    SUBGOAL_THEN `!x. x IN int_form_ratios_c (L:B ring) G ==> x IN Q`
    ASSUME_TAC THENL
     [REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f1:complex->complex`
       (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN
        `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
         STRIP_ASSUME_TAC))))) THEN
      SUBGOAL_THEN
       `!p. int_series_c (L:B ring) p IN ring_carrier(laurent_field L)`
      ASSUME_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
        SUBGOAL_THEN
         `(\m:1->num. ring_of_int (L:B ring) ((p:(1->num)->int) m)) IN
          ring_carrier(powser_ring L (:1))`
        ASSUME_TAC THENL
         [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; RING_OF_INT;
                      SUBSET_UNIV; INFINITE] THEN
          MESON_TAC[HAS_SIZE_1; HAS_SIZE; FINITE_SUBSET; SUBSET_UNIV];
          ASM_SIMP_TAC[LRF_EMBED; LAURENT_FIELD]];
        ALL_TAC] THEN
      EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_DIV] THEN
      MAP_EVERY EXISTS_TAC
       [`int_series_c (L:B ring) pf`; `int_series_c (L:B ring) pg`;
        `{ring_1(L:B ring)}`] THEN
      ASM_SIMP_TAC[xr4_int; FINITE_SING; SING_SUBSET; RING_1] THEN
      ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                   FIELD_UNIT; RING_MUL_RID];
      ALL_TAC] THEN
    (* zero and one *)
    SUBGOAL_THEN
     `ring_0(laurent_field L) IN Q /\ ring_1(laurent_field(L:B ring)) IN Q`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_0; RING_1] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`ring_0(laurent_field(L:B ring))`; `ring_1(laurent_field(L:B ring))`;
          `{ring_1(L:B ring)}`];
        MAP_EVERY EXISTS_TAC
         [`ring_1(laurent_field(L:B ring))`; `ring_1(laurent_field(L:B ring))`;
          `{ring_1(L:B ring)}`]] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_LID; FINITE_SING;
                   SING_SUBSET; FIELD_NONTRIVIAL; LRF_COEFF_0; xr4_span];
      ALL_TAC] THEN
    (* negation *)
    SUBGOAL_THEN `!x. x IN Q ==> ring_neg (laurent_field(L:B ring)) x IN Q`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN EXPAND_TAC "Q"
       THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:((1->num)->B)#
        ((1->num)->B)->bool`
       (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
         `t:B->bool` STRIP_ASSUME_TAC)))) THEN
      ASM_SIMP_TAC[RING_NEG] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_neg (laurent_field L) (r:((1->num)->B)#((1->num)->B)->bool)`;
         `s:((1->num)->B)#((1->num)->B)->bool`; `t:B->bool`] THEN
      ASM_SIMP_TAC[RING_NEG; LAURENT_COEFF_NEG; xr4_span; RING_MUL_LNEG];
      ALL_TAC] THEN
    (* sums and products *)
    SUBGOAL_THEN
     `!x y. x IN Q /\ y IN Q
            ==> ring_add (laurent_field(L:B ring)) x y IN Q /\
                ring_mul (laurent_field(L:B ring)) x y IN Q`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x1:((1->num)->B)#((1->num)->B)->bool`; `x2:((1->
       num)->B)#((1->num)->B)->bool`] THEN
      EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r1:((1->num)->B)#((1->num)->
         B)->bool`
         (X_CHOOSE_THEN `s1:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
           `t1:B->bool`
           STRIP_ASSUME_TAC))))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r2:((1->num)->B)#((1->num)->
         B)->bool`
         (X_CHOOSE_THEN `s2:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
           `t2:B->bool`
           STRIP_ASSUME_TAC))))) THEN
      SUBGOAL_THEN
       `(!n. laurent_coeff L n r1 IN
             group_carrier(subgroup_generated (ring_additive_group L)
                            ((t1:B->bool) UNION t2))) /\
        (!n. laurent_coeff L n s1 IN
             group_carrier(subgroup_generated (ring_additive_group L)
                            ((t1:B->bool) UNION t2))) /\
        (!n. laurent_coeff L n r2 IN
             group_carrier(subgroup_generated (ring_additive_group L)
                            ((t1:B->bool) UNION t2))) /\
        (!n. laurent_coeff L n s2 IN
             group_carrier(subgroup_generated (ring_additive_group L)
                            ((t1:B->bool) UNION t2)))`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC xr4_mono THENL
         [EXISTS_TAC `t1:B->bool`; EXISTS_TAC `t1:B->bool`;
          EXISTS_TAC `t2:B->bool`; EXISTS_TAC `t2:B->bool`] THEN
        ASM_REWRITE_TAC[SUBSET_UNION];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`L:B ring`; `(t1:B->bool) UNION t2`] xr4_fin) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET]; STRIP_TAC]
        THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`ring_add (laurent_field L) (ring_mul (laurent_field L) r1 s2)
                    (ring_mul (laurent_field(L:B ring)) r2 s1)`;
          `ring_mul (laurent_field(L:B ring)) s1 s2`;
          `((t1:B->bool) UNION t2) UNION
           {ring_mul L a b | a IN (t1:B->bool) UNION t2 /\ b IN t1 UNION t2}`]
        THEN REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_ADD; RING_MUL; LAURENT_COEFF_ADD; FIELD_MUL_EQ_0;
                       xr4_prodn; xr4_span; UNION_SUBSET];
          MAP_EVERY EXPAND_TAC ["r1"; "r2"] THEN
          MATCH_MP_TAC xr4_ra THEN ASM_REWRITE_TAC[]];
        MAP_EVERY EXISTS_TAC
         [`ring_mul (laurent_field(L:B ring)) r1 r2`;
          `ring_mul (laurent_field(L:B ring)) s1 s2`;
          `((t1:B->bool) UNION t2) UNION
           {ring_mul L a b | a IN (t1:B->bool) UNION t2 /\ b IN t1 UNION t2}`]
        THEN REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; xr4_prodn; UNION_SUBSET];
          MAP_EVERY EXPAND_TAC ["r1"; "r2"] THEN
          MATCH_MP_TAC xr4_rm THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    (* inverses *)
    SUBGOAL_THEN `!x. x IN Q ==> ring_inv (laurent_field(L:B ring)) x IN Q`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
      ASM_CASES_TAC `x = ring_0(laurent_field(L:B ring))` THENL
       [ASM_REWRITE_TAC[RING_INV_0]; ALL_TAC] THEN
      EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:((1->num)->B)#
        ((1->num)->B)->bool`
       (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
         `t:B->bool` STRIP_ASSUME_TAC)))) THEN
      ASM_SIMP_TAC[RING_INV] THEN
      MAP_EVERY EXISTS_TAC [`s:((1->num)->B)#((1->num)->B)->bool`; `r:((1->
        num)->B)#((1->num)->B)->bool`; `t:B->bool`] THEN
      REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "r" THEN ASM_SIMP_TAC[FIELD_MUL_EQ_0];
        EXPAND_TAC "r" THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; FIELD_UNIT;
                     RING_MUL_LID]];
      ALL_TAC] THEN
    SUBGOAL_THEN `Q subfield_of laurent_field(L:B ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[subring_of] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_field(L:B ring)`; `Q:(((1->num)->B)#((1->num)->B)->
      bool)->bool`;
                   `IMAGE (laurent_const L) (ring_carrier L) UNION
                    int_form_ratios_c (L:B ring) G`]
      SUBFIELD_GENERATED_MINIMAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[SUBSET] th))) THEN
    EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* Fraction form over a valuation subring v of L: a nonzero such f has       *)
(* f * y0 = c * x0 with c a nonzero constant and x0, y0 primitive series     *)
(* over v (coefficients in v, one coefficient a unit of v).                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C_FRAC_FORM =
  let xr5_id1 = RING_RULE
 `ring_mul (r:A ring) (ring_mul r a b) c = ring_mul r a (ring_mul r c b)` in
  let xr5_id2 = RING_RULE
 `ring_mul (r:A ring) (ring_mul r a c) b = ring_mul r (ring_mul r a b) c` in
  prove
   (`!(L:B ring) (h:real->B) v G f.
     valuation_subring L v /\ ring_homomorphism(rational_field,L) h /\
     f IN ring_carrier(laurent_base_change (rational_field,L) h
                        (qexp_function_field_c rational_field G)) /\
     ~(f = ring_0(laurent_field L))
     ==> ?c x0 y0.
           c IN ring_carrier L /\ ~(c = ring_0 L) /\
           x0 IN ring_carrier(laurent_field L) /\
           (!n. laurent_coeff L n x0 IN v) /\
           (?n. ring_unit (subring_generated L v) (laurent_coeff L n x0)) /\
           y0 IN ring_carrier(laurent_field L) /\
           (!n. laurent_coeff L n y0 IN v) /\
           (?n. ring_unit (subring_generated L v) (laurent_coeff L n y0)) /\
           ring_mul (laurent_field L) f y0 =
           ring_mul (laurent_field L) (laurent_const L c) x0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field(L:B ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `field(laurent_field(L:B ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `f IN ring_carrier(laurent_field(L:B ring))` ASSUME_TAC THENL
     [UNDISCH_TAC
       `f IN ring_carrier(laurent_base_change (rational_field,L:B ring) h
                            (qexp_function_field_c rational_field G))` THEN
      ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                   QEXP_FUNCTION_FIELD_C] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `h:real->B`; `G:mat2->bool`; `f:((1->num)->B)#
      ((1->num)->B)->bool`]
      LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C_FINITE_COEFF_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
      (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
      (X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `~(r = ring_0(laurent_field(L:B ring)))` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `r:((1->num)->B)#((1->num)->B)->
      bool`; `t:B->bool`]
      LAURENT_EXISTS_PRIMITIVE_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cr:B` (X_CHOOSE_THEN `xr:((1->num)->B)#((1->
      num)->B)->bool`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`L:B ring`; `v:B->bool`; `s:((1->num)->B)#((1->num)->B)->
      bool`; `t:B->bool`]
      LAURENT_EXISTS_PRIMITIVE_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs:B` (X_CHOOSE_THEN `xs:((1->num)->B)#((1->
      num)->B)->bool`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_div L cr cs:B`; `xr:((1->num)->B)#((1->num)->
      B)->bool`; `xs:((1->num)->B)#((1->num)->B)->bool`] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; ring_div; FIELD_MUL_EQ_0; RING_INV;
                   FIELD_INV_EQ_0] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul L (ring_div L cr cs) cs = (cr:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                   FIELD_UNIT; RING_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field L) (laurent_const L (ring_div L cr cs))
               (laurent_const L cs) = laurent_const L (cr:B)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [SYM th]) THEN
      ASM_SMT_TAC[LAURENT_CONST; RING_HOMOMORPHISM_MUL; RING_DIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(laurent_const L cs = ring_0(laurent_field(L:B ring)))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (L:B ring) (&0)`) THEN
      ASM_SIMP_TAC[LAURENT_CONST; LRF_COEFF_0];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `laurent_field(L:B ring)`
      INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
    EXISTS_TAC `laurent_const L (cs:B)` THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; LAURENT_CONST;
                   RING_DIV];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (laurent_field L) (laurent_const L cr) (xr:((1->num)->B)#((1->
       num)->B)->bool)` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_mul (laurent_field L) f (s:((1->num)->B)#((1->
       num)->B)->bool)` THEN
      CONJ_TAC THENL
       [SUBST1_TAC(ASSUME
         `s = ring_mul (laurent_field L) (laurent_const L cs) (xs:((1->num)->
           B)#((1->num)->B)->bool)`) THEN
        MATCH_MP_TAC xr5_id1 THEN ASM_SIMP_TAC[LAURENT_CONST];
        ASM_SMT_TAC[]];
      TRANS_TAC EQ_TRANS
       `ring_mul (laurent_field L)
          (ring_mul (laurent_field L) (laurent_const L (ring_div L cr cs))
                    (laurent_const L cs)) (xr:((1->num)->B)#((1->num)->B)->
                      bool)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC xr5_id2 THEN ASM_SIMP_TAC[LAURENT_CONST; RING_DIV]]]);;

prioritize_real();;

the_interface := qexpresfield_int_saved_interface;;
