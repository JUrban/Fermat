(* ========================================================================= *)
(* The Galois action on the m-torsion of J_0(n) factors through a finite     *)
(* level. For a field k over the rationals (h), n nonzero and any set mm of  *)
(* Hecke operators, if the m-torsion of jzero k h n (the classes killed by   *)
(* every hecke_module_bar k h n t, t in mm) is finite, then there is a       *)
(* finite subset s of k such that every automorphism of k over Q fixing s    *)
(* acts trivially on that m-torsion (the action of JZERO_IS_OPEN_STABILIZER, *)
(* by the coefficient maps on divisor classes).                              *)
(*                                                                           *)
(* Main statement: MTORSION_GALOIS_REP_JZERO_FINITE_LEVEL.                   *)
(*                                                                           *)
(* Factoring through a finite level is spelled out (trivial action on the    *)
(* m-torsion for every automorphism fixing a finite set). Here k is any      *)
(* field over Q (not only an algebraic closure) and mm is any set.           *)
(*                                                                           *)
(* Route: GALOIS_ACTION_OPEN_STABILIZERS_FINITE_FIXING (an action of a       *)
(* Galois group with open stabilizers in the Krull topology fixes a finite   *)
(* set of points beyond the fixing group of a finite set:                    *)
(* the joint stabilizer is an open subgroup, OPEN_IN_GALOIS_GROUP_SUBGROUP)  *)
(* and JZERO_GALOIS_ACTION (the action on J_0(n), from                       *)
(* LAURENT_BASE_CHANGE_PIC0_GALOIS_ACTION).                                  *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is          *)
(* restored as the last line.                                                *)
(* ========================================================================= *)

let jzeromtorsionlevel_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Multivariate/complex_ring.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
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
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/valuation_ring.ml";;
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
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Algebra/kahler.ml";;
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
needs "Multivariate/complex_field.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/green.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "100/perfect.ml";;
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
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/decomposition_field.ml";;
needs "ANT/conjugate_ideals.ml";;
needs "ANT/quadratic_ideals.ml";;
needs "ANT/split_primes.ml";;
needs "ANT/ideal_norm_extension.ml";;
needs "ANT/discriminant_extension.ml";;
needs "ANT/class_group_maps.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/unramified_outside.ml";;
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
needs "100/sqrt.ml";;
needs "100/fourier.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/curvebcreduction.ml";;
prioritize_real();;
needs "FLT/curveabelthm.ml";;
prioritize_complex();;
needs "FLT/curvefinitefield.ml";;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
prioritize_complex();;
needs "FLT/modcurve_x1.ml";;
needs "FLT/modcurve_ffbar.ml";;
needs "FLT/jzeroopenstab.ml";;
type_invention_error := true;;

prioritize_num();;

let GALOIS_ACTION_OPEN_STABILIZERS_FINITE_FIXING = prove
 (`!(h:A->B) k l N (act:(B->B)->X->X) Y.
        group_action (galois_group(k,l) h) N act /\
        (!y. y IN N
             ==> open_in (krull_topology(k,l) h)
                  {g | g IN group_carrier(galois_group(k,l) h) /\
                       act g y = y}) /\
        FINITE Y /\ Y SUBSET N
        ==> ?s. FINITE s /\ s SUBSET ring_carrier l /\
                !g. g IN group_carrier(galois_group(k,l) h) /\
                    (!x. x IN s ==> g x = x)
                    ==> !y. y IN Y ==> act g y = y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `S = {g | g IN group_carrier(galois_group(k,l) (h:A->B)) /\
             !y. y IN Y ==> (act:(B->B)->X->X) g y = y}` THEN
  SUBGOAL_THEN
   `S subgroup_of galois_group(k,l) (h:A->B) /\
    open_in (krull_topology(k,l) h) S`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `Y:X->bool = {}` THENL
     [EXPAND_TAC "S" THEN
      REWRITE_TAC[ASSUME `Y:X->bool = {}`; NOT_IN_EMPTY;
                  SET_RULE `{x | x IN s} = (s:(B->B)->bool)`;
                  CARRIER_SUBGROUP_OF] THEN
      REWRITE_TAC[krull_topology] THEN
      MP_TAC(ISPEC `pointwise_topology(group_carrier(galois_group(k,l)
                      (h:A->B)))` OPEN_IN_TOPSPACE) THEN
      REWRITE_TAC[TOPSPACE_POINTWISE_TOPOLOGY];
      SUBGOAL_THEN
       `S = INTERS {group_stabilizer (galois_group(k,l) (h:A->B))
                      (act:(B->B)->X->X) y | y IN Y}`
      SUBST1_TAC THENL
       [EXPAND_TAC "S" THEN REWRITE_TAC[group_stabilizer; INTERS_GSPEC] THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_INTERS THEN
        ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
        EXISTS_TAC `N:X->bool` THEN ASM SET_TAC[];
        MATCH_MP_TAC OPEN_IN_INTERS THEN
        ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; IMAGE_EQ_EMPTY;
                     FORALL_IN_IMAGE] THEN
        REWRITE_TAC[group_stabilizer] THEN ASM SET_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(B->B)->bool`]
    OPEN_IN_GALOIS_GROUP_SUBGROUP) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM krull_topology] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN EXPAND_TAC "S" THEN SET_TAC[]);;

let JZERO_GALOIS_ACTION = prove
 (`!(k:B ring) (h:real->B) n.
        field k /\ ring_homomorphism(rational_field,k) h
        ==> group_action (galois_group(rational_field,k) h)
             (group_carrier(jzero k h n))
             (\sg. IMAGE (frag_extend
                           (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jzero; modular_function_field_bar] THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_PIC0_GALOIS_ACTION THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
  REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;

let MTORSION_GALOIS_REP_JZERO_FINITE_LEVEL = prove
 (`!(k:B ring) (h:real->B) n mm.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
        FINITE {x | x IN group_carrier(jzero k h n) /\
                    !t. t IN mm
                        ==> hecke_module_bar k h n t x = group_id(jzero k h n)}
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !sg. sg IN group_carrier(galois_group(rational_field,k) h) /\
                     (!x. x IN s ==> sg x = x)
                     ==> !y. y IN group_carrier(jzero k h n) /\
                             (!t. t IN mm
                                  ==> hecke_module_bar k h n t y =
                                      group_id(jzero k h n))
                             ==> IMAGE
                                   (frag_extend
                                     (frag_of o
                                      IMAGE (laurent_coeffmap (k,k) sg))) y =
                                   y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real->B`; `rational_field`; `k:B ring`;
    `group_carrier(jzero k (h:real->B) n)`;
    `\sg. IMAGE (frag_extend
                  (frag_of o IMAGE (laurent_coeffmap (k,k) (sg:B->B))))`;
    `{x | x IN group_carrier(jzero k (h:real->B) n) /\
          !t. t IN mm ==> hecke_module_bar k h n t x = group_id(jzero k h n)}`]
    GALOIS_ACTION_OPEN_STABILIZERS_FINITE_FIXING) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC JZERO_GALOIS_ACTION THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC JZERO_IS_OPEN_STABILIZER THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SET_TAC[]];
    REWRITE_TAC[IN_ELIM_THM]]);;

prioritize_real();;

the_interface := jzeromtorsionlevel_saved_interface;;
