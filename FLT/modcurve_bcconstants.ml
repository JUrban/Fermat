(* ========================================================================== *)
(* Laurent base changes of the full modular function field of X_0(n) to a     *)
(* field l with a ring homomorphism h from Q: the constants are l, at level 1 *)
(* the Fricke involution of level q swaps the degeneracy maps alpha and beta, *)
(* and the degrees along beta from level n to level n * p and along the      *)
(* degeneracy tower maps.                                                    *)
(*                                                                            *)
(* As in FLT/curvecurve.ml, FLT/modcurve_mazurff.ml and                      *)
(* FLT/modcurve_heckebar.ml: that the constants are the base field is        *)
(* curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k); the full function *)
(* field of level n is x0_function_field_full rational_field n, its base     *)
(* change to l is laurent_base_change (rational_field,l) h; the Fricke       *)
(* involution on the base change is fricke_involution_bar l h, the           *)
(* degeneracy maps are hecke_alpha_bar and hecke_beta_bar; the equalities of *)
(* algebra homomorphisms are stated pointwise on the carrier of the level-1  *)
(* base change.                                                              *)
(*                                                                            *)
(* No general lemmas, no new definitions, overloads or infix. Numeral        *)
(* priority: real, pinned after the needs; prioritize_real at the end, then  *)
(* the interface is restored.                                                *)
(* ========================================================================== *)
(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/matroids.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/products.ml";;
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
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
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
needs "100/perfect.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/modcurve_mazurff.ml";;
needs "FLT/modcurve_frickefull.ml";;
needs "FLT/modcurve_frickefullnz.ml";;
needs "FLT/modcurve_heckeswapgeom.ml";;
needs "FLT/curvedegree.ml";;
needs "FLT/modcurve_heckebar.ml";;
needs "FLT/modcurve_degreebc.ml";;
needs "FLT/modcurve_relfinqexp.ml";;
needs "FLT/jonehecke_comm.ml";;

let modcurve_bcconstants_saved_interface = !the_interface;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* FINRANK_ALONG_HECKE_BETA_BAR (n <> 0, p prime, any field l with h; the    *)
(* degree is extension_degree as in FLT/curvedegree.ml): the degree of the   *)
(* level n * p base change over the image of the level n base change under   *)
(* beta is p if p divides n, else p + 1. Proof: the image of beta generates  *)
(* the base change of the q^p-image of the level n field                     *)
(* (LAURENT_BASE_CHANGE_QEXPAND_ADJOIN), base change keeps degrees           *)
(* (LAURENT_BASE_CHANGE_EXTENSION_DEGREE), and                               *)
(* X0_FUNCTION_FIELD_FULL_QEXPAND_RELFINRANK over Q.                         *)
(* -------------------------------------------------------------------------- *)
let FINRANK_ALONG_HECKE_BETA_BAR = prove
 (`!(l:B ring) (h:real->B) n p.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     prime p
     ==> extension_degree
          (laurent_base_change (rational_field,l) h
            (x0_function_field_full rational_field n),
           laurent_base_change (rational_field,l) h
            (x0_function_field_full rational_field (n * p)))
          (hecke_beta_bar l n p) =
         if p divides n then p else p + 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `field(laurent_field(l:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f0. subfield_generated (laurent_field l)
          (ring_carrier
            (laurent_base_change (rational_field,l) (h:real->B) f0)) =
         laurent_base_change (rational_field,l) h f0 /\
         ring_carrier(laurent_base_change (rational_field,l) h f0)
         subfield_of laurent_field l /\
         IMAGE (laurent_const l) (ring_carrier l) SUBSET
         ring_carrier(laurent_base_change (rational_field,l) h f0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[laurent_base_change;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier(laurent_field l) INTER
      (IMAGE (laurent_const l) (ring_carrier l) UNION
       IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
             (ring_carrier f0))` THEN
    REWRITE_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER] THEN
    REWRITE_TAC[SUBSET_INTER; SUBSET_UNION] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[LAURENT_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_bar (l:B ring) n p = laurent_qexpand l p`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_beta_bar]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_qexpand (l:B ring) p)
     (ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
                    (x0_function_field_full rational_field n))) SUBSET
    ring_carrier(laurent_base_change (rational_field,l) h
                  (x0_function_field_full rational_field (n * p)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `n:num`; `p:num`;
      `x:((1->num)->B)#((1->num)->B)->bool`] HECKE_BETA_BAR_IN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (laurent_base_change (rational_field,l) (h:real->B)
       (x0_function_field_full rational_field n),
      laurent_base_change (rational_field,l) h
       (x0_function_field_full rational_field (n * p)))
     (laurent_qexpand (l:B ring) p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (laurent_qexpand (l:B ring) p)
       (ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
                      (x0_function_field_full rational_field n))) SUBSET
      ring_carrier(laurent_base_change (rational_field,l) h
                    (x0_function_field_full rational_field (n * p)))` THEN
    REWRITE_TAC[laurent_base_change] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `laurent_field(l:B ring)`; `laurent_const(l:B ring)`;
    `ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
       (x0_function_field_full rational_field n))`;
    `ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
       (x0_function_field_full rational_field (n * p)))`;
    `hecke_beta_bar (l:B ring) n p`] CURVE_FINRANK_ALONG_FIELD_RANGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[field_extension; LAURENT_CONST; LAURENT_QEXPAND_CONST] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; LAURENT_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`] THEN
  SUBGOAL_THEN
   `!N. ring_carrier(x0_function_field_full rational_field N) SUBSET
        ring_carrier(laurent_field rational_field) /\
        IMAGE (laurent_const rational_field) (ring_carrier rational_field)
        SUBSET ring_carrier(x0_function_field_full rational_field N) /\
        subfield_generated (laurent_field rational_field)
         (ring_carrier(x0_function_field_full rational_field N)) =
        x0_function_field_full rational_field N`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `N:num`] X0_FULL_SUBFIELD) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier(laurent_field rational_field) INTER
        (IMAGE (laurent_const rational_field) (ring_carrier rational_field)
         UNION {x | ?d. ~(d = 0) /\ d divides N /\
                        x = laurent_qexpand rational_field d
                             (modular_jq rational_field)})` THEN
      REWRITE_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER] THEN
      REWRITE_TAC[SUBSET_INTER; SUBSET_UNION] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD];
      REWRITE_TAC[x0_function_field_full;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (laurent_field l)
     (IMAGE (laurent_qexpand (l:B ring) p)
       (ring_carrier(laurent_base_change (rational_field,l) (h:real->B)
                      (x0_function_field_full rational_field n)))) =
    laurent_base_change (rational_field,l) h
     (subfield_generated (laurent_field rational_field)
       (IMAGE (laurent_const rational_field) (ring_carrier rational_field)
        UNION IMAGE (laurent_qexpand rational_field p)
               (ring_carrier(x0_function_field_full rational_field n))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`; `p:num`;
                   `x0_function_field_full rational_field n`]
      LAURENT_BASE_CHANGE_QEXPAND_ADJOIN) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t = s UNION t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:B` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `laurent_const l (c:B)` THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x0_function_field_full rational_field n` o
      check (is_forall o concl)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:real->B`;
    `IMAGE (laurent_const rational_field) (ring_carrier rational_field)
     UNION IMAGE (laurent_qexpand rational_field p)
            (ring_carrier(x0_function_field_full rational_field n))`;
    `ring_carrier(x0_function_field_full rational_field (n * p))`]
    LAURENT_BASE_CHANGE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `n:num`; `p:num`]
      X0_FUNCTION_FIELD_FULL_QEXPAND_SUBSET) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET] THEN ASM_MESON_TAC[SUBSET_TRANS];
      MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      MP_TAC(ISPECL [`rational_field`; `(n:num) * p`] X0_FULL_SUBFIELD) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; UNION_SUBSET]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const rational_field) (ring_carrier rational_field)
    UNION IMAGE (laurent_qexpand rational_field p)
           (ring_carrier(x0_function_field_full rational_field n)) =
    IMAGE (laurent_qexpand rational_field p)
          (ring_carrier(x0_function_field_full rational_field n))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> s UNION t = t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:real` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `laurent_const rational_field c` THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; FIELD_RATIONAL_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_FULL_QEXPAND_RELFINRANK THEN
  ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* FINRANK_ALONG_TOWER_SUBST_BAR_ROOF (m = n * p * p' with p, p' distinct    *)
(* primes, n <> 0; the substitution from F (n * p') to F m is hecke_beta_bar *)
(* l (n * p') p): its degree is that of beta from F n to F (n * p). Proof:   *)
(* FINRANK_ALONG_HECKE_BETA_BAR twice, and p divides n * p' iff p divides n. *)
(* -------------------------------------------------------------------------- *)

prioritize_real();;

the_interface := modcurve_bcconstants_saved_interface;;
