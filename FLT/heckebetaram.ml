(* ========================================================================= *)
(* Ramification along the Hecke correspondence beta-bar: the sum of the      *)
(* ramification indices over a place v of the level-n function field is      *)
(* p + 1 when every place of the level n*p field has degree 1.               *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num,            *)
(* pinned after the needs; prioritize_real at the end and the                *)
(* interface is restored as the last line.                                   *)
(* ========================================================================= *)

let heckebetaram_saved_interface = !the_interface;;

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
needs "FLT/curvebifibre.ml";;
needs "FLT/modcurve_bcconstants.ml";;
prioritize_num();;

(* ========================================================================= *)
(* For a field l with a ring homomorphism h from the rationals, n <> 0,      *)
(* p prime not dividing n, and every place of the level n*p modular          *)
(* function field over l of degree 1: for each place v of the level n        *)
(* field, the ramification indices of the places w over v along              *)
(* hecke_beta_bar l n p sum to p + 1 (= its extension degree, by the         *)
(* fundamental identity with all residue degrees 1).                         *)
(* ========================================================================= *)

let SUM_RAMIFICATION_INDEX_ALONG_HECKE_BETA_BAR_OF_DEG_EQ_ONE = prove
 (`!(l:B ring) (h:real->B) n p v.
     field l /\ ring_homomorphism(rational_field,l) h /\ ~(n = 0) /\
     prime p /\ ~(p divides n) /\
     (!w. curve_place (l,modular_function_field_bar l h (n * p))
                      (laurent_const l) w
          ==> curve_place_degree (l,modular_function_field_bar l h (n * p))
                                 (laurent_const l) w = 1) /\
     curve_place (l,modular_function_field_bar l h n) (laurent_const l) v
     ==> nsum {w | curve_place (l,modular_function_field_bar l h (n * p))
                    (hecke_beta_bar l n p o laurent_const l) w /\
                   !x. x IN ring_carrier(modular_function_field_bar l h n)
                       ==> (hecke_beta_bar l n p x IN w <=> x IN v)}
              (\w. ramification_index
                    (subring_generated (modular_function_field_bar l h n) v,
                     subring_generated
                      (modular_function_field_bar l h (n * p)) w)
                    (hecke_beta_bar l n p)
                    {y | y IN w /\
                         (y = ring_0 (modular_function_field_bar l h (n * p)) \/
                          ~(ring_inv (modular_function_field_bar l h (n * p)) y
                            IN w))}) =
         p + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(l:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. field_extension (l:B ring,modular_function_field_bar l h m)
                        (laurent_const l)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 X0_FULL_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_char (modular_function_field_bar l (h:real->B) m) = 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(ISPECL [`l:B ring`;
                         `modular_function_field_bar l (h:real->B) m`;
                         `laurent_const (l:B ring)`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
                SPEC `m:num`) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_beta_bar (l:B ring) n p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension
     (modular_function_field_bar l h n,
      modular_function_field_bar l (h:real->B) (n * p))
     (hecke_beta_bar (l:B ring) n p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l
        ==> (hecke_beta_bar l n p o laurent_const l) c =
            laurent_const (l:B ring) c`
  ASSUME_TAC THENL
   [REWRITE_TAC[o_THM; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `modular_function_field_bar l (h:real->B) n`;
    `modular_function_field_bar l (h:real->B) (n * p)`;
    `laurent_const (l:B ring)`; `hecke_beta_bar (l:B ring) n p`;
    `v:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   CURVE_FUNDAMENTAL_IDENTITY_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `curve_place (l,modular_function_field_bar l (h:real->B) (n * p))
                  (laurent_const l) w`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `curve_place (l,modular_function_field_bar l (h:real->B) (n * p))
                    (hecke_beta_bar (l:B ring) n p o laurent_const l) w` THEN
      REWRITE_TAC[curve_place] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `curve_place_degree
       (l,modular_function_field_bar l (h:real->B) (n * p))
       (laurent_const l) w` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[curve_place_degree] THEN
      MATCH_MP_TAC RESIDUE_DEGREE_EQ_ON_CARRIER THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[modular_function_field_bar] THEN
  ASM_SIMP_TAC[FINRANK_ALONG_HECKE_BETA_BAR]);;

prioritize_real();;

the_interface := heckebetaram_saved_interface;;
