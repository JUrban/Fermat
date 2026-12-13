(* ========================================================================== *)
(* The two degeneracy pushforwards J_0(N q) -> J_0(N) of the modular curve   *)
(* tower over a field k with a homomorphism h from Q.                        *)
(* F n = modular_function_field_bar k h n; alpha = hecke_alpha_bar k N q     *)
(* (the inclusion F N -> F (N q)) and beta = hecke_beta_bar k N q            *)
(* (laurent_qexpand k q). The inputs predicate                               *)
(* asks for the base field extension, the homomorphism from Q, q nonzero,     *)
(* both maps algebraic and finite, and principal divisors pushed forward to   *)
(* principal divisors along both maps (the norm formula); under it the pair   *)
(* sends a class to the class of the pushforward of a representative along    *)
(* alpha (index 0) or beta (index 1), else to the identity. Main statement:  *)
(* the pushforward along beta of the Hecke image T_p y equals p              *)
(* times the pushforward along alpha of y (divisor level: beta = beta' and    *)
(* alpha' = identity at level N p, the fundamental identity along beta' of    *)
(* degree p, then the quotient group power CURVE_PIC0_ZPOW).                  *)
(* Two new definitions, two theorems; no general lemmas, no copies.          *)
(* Numeral priority: real, pinned after the needs; prioritize_real at        *)
(* the end, then the interface is restored.                                   *)
(* ========================================================================== *)

let modcurve_degenpush_saved_interface = !the_interface;;

type_invention_error := false;;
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
prioritize_real();;
prioritize_num();;
needs "FLT/polyrange.ml";;
prioritize_real();;
prioritize_complex();;
needs "FLT/modcurve_bcconstants.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/curvepic0.ml";;
type_invention_error := true;;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* The inputs of the degeneracy pushforward pair at levels n and n q.         *)
(* -------------------------------------------------------------------------- *)
let degeneracy_pushforward_inputs = new_definition
 `degeneracy_pushforward_inputs (k:B ring) (h:real->B) (n:num) (q:num) <=>
        field_extension (k,modular_function_field_bar k h n)
                        (laurent_const k) /\
        ring_homomorphism(rational_field,k) h /\ ~(q = 0) /\
        algebraic_extension
         (modular_function_field_bar k h n,
          modular_function_field_bar k h (n * q))
         (hecke_alpha_bar k n q) /\
        algebraic_extension
         (modular_function_field_bar k h n,
          modular_function_field_bar k h (n * q))
         (hecke_beta_bar k n q) /\
        finite_extension
         (modular_function_field_bar k h n,
          modular_function_field_bar k h (n * q))
         (hecke_alpha_bar k n q) /\
        finite_extension
         (modular_function_field_bar k h n,
          modular_function_field_bar k h (n * q))
         (hecke_beta_bar k n q) /\
        (!d. d IN curve_principal_divisors
                   (k,modular_function_field_bar k h (n * q))
                   (hecke_alpha_bar k n q o laurent_const k)
             ==> curve_divisor_pushforward
                  (modular_function_field_bar k h n,
                   modular_function_field_bar k h (n * q))
                  (hecke_alpha_bar k n q) d IN
                 curve_principal_divisors (k,modular_function_field_bar k h n)
                  (laurent_const k)) /\
        (!d. d IN curve_principal_divisors
                   (k,modular_function_field_bar k h (n * q))
                   (hecke_beta_bar k n q o laurent_const k)
             ==> curve_divisor_pushforward
                  (modular_function_field_bar k h n,
                   modular_function_field_bar k h (n * q))
                  (hecke_beta_bar k n q) d IN
                 curve_principal_divisors (k,modular_function_field_bar k h n)
                  (laurent_const k))`;;

(* -------------------------------------------------------------------------- *)
(* The degeneracy pushforward pair: index 0 pushes forward along              *)
(* hecke_alpha_bar, any other index along hecke_beta_bar; the zero map        *)
(* when the inputs fail.                                                      *)
(* -------------------------------------------------------------------------- *)
let degeneracy_pushforward_pair = new_definition
 `degeneracy_pushforward_pair (k:B ring) (h:real->B) (n:num) (q:num) (i:num) =
        if degeneracy_pushforward_inputs k h n q
        then (\c. right_coset
                   (free_abelian_group
                     {v | curve_place (k,modular_function_field_bar k h n)
                                      (laurent_const k) v})
                   (curve_principal_divisors
                     (k,modular_function_field_bar k h n) (laurent_const k)
                    INTER
                    {e | curve_divisor_degree
                          (k,modular_function_field_bar k h n)
                          (laurent_const k) e = &0})
                   (curve_divisor_pushforward
                     (modular_function_field_bar k h n,
                      modular_function_field_bar k h (n * q))
                     (if i = 0 then hecke_alpha_bar k n q
                      else hecke_beta_bar k n q)
                     (@d. d IN c)))
        else (\c. group_id(jzero k h n))`;;

(* -------------------------------------------------------------------------- *)
(* The inputs hold for a prime q at any nonzero level n: the Hecke inputs     *)
(* along q and their transpose (HECKE_INPUTS_ALONG_OF_PRIME,                  *)
(* HECKE_INPUTS_ALL_TRANSPOSE) and finiteness along hecke_alpha_bar.          *)
(* -------------------------------------------------------------------------- *)
let DEGENERACY_PUSHFORWARD_INPUTS = prove
 (`!(k:B ring) (h:real->B) n q.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
     prime q
     ==> degeneracy_pushforward_inputs k h n q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `n:num`; `q:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `n:num`; `q:num`]
    HECKE_INPUTS_ALL_TRANSPOSE) THEN
  MP_TAC(SPECL [`k:B ring`; `h:real->B`; `q:num`; `n:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[hecke_inputs_along; degeneracy_pushforward_inputs] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]);;

(* -------------------------------------------------------------------------- *)
(* The beta pushforward of T_p y is p times the alpha pushforward of y, for   *)
(* y in J_0(N0 p) and a prime p. Representative D of y; T_p y is the class    *)
(* of alpha'_*(beta'^* D) (CURVE_PIC0_CORRESPONDENCE); both pushforwards      *)
(* descend to classes (CURVE_PIC0_PUSHFORWARD); beta_* o alpha'_* =           *)
(* alpha_* o beta'_* since alpha' o beta = beta' o alpha (both are            *)
(* laurent_qexpand k p); beta'_*(beta'^* D) = p D by the fundamental          *)
(* identity and FINRANK_ALONG_HECKE_BETA_BAR (p divides N0 p).                *)
(* -------------------------------------------------------------------------- *)
let DEGENERACY_PUSHFORWARD_PAIR_ONE_HECKE_OPERATOR_BAR_SELF = prove
 (`!(k:B ring) (h:real->B) N0 p y.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(N0 = 0) /\
     prime p /\ y IN group_carrier(jzero k h (N0 * p))
     ==> degeneracy_pushforward_pair k h N0 p 1
          (hecke_operator_along k h (N0 * p) p y) =
         group_zpow (jzero k h N0) (degeneracy_pushforward_pair k h N0 p 0 y)
          (&p:int)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~((N0:num) * p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. field_extension (k:B ring,modular_function_field_bar k h m)
                        (laurent_const k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 X0_FULL_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. ring_char (modular_function_field_bar k (h:real->B) m) = 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:B ring`;
                         `modular_function_field_bar k (h:real->B) m`;
                         `laurent_const (k:B ring)`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
                SPEC `m:num`) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. field(modular_function_field_bar k (h:real->B) m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`]
    DEGENERACY_PUSHFORWARD_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[degeneracy_pushforward_inputs] th)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `(N0:num) * p:num`; `p:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[hecke_inputs_along] th)) THEN
  UNDISCH_TAC
   `y IN group_carrier(jzero (k:B ring) (h:real->B) ((N0:num) * p))` THEN
  ASM_SIMP_TAC[jzero; CURVE_PIC0; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  ABBREV_TAC
   `X = curve_divisor_pullback
         (k,modular_function_field_bar k h ((N0:num) * p),
          modular_function_field_bar k h ((N0 * p) * p))
         (laurent_const k) (hecke_beta_bar (k:B ring) (N0 * p) p) D` THEN
  SUBGOAL_THEN
   `X IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B)
                                (((N0:num) * p) * p))
                           (hecke_beta_bar k (N0 * p) p o laurent_const k)
                           w}) /\
    curve_divisor_degree
     (k,modular_function_field_bar k h ((N0 * p) * p))
     (hecke_beta_bar k (N0 * p) p o laurent_const k) X =
    &0`
  STRIP_ASSUME_TAC THENL
   [
MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PULLBACK) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_pushforward
     (modular_function_field_bar k h ((N0:num) * p),
      modular_function_field_bar k h ((N0 * p) * p))
     (hecke_beta_bar (k:B ring) (N0 * p) p) X =
    frag_cmul (&p:int) D`
  ASSUME_TAC THENL
   [
MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_FUNDAMENTAL_IDENTITY THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
      DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `(N0:num) * p:num`; `p:num`]
      FINRANK_ALONG_HECKE_BETA_BAR) THEN
    REWRITE_TAC[GSYM modular_function_field_bar] THEN
    ASM_SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_beta_bar (k:B ring) N0 p`]
   CURVE_PIC0_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ppB" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_alpha_bar (k:B ring) N0 p`]
   CURVE_PIC0_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ppA" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
    `hecke_alpha_bar (k:B ring) ((N0:num) * p) p`]
   CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(LABEL_TAC "corr" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `(!n. hecke_alpha_bar (k:B ring) n p o laurent_const k =
         laurent_const k) /\
    hecke_alpha_bar k ((N0:num) * p) p o hecke_beta_bar k N0 p o
    laurent_const k =
    hecke_beta_bar k (N0 * p) p o laurent_const k /\
    hecke_beta_bar k (N0 * p) p o hecke_alpha_bar k N0 p o laurent_const k =
    hecke_beta_bar k (N0 * p) p o laurent_const k /\
    hecke_alpha_bar k (N0 * p) p o hecke_beta_bar k N0 p =
    hecke_beta_bar k (N0 * p) p o hecke_alpha_bar k N0 p`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN STRIP_ASSUME_TAC th) THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar; hecke_beta_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. curve_place (k,modular_function_field_bar k (h:real->B) m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_place (k,modular_function_field_bar k h m)
            (laurent_const k) /\
          curve_place_degree (k,modular_function_field_bar k h m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_place_degree (k,modular_function_field_bar k h m)
            (laurent_const k) /\
          curve_divisor_degree (k,modular_function_field_bar k h m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_divisor_degree (k,modular_function_field_bar k h m)
            (laurent_const k) /\
          curve_principal_divisors (k,modular_function_field_bar k h m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_principal_divisors (k,modular_function_field_bar k h m)
            (laurent_const k)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC CURVE_PLACE_CONG THEN
    ASM_SIMP_TAC[o_THM; hecke_beta_bar; LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = curve_divisor_pushforward
         (modular_function_field_bar k h ((N0:num) * p),
          modular_function_field_bar k h ((N0 * p) * p))
         (hecke_alpha_bar (k:B ring) (N0 * p) p) X` THEN
  SUBGOAL_THEN
   `E IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B)
                                ((N0:num) * p)) (laurent_const k) w}) /\
    curve_divisor_degree
     (k,modular_function_field_bar k h (N0 * p)) (laurent_const k) E = &0`
  STRIP_ASSUME_TAC THENL
   [
MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) ((N0:num) * p) p`;
      `X:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) ((N0:num) * p) p`;
      `X:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `DA = curve_divisor_pushforward
          (modular_function_field_bar k h N0,
           modular_function_field_bar k h ((N0:num) * p))
          (hecke_alpha_bar (k:B ring) N0 p) D` THEN
  SUBGOAL_THEN
   `DA IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B) N0)
                           (laurent_const k) w}) /\
    curve_divisor_degree
     (k,modular_function_field_bar k h N0) (laurent_const k) DA = &0`
  STRIP_ASSUME_TAC THENL
   [
MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) N0 p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) N0 p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[degeneracy_pushforward_pair; hecke_operator_along;
                  ARITH_RULE `~(1 = 0)`] THEN
  REWRITE_TAC[hecke_pic0_bar; hecke_div_bar;
              GSYM modular_function_field_bar] THEN
  REMOVE_THEN "corr"
   (MP_TAC o SPEC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ppA"
   (MP_TAC o SPEC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ppB"
   (MP_TAC o SPEC `E:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[jzero] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `laurent_const (k:B ring)`;
    `DA:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `&p:int`]
   CURVE_PIC0_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_beta_bar (k:B ring) N0 p`;
    `hecke_alpha_bar (k:B ring) ((N0:num) * p) p`;
    `X:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_DIVISOR_PUSHFORWARD_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_alpha_bar (k:B ring) N0 p`;
    `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
    `X:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_DIVISOR_PUSHFORWARD_TRANS) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR]);;

prioritize_real();;

the_interface := modcurve_degenpush_saved_interface;;
