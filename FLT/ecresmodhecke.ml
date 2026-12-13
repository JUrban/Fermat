(* ========================================================================= *)
(* Residual modularity of level M of an integral Weierstrass model w at p    *)
(* in terms of the Hecke algebra: ec_residually_modular_of_level w p M       *)
(* holds iff gamma0_hecke_algebra M S, for S the set of the l that are       *)
(* bad for w, equal to p or dividing M, has a maximal ideal m containing     *)
(* p and every T_l - a_l(w) (l prime, not dividing M, not in S).             *)
(*                                                                           *)
(* INTEGRAL_ELEMENT_INTEGER_POWER_RELATION: an element x of a ring with      *)
(* x^(n+1) = sum_{k<=n} c_k x^k for integers c_k is integral over Z.         *)
(* GAMMA0_NORMALIZED_EIGENFORM_INTEGRAL_HOM: the eigenvalue system of a      *)
(* normalized eigenform of weight 2 on Gamma0(N) is a ring homomorphism      *)
(* from gamma0_hecke_algebra N S to ring_of_integers complex_ring (its       *)
(* values are integral as the Hecke algebra is integral over Z by            *)
(* GAMMA0_HECKE_ALGEBRA_INTEGRAL). The main statement: forward, the preimage *)
(* under that homomorphism of a maximal ideal of the algebraic integers is   *)
(* maximal (an integral extension, MAXIMAL_IDEAL_INTEGRAL_EXTENSION);        *)
(* backward, by GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_INTEGRAL_EIGENFORM.       *)
(*                                                                           *)
(* No new definitions, overloads or infixes; the numeral priority num is     *)
(* pinned and the interface restored.                                        *)
(* ========================================================================= *)

needs "Algebra/integral.ml";;
needs "Library/products.ml";;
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
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/integer.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "ANT/algmisc.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/hensel.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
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
needs "ANT/relative_degree.ml";;
needs "ANT/different.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/different_exponent.ml";;
needs "ANT/eisenstein.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/quadratic_split.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/decomposition.ml";;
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
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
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
needs "Elliptic/ecfrob.ml";;
needs "Elliptic/qheight.ml";;
needs "Elliptic/ecqheight.ml";;
needs "Elliptic/ecisog.ml";;
needs "Elliptic/mordell.ml";;
needs "Elliptic/nagell.ml";;
needs "Elliptic/flt4.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/canheight.ml";;
needs "Elliptic/eisenstein.ml";;
needs "Elliptic/flt3.ml";;
needs "Elliptic/euler.ml";;
needs "Elliptic/eds.ml";;
needs "Elliptic/mwheight.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Elliptic/supersing.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Elliptic/velu.ml";;
needs "Elliptic/veluiso.ml";;
needs "Elliptic/kohel.ml";;
needs "Elliptic/ecdual.ml";;
needs "Elliptic/tatemod.ml";;
needs "Elliptic/frobtate.ml";;
needs "Elliptic/ecgalrep.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Elliptic/nfredgen.ml";;
needs "Elliptic/ecgalfrob.ml";;
needs "Elliptic/ectaterep.ml";;
needs "Elliptic/nftate.ml";;
needs "Elliptic/nftamagawa.ml";;
needs "Elliptic/nfminimal.ml";;
needs "Elliptic/tate.ml";;
needs "Elliptic/ecgalq.ml";;
needs "Elliptic/freypkg.ml";;
needs "FLT/mf_heckeeigenint.ml";;
needs "FLT/mfnotions.ml";;

let ecresmodhecke_saved_interface = !the_interface;;
prioritize_num();;

(* General lemma: a root of a monic polynomial with integer coefficients is  *)
(* integral over Z.                                                          *)
let INTEGRAL_ELEMENT_INTEGER_POWER_RELATION = prove
 (`!r:A ring x.
        x IN ring_carrier r /\
        (?n c. ring_pow r x (SUC n) =
               ring_sum r (0..n)
                 (\k. ring_mul r (ring_of_int r (c k)) (ring_pow r x k)))
        ==> integral_element (integer_ring,r) (ring_of_int r) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_TAC `c:num->int`))) THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FROM_RELATION THEN
  MAP_EVERY EXISTS_TAC [`SUC n`; `\i. --((c:num->int) i)`] THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV;
      RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  SUBGOAL_THEN `{i | i < SUC n} = 0..n` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_NEG] THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_OF_INT; RING_POW] THEN
  ASM_SIMP_TAC[RING_SUM_NEG; FINITE_NUMSEG; RING_MUL; RING_OF_INT;
      RING_POW] THEN
  ASM_SIMP_TAC[RING_ADD_RNEG; RING_SUM]);;

(* The statement: the eigenvalue system of a normalized eigenform takes its  *)
(* values in the algebraic integers.                                         *)
let GAMMA0_NORMALIZED_EIGENFORM_INTEGRAL_HOM =
  let lint = prove
   (`!N:num S:num->bool
      (ev:((complex->complex)->complex->complex)->complex) x.
        ~(N = 0) /\
        ring_homomorphism (gamma0_hecke_algebra N S,complex_ring) ev /\
        x IN ring_carrier(gamma0_hecke_algebra N S)
        ==> integral_element (integer_ring,complex_ring)
              (ring_of_int complex_ring) (ev x)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_int complex_ring =
      (ev:((complex->complex)->complex->complex)->complex) o
      ring_of_int (gamma0_hecke_algebra N S)`
     SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
          th]);
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `gamma0_hecke_algebra N S` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_INTEGER_POWER_RELATION THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_INTEGRAL THEN
    ASM_REWRITE_TAC[]) in
  prove
 (`!N S (f:complex->complex).
        ~(N = 0) /\ gamma0_normalized_eigenform N 2 f
        ==> ?chi. ring_homomorphism
                    (gamma0_hecke_algebra N S,ring_of_integers complex_ring)
                    chi /\
                  (!t z. t IN ring_carrier(gamma0_hecke_algebra N S) /\
                         z IN upper_halfplane
                         ==> t f z = chi t * f z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `S:num->bool`; `f:complex->complex`]
    GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi:((complex->complex)->complex->complex)->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `chi:((complex->complex)->complex->complex)->complex` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `complex_ring = complex_ring` SUBST1_TAC THENL
   [REWRITE_TAC[complex_ring; complex_ring]; ALL_TAC] THEN
  REWRITE_TAC[ring_of_integers] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lint THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `S:num->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* The statement: residual modularity of level M at p iff a maximal ideal of *)
(* the Hecke algebra (away from S) contains p and every T_l - a_l(w).        *)
let EC_RESIDUALLY_MODULAR_OF_LEVEL_IFF_EXISTS_HECKE_MAXIMAL_IDEAL = prove
 (`!(w:int#int#int#int#int) (p:num) (M:num).
        ~(M = 0)
        ==> (ec_residually_modular_of_level w p M <=>
             ?m. maximal_ideal
                   (gamma0_hecke_algebra M
                      {l | ~ec_good_prime_for w l \/ l = p \/ l divides M})
                   m /\
                 ring_of_num
                   (gamma0_hecke_algebra M
                      {l | ~ec_good_prime_for w l \/ l = p \/ l divides M})
                   p IN m /\
                 !l. prime l /\ ~(l divides M) /\
                     ~(l IN {l | ~ec_good_prime_for w l \/ l = p \/
                                 l divides M})
                     ==> ring_sub
                           (gamma0_hecke_algebra M
                              {l | ~ec_good_prime_for w l \/ l = p \/
                                   l divides M})
                           (heckerest M (hecke l 2))
                           (ring_of_int
                              (gamma0_hecke_algebra M
                                 {l | ~ec_good_prime_for w l \/ l = p \/
                                      l divides M})
                              (ec_ap w l)) IN m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `S = {l | ~ec_good_prime_for w l \/ l = p \/ l divides M}` THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M) /\ ~(l IN S) <=>
        prime l /\ ec_good_prime_for w l /\ ~(l divides M) /\ ~(l = p)`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ec_good_prime_for w l /\ ~(l divides M) /\ ~(l = p)
        ==> heckerest M (hecke l 2) IN
            ring_carrier(gamma0_hecke_algebra M S) /\ ~(l IN S)`
  (LABEL_TAC "tin") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((l:num) IN S)` ASSUME_TAC THENL
     [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_residually_modular_of_level] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `mi:complex->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong")))))) THEN
    MP_TAC(ISPECL [`M:num`; `S:num->bool`; `f:complex->complex`]
      GAMMA0_NORMALIZED_EIGENFORM_INTEGRAL_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `chi:((complex->complex)->complex->complex)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act"))) THEN
    MP_TAC(ISPECL [`M:num`; `S:num->bool`; `f:complex->complex`]
      GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `ev:((complex->complex)->complex->complex)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "eig")
         (CONJUNCTS_THEN2 (LABEL_TAC "tl") (K ALL_TAC))))) THEN
    SUBGOAL_THEN `?z0:complex. z0 IN upper_halfplane /\
        ~((f:complex->complex) z0 = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `2`; `f:complex->complex`]
        GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN ring_carrier(gamma0_hecke_algebra M S)
          ==> (chi:((complex->complex)->complex->complex)->complex) t = ev t`
    (LABEL_TAC "ce") THENL
     [X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`(chi:((complex->complex)->complex->complex)->complex) t`;
        `(ev:((complex->complex)->complex->complex)->complex) t`;
        `(f:complex->complex) z0`] COMPLEX_EQ_MUL_RCANCEL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `{t | t IN ring_carrier(gamma0_hecke_algebra M S) /\
           (chi:((complex->complex)->complex->complex)->complex) t IN mi}` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`gamma0_hecke_algebra M S`; `ring_of_integers complex_ring`;
        `chi:((complex->complex)->complex->complex)->complex`;
        `mi:complex->bool`] MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[integral_extension] THEN
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPEC `integer_ring` INTEGRAL_ELEMENT_INTERMEDIATE) THEN
      EXISTS_TAC `ring_of_int (gamma0_hecke_algebra M S)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
      SUBGOAL_THEN
       `(chi:((complex->complex)->complex->complex)->complex) o
        ring_of_int (gamma0_hecke_algebra M S) =
        ring_of_int (ring_of_integers complex_ring)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
        MP_TAC(ISPECL
         [`gamma0_hecke_algebra M S`; `ring_of_integers complex_ring`;
          `chi:((complex->complex)->complex->complex)->complex`]
         RING_HOMOMORPHISM_RING_OF_INT) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_of_int (ring_of_integers complex_ring) = ring_of_int complex_ring`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
        `ring_carrier(ring_of_integers complex_ring)`; `x:complex`]
       INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
      REWRITE_TAC[RING_OF_INTEGERS_SUBRING;
                  RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `n:int` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_of_int complex_ring n =
          ring_of_int (ring_of_integers complex_ring) n`
        SUBST1_TAC THENL
         [REWRITE_TAC[ring_of_integers; RING_OF_INT_SUBRING_GENERATED];
          REWRITE_TAC[RING_OF_INT]];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `x IN ring_carrier(ring_of_integers complex_ring)` THEN
        REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM]];
      REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
      SUBGOAL_THEN
       `(chi:((complex->complex)->complex->complex)->complex)
          (ring_of_num (gamma0_hecke_algebra M S) p) = Cx(&p)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL
       [`gamma0_hecke_algebra M S`; `ring_of_integers complex_ring`;
        `chi:((complex->complex)->complex->complex)->complex`]
       RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
                  COMPLEX_RING_OF_NUM];
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      USE_THEN "tin" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `ring_sub (gamma0_hecke_algebra M S) (heckerest M (hecke l 2))
          (ring_of_int (gamma0_hecke_algebra M S) (ec_ap w l)) IN
        ring_carrier(gamma0_hecke_algebra M S)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_OF_INT]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "ce" (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN
       `(ev:((complex->complex)->complex->complex)->complex)
          (heckerest M (hecke l 2)) = qcoefficient (&1) f l`
      ASSUME_TAC THENL
       [USE_THEN "tl" MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(ev:((complex->complex)->complex->complex)->complex)
          (ring_sub (gamma0_hecke_algebra M S) (heckerest M (hecke l 2))
             (ring_of_int (gamma0_hecke_algebra M S) (ec_ap w l))) =
        ring_sub complex_ring (ev (heckerest M (hecke l 2)))
          (ring_of_int complex_ring (ec_ap w l))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL
         [`gamma0_hecke_algebra M S`; `complex_ring`;
          `ev:((complex->complex)->complex->complex)->complex`]
         RING_HOMOMORPHISM_SUB) THEN
        MP_TAC(ISPECL
         [`gamma0_hecke_algebra M S`; `complex_ring`;
          `ev:((complex->complex)->complex->complex)->complex`]
         RING_HOMOMORPHISM_RING_OF_INT) THEN
        ASM_SIMP_TAC[RING_OF_INT];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sub complex_ring =
        ring_sub (ring_of_integers complex_ring) /\
        ring_of_int complex_ring (ec_ap w l) =
        Cx(real_of_int(ec_ap w l))`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ring_of_integers; RING_SUB_SUBRING_GENERATED;
                    COMPLEX_NUMBER_RING_OF_INT] THEN
        REWRITE_TAC[complex_ring; complex_ring];
        ALL_TAC] THEN
      USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN
     `m:((complex->complex)->complex->complex)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong")))) THEN
    MP_TAC(ISPECL [`M:num`; `S:num->bool`;
                   `m:((complex->complex)->complex->complex)->bool`]
      GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_INTEGRAL_EIGENFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (X_CHOOSE_THEN `mi:complex->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P"))))) THEN
    MP_TAC(ISPECL [`M:num`; `S:num->bool`; `f:complex->complex`]
      GAMMA0_HECKE_ALGEBRA_NORMALIZED_EIGENFORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `ev:((complex->complex)->complex->complex)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "eig")
         (CONJUNCTS_THEN2 (LABEL_TAC "tl") (K ALL_TAC))))) THEN
    SUBGOAL_THEN `?z0:complex. z0 IN upper_halfplane /\
        ~((f:complex->complex) z0 = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`M:num`; `2`; `f:complex->complex`]
        GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN ring_carrier(gamma0_hecke_algebra M S)
          ==> (ev:((complex->complex)->complex->complex)->complex) t IN
              ring_carrier(ring_of_integers complex_ring) /\
              (t IN m ==> ev t IN mi)`
    (LABEL_TAC "Q") THENL
     [X_GEN_TAC `t:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
      USE_THEN "P" (fun th -> X_CHOOSE_THEN `a:complex` STRIP_ASSUME_TAC
       (MP (SPEC `t:(complex->complex)->complex->complex` th) (ASSUME
         `t IN ring_carrier(gamma0_hecke_algebra M S)`))) THEN
      SUBGOAL_THEN
       `(ev:((complex->complex)->complex->complex)->complex) t = a`
       (fun th -> ASM_SIMP_TAC[th]) THEN
      MP_TAC(ISPECL
       [`(ev:((complex->complex)->complex->complex)->complex) t`;
        `a:complex`; `(f:complex->complex) z0`] COMPLEX_EQ_MUL_RCANCEL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `mi:complex->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(ev:((complex->complex)->complex->complex)->complex)
          (ring_of_num (gamma0_hecke_algebra M S) p) = Cx(&p)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`gamma0_hecke_algebra M S`; `complex_ring`;
          `ev:((complex->complex)->complex->complex)->complex`]
         RING_HOMOMORPHISM_RING_OF_NUM) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        SUBGOAL_THEN `complex_ring = complex_ring` SUBST1_TAC THENL
         [REWRITE_TAC[complex_ring; complex_ring];
          REWRITE_TAC[COMPLEX_RING_OF_NUM]];
        ALL_TAC] THEN
      USE_THEN "Q"
       (MP_TAC o SPEC `ring_of_num (gamma0_hecke_algebra M S) p`) THEN
      REWRITE_TAC[RING_OF_NUM] THEN ASM_SMT_TAC[];
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      USE_THEN "tin" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `(ev:((complex->complex)->complex->complex)->complex)
          (heckerest M (hecke l 2)) = qcoefficient (&1) f l`
      (SUBST1_TAC o SYM) THENL
       [USE_THEN "tl" MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub (gamma0_hecke_algebra M S) (heckerest M (hecke l 2))
          (ring_of_int (gamma0_hecke_algebra M S) (ec_ap w l)) IN
        ring_carrier(gamma0_hecke_algebra M S)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_OF_INT]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub (ring_of_integers complex_ring) =
        ring_sub complex_ring /\
        Cx(real_of_int(ec_ap w l)) =
        ring_of_int complex_ring (ec_ap w l)`
       (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ring_of_integers; RING_SUB_SUBRING_GENERATED;
                    COMPLEX_NUMBER_RING_OF_INT] THEN
        REWRITE_TAC[complex_ring; complex_ring];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub complex_ring
          ((ev:((complex->complex)->complex->complex)->complex)
             (heckerest M (hecke l 2)))
          (ring_of_int complex_ring (ec_ap w l)) =
        ev (ring_sub (gamma0_hecke_algebra M S) (heckerest M (hecke l 2))
              (ring_of_int (gamma0_hecke_algebra M S) (ec_ap w l)))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL
         [`gamma0_hecke_algebra M S`; `complex_ring`;
          `ev:((complex->complex)->complex->complex)->complex`]
         RING_HOMOMORPHISM_SUB) THEN
        MP_TAC(ISPECL
         [`gamma0_hecke_algebra M S`; `complex_ring`;
          `ev:((complex->complex)->complex->complex)->complex`]
         RING_HOMOMORPHISM_RING_OF_INT) THEN
        ASM_SIMP_TAC[RING_OF_INT];
        ALL_TAC] THEN
      USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      ASM_SMT_TAC[]]]);;

the_interface := ecresmodhecke_saved_interface;;
