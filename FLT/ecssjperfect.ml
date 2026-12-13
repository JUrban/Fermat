(* ========================================================================= *)
(* Supersingular j-invariants and places of X_0(1): the supersingular j-set  *)
(* is stable under field automorphisms, so over a perfect field of           *)
(* characteristic q it is stable under a -> a^q; and the supersingular       *)
(* places of the function field k(j) of X_0(1) are exactly the places j = a  *)
(* with a supersingular.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)

needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/matroids.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/products.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/hensel.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/ideal_norm.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/numfield.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/integrality.ml";;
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
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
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
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecjinv.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/sl2z.ml";;
needs "Algebra/hopf.ml";;
needs "FLT/ecsupersingj.ml";;
needs "FLT/mf_fldefs.ml";;
needs "FLT/modcurve_charlplace.ml";;

let ecssjperfect_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* If a field monomorphism u carries the j-invariant of a nonsingular curve  *)
(* E over k into the supersingular j-set of k' (characteristic p), then E    *)
(* has no nonzero point of order dividing p: the image curve has the         *)
(* j-invariant u(j(E)) and the map of points is an injective group           *)
(* homomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_MONOMORPHISM_TORSION =
  let EC_JINV_RING_HOMOMORPHISM_FIELD = prove
   (`!k k' (h:A->B) a1 a2 a3 a4 a6.
          field k /\ ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
          a4 IN ring_carrier k /\ a6 IN ring_carrier k
          ==> ec_jinv(k',h a1,h a2,h a3,h a4,h a6) =
              h(ec_jinv(k,a1,a2,a3,a4,a6))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_jinv; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONV_TAC SYM_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
      (ASSUME `field(k:A ring)`)
      (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
    REWRITE_TAC[]) in
  prove
 (`!(k:A ring) (k':B ring) u p a1 a2 a3 a4 a6.
        field k /\ field k' /\ ring_monomorphism(k,k') u /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u(ec_jinv(k,a1,a2,a3,a4,a6)) IN ec_ssjset p k'
        ==> !P. P IN group_carrier(ec_group(k,a1,a2,a3,a4,a6)) /\
                group_pow (ec_group(k,a1,a2,a3,a4,a6)) P p =
                group_id(ec_group(k,a1,a2,a3,a4,a6))
                ==> P = group_id(ec_group(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `P:(A#A)option` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> concl th = `ring_homomorphism(k:A ring,k':B ring) u`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `u:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `u:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `u:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_JINV_RING_HOMOMORPHISM_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(u:A->B)(ec_jinv(k,a1,a2,a3,a4,a6)) IN ec_ssjset p k'` THEN
  REWRITE_TAC[IN_EC_SSJSET] THEN
  DISCH_THEN(MP_TAC o SPECL [`(u:A->B) a1`; `(u:A->B) a2`; `(u:A->B) a3`;
                             `(u:A->B) a4`; `(u:A->B) a6`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ec_map (u:A->B) P`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> can (find_term ((=) `ec_map (u:A->B)`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,a1,a2,a3,a4,a6)`;
      `ec_group(k':B ring,(u:A->B) a1,u a2,u a3,u a4,u a6)`;
      `ec_map (u:A->B)`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`P:(A#A)option`; `p:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[ec_map; FORALL_PAIR_THM; option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The supersingular j-set of a field is stable under every ring             *)
(* automorphism s: s(j) is in it iff j is (apply the previous lemma to s and *)
(* to its inverse).                                                          *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_RING_AUTOMORPHISM = prove
 (`!p (f:A ring) s j.
        field f /\ ring_automorphism f s /\ j IN ring_carrier f
        ==> (s j IN ec_ssjset p f <=> j IN ec_ssjset p f)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[ring_isomorphism; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(f,f) (s:A->A) /\ ring_monomorphism(f,f) t`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    REWRITE_TAC[ring_isomorphism] THEN ASM_MESON_TAC[RING_ISOMORPHISMS_SYM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> concl th = `ring_homomorphism(f:A ring,f) s`)) THEN
  EQ_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_EC_SSJSET] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:A`,`:B`] EC_SSJSET_MONOMORPHISM_TORSION) THENL
   [MAP_EVERY EXISTS_TAC [`f:A ring`; `s:A->A`];
    MAP_EVERY EXISTS_TAC [`f:A ring`; `t:A->A`]] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Over a perfect field of characteristic q, a^q is a supersingular          *)
(* j-invariant iff a is (the Frobenius map is an automorphism).              *)
(* ------------------------------------------------------------------------- *)

let EC_SSJSET_POW_IFF_PERFECT_FIELD = prove
 (`!(f:A ring) q a.
        perfect_field f /\ prime q /\ ring_char f = q /\ a IN ring_carrier f
        ==> (ring_pow f a q IN ec_ssjset q f <=> a IN ec_ssjset q f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` PERFECT_FIELD_EQ_FROBENIUS_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `f:A ring`; `\x. ring_pow (f:A ring) x q`; `a:A`]
    EC_SSJSET_RING_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The place j = a of k(j) is a place of x0_function_field k 1 over k.       *)
(* ------------------------------------------------------------------------- *)

let CHAR_L_GEOM_PLACE_OF_POINT_CURVE_PLACE =
  let X0_FUNCTION_FIELD_FIELD_EXTENSION = prove
   (`!(k:A ring) n.
          field k /\ ~(n = 0)
          ==> field_extension (k,x0_function_field k n) (laurent_const k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
    ASM_SIMP_TAC[field_extension; x0_function_field; FIELD_SUBFIELD_GENERATED;
                 LAURENT_FIELD] THEN
    SUBGOAL_THEN
     `IMAGE (laurent_const k) (ring_carrier k) UNION
      {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))} SUBSET
      ring_carrier(laurent_field k)`
    (ASSUME_TAC o MATCH_MP SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                  NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
      ALL_TAC] THEN
    REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (k,laurent_field k) (laurent_const (k:A ring))` THEN
      REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP
       (SET_RULE `(s:B->bool) UNION t SUBSET u ==> s SUBSET u`));
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!c:A. c IN ring_carrier k
              ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
       (fun th -> ASM_MESON_TAC[th]) THEN
      ASM_SIMP_TAC[]]) in
  prove
 (`!(k:A ring) a.
        field k /\ a IN ring_carrier k
        ==> curve_place (k,x0_function_field k 1) (laurent_const k)
                        (char_l_geom_place_of_point k a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `1`] X0_FUNCTION_FIELD_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[ARITH_EQ; field_extension] THEN STRIP_TAC THEN
  REWRITE_TAC[char_l_geom_place_of_point; char_l_geom_place_equiv] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_EQUIV_CHAR_L_ONE_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC
    `g':(((1->num)->A)#((1->num)->A)->bool)->
        ((1->num)->A)#((1->num)->A)->bool` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  MATCH_MP_TAC CURVE_PLACE_ISOMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} o poly_const k`;
    `I:A->A`;
    `g':(((1->num)->A)#((1->num)->A)->bool)->
        ((1->num)->A)#((1->num)->A)->bool`] THEN
  ASM_SIMP_TAC[IMAGE_I; I_THM] THEN
  MATCH_MP_TAC CURVE_PLACE_RATFUNC_PLACE THEN
  ASM_SIMP_TAC[RATFUNC_X_MINUS_A]);;

(* ------------------------------------------------------------------------- *)
(* A place of k(j) = x0_function_field k 1 is supersingular in               *)
(* characteristic q iff it is the place j = a for a supersingular            *)
(* j-invariant a.                                                            *)
(* ------------------------------------------------------------------------- *)

the_interface := ecssjperfect_saved_interface;;
