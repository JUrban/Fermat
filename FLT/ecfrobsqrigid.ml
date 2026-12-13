(* ========================================================================= *)
(* Frobenius squared on an elliptic curve E over an algebraically closed     *)
(* field of characteristic q with no nonzero q-torsion: E^(q^2) (the curve   *)
(* with coefficients raised to q^2) is a coordinate change of E              *)
(* (EC_FROBSQ_COV_CURVE_MATCH, q odd; EC_FROBSQ_COV_CURVE_MATCH_CHAR2,       *)
(* q = 2; via EC_FROBSQ_COV_B_MATCH), and under it the q^2-power             *)
(* Frobenius map of points is [q] or -[q] after the change of                *)
(* coordinates (EC_FROBSQ_COV_POINT_SIGN, EC_FROBSQ_RIGIDITY).               *)
(* EC_PSI2SQ_ROOT_POW_QSQ (a root e of psi_2^2 has e^(q^2) = c e + s) is the *)
(* local lemma UCG_TORS2_FROB of EC_SUPERSINGULAR_J_POW_QSQ in               *)
(* FLT/ecsupersingj.ml, copied as a top-level theorem.                       *)
(* ========================================================================= *)

let ecfrobsqrigid_saved_interface = !the_interface;;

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
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Elliptic/velu.ml";;
needs "Elliptic/veluiso.ml";;
needs "Elliptic/kohel.ml";;
needs "Elliptic/ecdual.ml";;
needs "Elliptic/tatemod.ml";;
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
needs "Elliptic/ecjinv.ml";;
needs "Elliptic/ecfrob.ml";;
needs "Elliptic/supersing.ml";;
needs "FLT/ecdivmul.ml";;
needs "FLT/ecfrobzmul.ml";;
needs "FLT/ecgoodmodel.ml";;
needs "FLT/ecnotorsionpsi.ml";;
prioritize_num();;

let EC_PSI2SQ_ROOT_POW_QSQ =
  (* UCG_TORS2_FROB: a root e of ec_psisq 2 satisfies e^(q^2) = c e + s. *)
  prove
   (`!(f:A ring) a1 a2 a3 a4 a6 q c s e.
       algebraically_closed_field f /\ prime q /\ ring_char f = q /\ ~(q = 2)
           /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\ ~(c = ring_0 f) /\
       ec_psisq(f,a1,a2,a3,a4,a6) (&q) = poly_const f c /\
       s IN ring_carrier f /\
       (!x. x IN ring_carrier f
            ==> poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) (&q)) x =
                ring_sub f (ring_pow f x (q EXP 2)) s) /\
       e IN ring_carrier f /\
       poly_eval f (ec_psisq(f,a1,a2,a3,a4,a6) (&2)) e = ring_0 f
       ==> ring_pow f e (q EXP 2) = ring_add f (ring_mul f c e) s`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
        THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`]
        EC_ALGCLOSED_X_POINT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `y:A`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
    SUBGOAL_THEN
     `SOME(e:A,y) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))` ASSUME_TAC
         THENL
     [SUBGOAL_THEN
       `group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) =
        ec_curve(f,a1,a2,a3,a4,a6)` SUBST1_TAC THENL
       [MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN ASM_REWRITE_TAC[ec_nonsingular];
        ASM_REWRITE_TAC[IN]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) (SOME(e,y)) 2 = NONE`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`;
         `y:A`] EC_DOUBLE_EQ_NONE_PSI2SQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_zpow (ec_group(f:A ring,a1,a2,a3,a4,a6)) (SOME(e,y)) (&q) =
         SOME(e,y)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_ZPOW_POW] THEN
      MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[group_pow] THEN
          ASM_SIMP_TAC[GROUP_POW_MUL] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
          EC_GROUP) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
      REWRITE_TAC[GROUP_POW_ID] THEN ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`;
        `y:A`; `&q:int`] EC_ZPOW_DIVPOLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `e:A`;
          `y:A`; `&q:int`] EC_PSI_AT_SQ) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`)]
          THEN
      SPEC_TAC(`ec_psi_at (f:A ring,a1,a2,a3,a4,a6) (&q) (e,y)`,`z:A`) THEN
      GEN_TAC THEN ASM_CASES_TAC `z:A = ring_0 f` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      UNDISCH_TAC `~(c:A = ring_0 f)` THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[injectivity "option"; PAIR_EQ] THEN
    REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`);
                ring_div] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':A` (MP_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A`] FIELD_MUL_RINV) THEN ASM_REWRITE_TAC[]
        THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `e:A`; `q EXP 2`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow f (e:A) (q EXP 2)`,`E:A`) THEN
    SPEC_TAC(`ring_inv f (c:A)`,`r:A`) THEN
    REPEAT GEN_TAC THEN
    MP_TAC(RING_RULE
     `ring_mul f c r = ring_1 f /\ e = ring_mul f (ring_sub f E s) r
      ==> E = ring_add f (ring_mul f c e) (s:A)`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let EC_FROBSQ_COV_B_MATCH = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 q c s u s1 t1.
     algebraically_closed_field f /\ prime q /\ ring_char f = q /\ ~(q = 2) /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
     c IN ring_carrier f /\ ~(c = ring_0 f) /\
     ec_psisq(f,a1,a2,a3,a4,a6) (&q) = poly_const f c /\
     s IN ring_carrier f /\
     (!x. x IN ring_carrier f
          ==> poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) (&q)) x =
              ring_sub f (ring_pow f x (q EXP 2)) s) /\
     u IN ring_carrier f /\ ring_mul f c (ring_pow f u 2) = ring_1 f /\
     s1 IN ring_carrier f /\ t1 IN ring_carrier f
     ==> ec_b2(ec_cov(f,a1,a2,a3,a4,a6)
                (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1)) =
         ring_pow f (ec_b2(f,a1,a2,a3,a4,a6)) (q EXP 2) /\
         ec_b4(ec_cov(f,a1,a2,a3,a4,a6)
                (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1)) =
         ring_pow f (ec_b4(f,a1,a2,a3,a4,a6)) (q EXP 2) /\
         ec_b6(ec_cov(f,a1,a2,a3,a4,a6)
                (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1)) =
         ring_pow f (ec_b6(f,a1,a2,a3,a4,a6)) (q EXP 2)`,
  let HYPS_RING_TAC (hs:term list) : tactic =
    fun (asl,w as g) ->
      (MP_TAC(RING_RULE (mk_imp(list_mk_conj hs,w))) THEN
       ASM_REWRITE_TAC[]) g in
  let HOM_TAC = FIRST_ASSUM(fun hth ->
    match concl hth with
      Comb(Comb(Const("ring_homomorphism",_),_),_) ->
        ASM_SIMP_TAC
         (map (fun t -> BETA_RULE(MATCH_MP t hth))
           [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB;
            RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_NEG;
            RING_HOMOMORPHISM_RING_OF_NUM] @
          [RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_OF_NUM])
    | _ -> failwith "HOM_TAC") in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) = 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_TWO_TORSION_ROOTS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:A` (X_CHOOSE_THEN `e2:A`
    (X_CHOOSE_THEN `e3:A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY (fun e ->
    SUBGOAL_THEN
     (subst [e,`e:A`]
       `ring_pow f (e:A) (q EXP 2) = ring_add f (ring_mul f c e) s`)
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `q:num`; `c:A`; `s:A`; e] EC_PSI2SQ_ROOT_POW_QSQ) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[EC_PSISQ_EVAL_2] THEN
      W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC])
   [`e1:A`; `e2:A`; `e3:A`] THEN
  SUBGOAL_THEN `ring_homomorphism(f,f) (\x:A. ring_pow f x (q EXP 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `2`] RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul f c (ring_pow f (ring_0 f) 2) = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `r = ring_neg f (ring_mul f s (ring_pow f u 2)):A` THEN
  SUBGOAL_THEN `r IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(ec_cov(f:A ring,a1,a2,a3,a4,a6) (u,r,s1,t1)) =
    ring_mul f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                (ring_mul f (ring_of_num f 12) r))
     (ring_pow f (ring_inv f u) 2) /\
    ec_b4(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s1,t1)) =
    ring_mul f (ring_add f (ec_b4(f,a1,a2,a3,a4,a6))
                (ring_add f (ring_mul f r (ec_b2(f,a1,a2,a3,a4,a6)))
                            (ring_mul f (ring_of_num f 6) (ring_pow f r 2))))
     (ring_pow f (ring_inv f u) 4) /\
    ec_b6(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s1,t1)) =
    ring_mul f (ring_add f (ec_b6(f,a1,a2,a3,a4,a6))
                (ring_add f (ring_mul f (ring_of_num f 2)
                              (ring_mul f r (ec_b4(f,a1,a2,a3,a4,a6))))
                 (ring_add f (ring_mul f (ring_pow f r 2)
                               (ec_b2(f,a1,a2,a3,a4,a6)))
                             (ring_mul f (ring_of_num f 4)
                               (ring_pow f r 3)))))
     (ring_pow f (ring_inv f u) 6)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ec_cov; ec_b2; ec_b4; ec_b6; ring_div] THEN
    ASM_SIMP_TAC[RING_INV_POW] THEN REPEAT CONJ_TAC THEN
    W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f e2 e3 IN ring_carrier f /\
    ring_add f e1 (ring_add f e2 e3) IN ring_carrier f /\
    ring_mul f e2 e3 IN ring_carrier f /\
    ring_mul f e1 (ring_mul f e2 e3) IN ring_carrier f /\
    ring_mul f e1 e2 IN ring_carrier f /\ ring_mul f e1 e3 IN ring_carrier f /\
    ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3) IN ring_carrier f /\
    ring_add f (ring_mul f e1 e2)
     (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3)) IN
    ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN HOM_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "r" THEN REPEAT CONJ_TAC THEN
  HYPS_RING_TAC
   [`ring_mul f c (ring_pow f u 2) = ring_1 (f:A ring)`;
    `ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`]);;

let EC_FROBSQ_COV_CURVE_MATCH = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 q c s u.
     algebraically_closed_field f /\ prime q /\ ring_char f = q /\ ~(q = 2) /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
     c IN ring_carrier f /\ ~(c = ring_0 f) /\
     ec_psisq(f,a1,a2,a3,a4,a6) (&q) = poly_const f c /\
     s IN ring_carrier f /\
     (!x. x IN ring_carrier f
          ==> poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) (&q)) x =
              ring_sub f (ring_pow f x (q EXP 2)) s) /\
     u IN ring_carrier f /\ ring_mul f c (ring_pow f u 2) = ring_1 f
     ==> ?s1 t1. s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
                 ec_cov(f,a1,a2,a3,a4,a6)
                   (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1) =
                 (f,ring_pow f a1 (q EXP 2),ring_pow f a2 (q EXP 2),
                  ring_pow f a3 (q EXP 2),ring_pow f a4 (q EXP 2),
                  ring_pow f a6 (q EXP 2))`,
  let HYPS_RING_TAC (hs:term list) : tactic =
    fun (asl,w as g) ->
      (MP_TAC(RING_RULE (mk_imp(list_mk_conj hs,w))) THEN
       ASM_REWRITE_TAC[]) g in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_TWO_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_of_num f 2) (ring_inv f (ring_of_num f 2)) =
    ring_1 (f:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul f c (ring_pow f (ring_0 f) 2) = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u IN ring_carrier f /\
                ring_inv f (ring_of_num f 2) IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(f,f) (\x:A. ring_pow f x (q EXP 2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `2`] RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
    ASM_REWRITE_TAC[ring_endomorphism];
    ALL_TAC] THEN
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC (mk_eq(v,mk_comb(mk_comb(mk_comb(`ring_pow:A ring->A->num->A`,
      `f:A ring`),a),`q EXP 2`))))
   [`A1:A`,`a1:A`; `A2:A`,`a2:A`; `A3:A`,`a3:A`; `A4:A`,`a4:A`;
    `A6:A`,`a6:A`] THEN
  SUBGOAL_THEN
   `A1 IN ring_carrier f /\ A2 IN ring_carrier f /\ A3 IN ring_carrier f /\
    A4 IN ring_carrier f /\ A6 IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A1"; "A2"; "A3"; "A4"; "A6"] THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `r = ring_neg f (ring_mul f s (ring_pow f u 2)):A` THEN
  SUBGOAL_THEN `r IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(ring_of_num f 4 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num f 4 = ring_mul f (ring_of_num f 2) (ring_of_num (f:A ring) 2)`
    SUBST1_TAC THENL
     [MATCH_ACCEPT_TAC(RING_RULE
       `ring_of_num f 4 =
        ring_mul f (ring_of_num f 2) (ring_of_num (f:A ring) 2)`);
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x1 x2 x3 x4 x6 y1 y2 y3 y4 y6:A.
      x1 IN ring_carrier f /\ x2 IN ring_carrier f /\ x3 IN ring_carrier f /\
      x4 IN ring_carrier f /\ x6 IN ring_carrier f /\
      y1 IN ring_carrier f /\ y2 IN ring_carrier f /\ y3 IN ring_carrier f /\
      y4 IN ring_carrier f /\ y6 IN ring_carrier f /\
      x1 = y1 /\ x3 = y3 /\
      ec_b2(f,x1,x2,x3,x4,x6) = ec_b2(f,y1,y2,y3,y4,y6) /\
      ec_b4(f,x1,x2,x3,x4,x6) = ec_b4(f,y1,y2,y3,y4,y6) /\
      ec_b6(f,x1,x2,x3,x4,x6) = ec_b6(f,y1,y2,y3,y4,y6)
      ==> (f,x1,x2,x3,x4,x6) = (f,y1,y2,y3,y4,y6)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6; PAIR_EQ] THEN
    DISCH_THEN(fun th ->
      let hs = filter is_eq (conjuncts(concl th)) in
      STRIP_ASSUME_TAC th THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
      EXISTS_TAC `ring_of_num f 4:A` THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
      W(fun (_,w) -> MP_TAC(RING_RULE(mk_imp(list_mk_conj hs,w)))) THEN
      ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul f (ring_sub f (ring_mul f u A1) a1)
     (ring_inv f (ring_of_num f 2)):A` THEN
  EXISTS_TAC
   `ring_mul f (ring_sub f (ring_sub f
      (ring_mul f (ring_pow f u 3) A3) a3)
      (ring_mul f r a1))
     (ring_inv f (ring_of_num f 2)):A` THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [CONJ_TAC THEN RING_CARRIER_TAC THEN ASM_SIMP_TAC[RING_INV; RING_OF_NUM];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:num`; `c:A`; `s:A`; `u:A`;
   `ring_mul f (ring_sub f (ring_mul f u A1) a1)
     (ring_inv f (ring_of_num f 2)):A`;
   `ring_mul f (ring_sub f (ring_sub f
      (ring_mul f (ring_pow f u 3) A3) a3)
      (ring_mul f r a1))
     (ring_inv f (ring_of_num f 2)):A`] EC_FROBSQ_COV_B_MATCH) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `\x:A. ring_pow f x (q EXP 2)`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_B_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  STRIP_TAC THEN REWRITE_TAC[ec_cov] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_cov]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(RING_CARRIER_TAC THEN ASM_SIMP_TAC[RING_INV; RING_OF_NUM; RING_POW] THEN
      NO_TAC) THEN
  REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_INV_POW] THEN
  HYPS_RING_TAC
   [`ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`;
    `ring_mul f (ring_of_num f 2) (ring_inv f (ring_of_num f 2)) =
     ring_1 (f:A ring)`]);;

let EC_FROBSQ_COV_CURVE_MATCH_CHAR2 = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 c s u.
     algebraically_closed_field f /\ ring_char f = 2 /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     c IN ring_carrier f /\ ~(c = ring_0 f) /\
     ec_psisq(f,a1,a2,a3,a4,a6) (&2) = poly_const f c /\
     s IN ring_carrier f /\
     (!x. x IN ring_carrier f
          ==> poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) (&2)) x =
              ring_sub f (ring_pow f x (2 EXP 2)) s) /\
     u IN ring_carrier f /\ ring_mul f c (ring_pow f u 2) = ring_1 f
     ==> ?s1 t1. s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
                 ec_cov(f,a1,a2,a3,a4,a6)
                   (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1) =
                 (f,ring_pow f a1 (2 EXP 2),ring_pow f a2 (2 EXP 2),
                  ring_pow f a3 (2 EXP 2),ring_pow f a4 (2 EXP 2),
                  ring_pow f a6 (2 EXP 2))`,
  let CTX_RING_GEN (rw,rwg) : tactic =
    fun (asl,w as g) ->
      let isnum t = match t with
          Comb(Comb(Const("ring_of_num",_),_),n) -> is_numeral n
        | _ -> false in
      let nths = if not rw then [] else
                 filter (fun th -> let t = concl th in
                           is_eq t && isnum(lhs t)) (map snd asl) in
      let bad t = match t with
          Comb(Comb(Comb(Const("ring_pow",_),_),_),e) -> not(is_numeral e)
        | _ -> false in
      let ok th = let tm = concl th in
        is_eq tm && type_of(lhs tm) = `:A` && not(isnum(lhs tm)) &&
        not(can (find_term bad) tm) in
      let hths = map (CONV_RULE(REWRITE_CONV nths))
                     (filter ok (map snd asl)) in
      let gths = if rwg then nths else [] in
      let w' = rhs(concl(REWRITE_CONV gths w)) in
      let htm = list_mk_conj(map concl hths) in
      let rth = RING_RULE (if hths = [] then w' else mk_imp(htm,w')) in
      let fin th = if hths = [] then ACCEPT_TAC th
                   else ACCEPT_TAC(MP th (end_itlist CONJ hths)) in
      let car = REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
                TRY(RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]) in
      (CONV_TAC(REWRITE_CONV gths) THEN
       (if hths <> [] && is_imp(concl rth) &&
           rand(rator(concl rth)) = htm then fin rth
        else if hths = [] && not(is_imp(concl rth)) then fin rth
        else MP_TAC rth THEN ANTS_TAC THENL [car; DISCH_THEN fin])) g in
  let CTX_RING_TAC = CTX_RING_GEN (true,true)
  and CTX_RING0_TAC = CTX_RING_GEN (true,false) in
  let CHAR2_TAC (q:term) : tactic =
    fun (asl,w as g) ->
      let r = rhs w in
      (TRANS_TAC EQ_TRANS
         (mk_comb(mk_comb(`ring_add (f:A ring)`,r),
                  mk_comb(`ring_mul (f:A ring) (ring_of_num f 2)`,q))) THEN
       CONJ_TAC THENL [CTX_RING0_TAC; CTX_RING_TAC]) g in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring) /\
                ring_of_num f 3 = ring_1 f /\ ring_of_num f 4 = ring_0 f`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM RING_OF_NUM_MOD] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[RING_OF_NUM_0; RING_OF_NUM_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`] EC_PSISQ_EVAL_2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 f:A`] EC_PSISQ_EVAL_2) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`)]
  THEN REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `a1 = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `ring_pow f a1 2 = ring_0 (f:A ring)` MP_TAC THENL
     [CTX_RING_TAC; ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `c = ring_pow f a3 2:A` ASSUME_TAC THENL
   [CTX_RING_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let t = concl th in is_eq t && lhs t = `c:A` &&
                        not(rhs t = `ring_pow (f:A ring) a3 2`)))) THEN
  SUBGOAL_THEN `ring_mul f a3 u = ring_1 (f:A ring)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow f (ring_sub f (ring_mul f a3 u) (ring_1 f)) 2 =
      ring_0 (f:A ring)`
    MP_TAC THENL
     [CHAR2_TAC `ring_sub f (ring_1 f) (ring_mul f a3 u):A`;
      MP_TAC(ISPECL [`f:A ring`; `ring_sub f (ring_mul f a3 u) (ring_1 f):A`;
                     `2`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1; ARITH_EQ; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u = a3:A` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s = ec_b8(f,ring_0 f,a2,a3,a4,a6):A` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `poly_eval f (ec_bigphi(f,ring_0 f,a2,a3,a4,a6) (&2)) (ring_0 f) =
      ring_sub f (ring_pow f (ring_0 f) (2 EXP 2)) (s:A)`
    MP_TAC THENL [ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[EC_BIGPHI_EVAL; RING_0; POLY_EVAL_CONST; RING_POW] THEN
    CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; ARITH] THEN
    ASM_SIMP_TAC[EC_PREPSI_EVAL_3; EC_PREPSI_EVAL_012; RING_0] THEN
    REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8] THEN
    DISCH_TAC THEN REWRITE_TAC[ec_b8] THEN CTX_RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = ring_neg f (ring_mul f s (ring_pow f u 2)):A` THEN
  SUBGOAL_THEN `r IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a3:A`;
    `ring_sub f (ring_add f (ring_add f (ring_add f a6 (ring_mul f r a4))
       (ring_mul f (ring_pow f r 2) a2)) (ring_pow f r 3))
       (ring_mul f (ring_pow f a6 4) (ring_pow f u 6)):A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `ring_mul f (ring_sub f (ring_add f a4 (ring_pow f r 2))
      (ring_mul f (ring_pow f a4 4) (ring_pow f u 4))) u:A` THEN
  EXISTS_TAC `t1:A` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ec_cov; PAIR_EQ; ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW] THEN
  UNDISCH_TAC `ring_neg f (ring_mul f s (ring_pow f u 2)) = r:A` THEN
  UNDISCH_TAC `s = ec_b8(f,ring_0 f,a2,a3,a4,a6):A` THEN
  REWRITE_TAC[ec_b8] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST [CTX_RING_TAC;
         CHAR2_TAC
          `ring_add f (ring_sub f (ring_sub f (ring_add f
             (ring_neg f (ring_pow f a2 4))
             (ring_mul f (ring_mul f (ring_mul f (ring_of_num f 2)
               (ring_pow f a2 3)) (ring_pow f a4 2)) (ring_pow f u 2)))
             (ring_mul f (ring_mul f (ring_mul f (ring_of_num f 2)
               (ring_pow f a2 2)) (ring_pow f a4 4)) (ring_pow f u 4)))
             (ring_mul f (ring_pow f a2 2) a4))
             (ring_mul f (ring_mul f (ring_mul f (ring_of_num f 2) a2)
               (ring_pow f a4 3)) (ring_pow f u 2)):A`]);;

let EC_FROBSQ_COV_POINT_SIGN = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 q c s u s1 t1.
     algebraically_closed_field f /\ prime q /\ ring_char f = q /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
     c IN ring_carrier f /\ ~(c = ring_0 f) /\
     ec_psisq(f,a1,a2,a3,a4,a6) (&q) = poly_const f c /\
     s IN ring_carrier f /\
     (!x. x IN ring_carrier f
          ==> poly_eval f (ec_bigphi(f,a1,a2,a3,a4,a6) (&q)) x =
              ring_sub f (ring_pow f x (q EXP 2)) s) /\
     u IN ring_carrier f /\ ring_mul f c (ring_pow f u 2) = ring_1 f /\
     s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
     ec_cov(f,a1,a2,a3,a4,a6)
       (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1) =
     (f,ring_pow f a1 (q EXP 2),ring_pow f a2 (q EXP 2),
      ring_pow f a3 (q EXP 2),ring_pow f a4 (q EXP 2),ring_pow f a6 (q EXP 2))
     ==> (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
              ==> ec_map (\x. ring_pow f x (q EXP 2)) P =
                  ec_cov_point f
                   (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1)
                   (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P q)) \/
         (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
              ==> ec_map (\x. ring_pow f x (q EXP 2)) P =
                  group_inv
                   (ec_group(f,ring_pow f a1 (q EXP 2),ring_pow f a2 (q EXP 2),
                             ring_pow f a3 (q EXP 2),ring_pow f a4 (q EXP 2),
                             ring_pow f a6 (q EXP 2)))
                   (ec_cov_point f
                     (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1)
                     (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P q)))`,
  let HYPS_RING_TAC (hs:term list) : tactic =
    fun (asl,w as g) ->
      (MP_TAC(RING_RULE (mk_imp(list_mk_conj hs,w))) THEN
       ASM_REWRITE_TAC[]) g in
  let HOMIN_TAC : tactic =
    fun (asl,w as g) ->
      let ff = rator(lhand w) in
      let ok th = let c = concl th in
        is_comb c && rand c = ff &&
        (try fst(dest_const(rator(rator c))) = "group_homomorphism"
         with Failure _ -> false) in
      let hth = find ok (map snd asl) in
      let ceq th = let c = concl th in is_eq c &&
        (try fst(dest_const(rator(lhs c))) = "group_carrier"
         with Failure _ -> false) in
      let ceqs = filter ceq (map snd asl) in
      (REWRITE_TAC(map GSYM ceqs) THEN
       MATCH_MP_TAC (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
        (CONJUNCT1(GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] hth)))) g in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `~(u = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul f c (ring_pow f (ring_0 f) 2) = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f u (ring_inv f u) = ring_1 (f:A ring) /\
                ring_mul f c (ring_inv f c) = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u IN ring_carrier f /\
                ring_inv f c IN ring_carrier (f:A ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC (mk_eq(v,mk_comb(mk_comb(mk_comb(`ring_pow:A ring->A->num->A`,
      `f:A ring`),a),`q EXP 2`))))
   [`A1:A`,`a1:A`; `A2:A`,`a2:A`; `A3:A`,`a3:A`; `A4:A`,`a4:A`;
    `A6:A`,`a6:A`] THEN
  SUBGOAL_THEN
   `A1 IN ring_carrier f /\ A2 IN ring_carrier f /\ A3 IN ring_carrier f /\
    A4 IN ring_carrier f /\ A6 IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A1"; "A2"; "A3"; "A4"; "A6"] THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC `r = ring_neg f (ring_mul f s (ring_pow f u 2)):A` THEN
  SUBGOAL_THEN `r IN ring_carrier (f:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `h = \x:A. ring_pow f x (q EXP 2)` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s1:A`; `t1:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A#A)option->(A#A)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                       ec_group(f,A1,A2,A3,A4,A6)) (ec_map (h:A->A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `h:A->A`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_MAP_GROUP_HOMOMORPHISM) THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `2`] RING_MONOMORPHISM_FROBENIUS_ITERATE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `A1:A`; `A2:A`; `A3:A`; `A4:A`; `A6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
        ==> ec_map (h:A->A) P =
              ec_cov_point f (u,r,s1,t1)
               (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P q) \/
            ec_map h P =
              group_inv (ec_group(f,A1,A2,A3,A4,A6))
               (ec_cov_point f (u,r,s1,t1)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P q))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FORALL_OPTION; FORALL_PAIR_THM] THEN CONJ_TAC THENL
     [DISCH_TAC THEN DISJ1_TAC THEN REWRITE_TAC[ec_map] THEN
      SUBGOAL_THEN
       `group_pow (ec_group(f,a1,a2,a3,a4,a6)) NONE q = NONE:(A#A)option`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `NONE:(A#A)option = group_id(ec_group(f,a1,a2,a3,a4,a6))`
        SUBST1_TAC THENL
         [ASM_REWRITE_TAC[]; REWRITE_TAC[GROUP_POW_ID]];
        REWRITE_TAC[ec_cov_point]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[IN] THEN
    REWRITE_TAC[ec_points] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve] o
      check (fun th -> let c = fst(strip_comb(concl th)) in
                       is_const c && fst(dest_const c) = "ec_curve")) THEN
    SUBGOAL_THEN `SOME(x:A,y:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN; ec_points]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `&q:int`] EC_ZPOW_DIVPOLY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x:A`; `y:A`; `&q:int`] EC_PSI_AT_SQ) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`)]
      THEN
      SPEC_TAC(`ec_psi_at (f:A ring,a1,a2,a3,a4,a6) (&q) (x,y)`,`z:A`) THEN
      GEN_TAC THEN ASM_CASES_TAC `z:A = ring_0 f` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      UNDISCH_TAC `~(c:A = ring_0 f)` THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_POW] THEN
    REWRITE_TAC[MATCH_MP POLY_EVAL_CONST (ASSUME `(c:A) IN ring_carrier f`)]
    THEN
    DISCH_THEN(X_CHOOSE_THEN `y':A` (fun th -> REWRITE_TAC[th] THEN
      ASSUME_TAC th)) THEN
    SUBGOAL_THEN `y':A IN ring_carrier f` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y)) q IN
        ec_points(f,a1,a2,a3,a4,a6)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                       `SOME(x:A,y:A)`; `q:num`] GROUP_POW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[IN; ec_points];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN; ec_points; ec_curve] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ec_cov_point; ec_map] THEN EXPAND_TAC "h" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div f (ring_sub f (ring_div f (ring_sub f (ring_pow f x (q EXP 2)) s)
                    c) r) (ring_pow f u 2) =
      ring_pow f x (q EXP 2):A`
    ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_INV_POW] THEN
      SUBGOAL_THEN `ring_pow f (x:A) (q EXP 2) IN ring_carrier f` MP_TAC
      THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      SPEC_TAC(`ring_pow f (x:A) (q EXP 2)`,`X:A`) THEN
      REPEAT STRIP_TAC THEN
      HYPS_RING_TAC
       [`ring_mul f c (ring_pow f u 2) = ring_1 (f:A ring)`;
        `ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`;
        `ring_mul f c (ring_inv f c) = ring_1 (f:A ring)`;
        `ring_neg f (ring_mul f s (ring_pow f u 2)) = r:A`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `A1:A`; `A2:A`; `A3:A`; `A4:A`; `A6:A`]
      EC_GROUP_SAME_X) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ec_cov_point f (u,r,s1,t1)
         (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y)) q) IN
        group_carrier(ec_group(f,A1,A2,A3,A4,A6))`
      MP_TAC THENL
       [HOMIN_TAC THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[ec_cov_point] THEN
      ASM_REWRITE_TAC[IN; ec_points] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_map (h:A->A) (SOME(x,y)) IN
      group_carrier(ec_group(f,A1,A2,A3,A4,A6))`
    MP_TAC THENL
     [HOMIN_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "h" THEN REWRITE_TAC[ec_map; IN;
      ec_points] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `(g:(A#A)option->(A#A)option) o ec_map (h:A->A)`;
                 `\P. group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) P q`]
    GROUP_HOMS_ALL_EQ_OR_ALL_INV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_EC_GROUP; ABELIAN_GROUP_HOMOMORPHISM_POWERING] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `ec_group(f:A ring,A1,A2,A3,A4,A6)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[GROUP_POW];
      DISJ2_TAC THEN
      W(fun (_,w) -> MP_TAC(ISPECL [`ec_group(f:A ring,A1,A2,A3,A4,A6)`;
        `ec_group(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->(A#A)option`]
        GROUP_HOMOMORPHISM_INV)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> W(fun (_,w) ->
        MP_TAC(SPEC (rand(rand(lhand w))) th))) THEN
      ANTS_TAC THENL
       [HOMIN_TAC THEN MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[GROUP_POW]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN
  (DISCH_TAC THEN X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ec_cov_point f (u:A,r,s1,t1)`) THEN
  SUBGOAL_THEN
   `ec_map (h:A->A) P IN group_carrier(ec_group(f,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [HOMIN_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(f:A ring,A1,A2,A3,A4,A6)`; `ec_cov_point f (u:A,r,s1,t1)`]
    GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[GROUP_POW]));;

let EC_FROBSQ_RIGIDITY = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 q.
     algebraically_closed_field f /\ prime q /\ ring_char f = q /\
     a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
     a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
     ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
     (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) P q =
          group_id(ec_group(f,a1,a2,a3,a4,a6))
          ==> P = group_id(ec_group(f,a1,a2,a3,a4,a6)))
     ==> ?u r s t.
           (u,r,s,t) IN ec_covs f /\
           ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) =
           (f,ring_pow f a1 (q EXP 2),ring_pow f a2 (q EXP 2),
            ring_pow f a3 (q EXP 2),ring_pow f a4 (q EXP 2),
            ring_pow f a6 (q EXP 2)) /\
           ((!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
                 ==> ec_map (\x. ring_pow f x (q EXP 2)) P =
                     group_pow
                      (ec_group(f,ring_pow f a1 (q EXP 2),
                        ring_pow f a2 (q EXP 2),ring_pow f a3 (q EXP 2),
                        ring_pow f a4 (q EXP 2),ring_pow f a6 (q EXP 2)))
                      (ec_cov_point f (u,r,s,t) P) q) \/
            (!P. P IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))
                 ==> ec_map (\x. ring_pow f x (q EXP 2)) P =
                     group_inv
                      (ec_group(f,ring_pow f a1 (q EXP 2),
                        ring_pow f a2 (q EXP 2),ring_pow f a3 (q EXP 2),
                        ring_pow f a4 (q EXP 2),ring_pow f a6 (q EXP 2)))
                      (group_pow
                        (ec_group(f,ring_pow f a1 (q EXP 2),
                          ring_pow f a2 (q EXP 2),ring_pow f a3 (q EXP 2),
                          ring_pow f a4 (q EXP 2),ring_pow f a6 (q EXP 2)))
                        (ec_cov_point f (u,r,s,t) P) q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `&q:int`] EC_PSISQ_CONST_OF_NO_TORSION) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:num`] EC_BIGPHI_EQ_POW_QSQ_SUB_OF_NO_TORSION) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_inv f c:A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ASM_SIMP_TAC[RING_0; RING_INV; RING_MUL_LZERO; RING_ADD_RZERO;
               RING_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_pow f u 2 = ring_inv f c:A` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_add f (ring_pow f u 2) (ring_mul f (ring_0 f) u) = ring_inv f c:A`
    THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f c (ring_pow f u 2) = ring_1 (f:A ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_mul f c (ring_pow f (ring_0 f) 2) = ring_1 (f:A ring)` THEN
    SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO;
             ASSUME `(c:A) IN ring_carrier f`] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s1 t1. s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
            ec_cov(f,a1,a2,a3,a4,a6)
              (u,ring_neg f (ring_mul f s (ring_pow f u 2)),s1,t1) =
            (f,ring_pow f a1 (q EXP 2),ring_pow f a2 (q EXP 2),
             ring_pow f a3 (q EXP 2),ring_pow f a4 (q EXP 2),
             ring_pow f a6 (q EXP 2):A)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `q = 2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MATCH_MP_TAC EC_FROBSQ_COV_CURVE_MATCH_CHAR2 THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_FROBSQ_COV_CURVE_MATCH THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:num`; `c:A`; `s:A`; `u:A`; `s1:A`; `t1:A`]
    EC_FROBSQ_COV_POINT_SIGN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`u:A`; `ring_neg f (ring_mul f s (ring_pow f u 2)):A`; `s1:A`; `t1:A`]
  THEN ASM_REWRITE_TAC[IN_EC_COVS] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `ring_neg f (ring_mul f s (ring_pow f u 2)):A`;
                 `s1:A`; `t1:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN
  DISCH_TAC THEN X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(fun (_,w) -> MP_TAC(ISPECL
    [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
     `ec_group(f,ring_pow f a1 (q EXP 2),ring_pow f a2 (q EXP 2),
               ring_pow f a3 (q EXP 2),ring_pow f a4 (q EXP 2),
               ring_pow f a6 (q EXP 2):A)`;
     `ec_cov_point f (u,ring_neg f (ring_mul f s (ring_pow f u 2)),
                      s1,t1:A)`] GROUP_HOMOMORPHISM_POW)) THEN
  UNDISCH_THEN
   `!x y. x IN group_carrier (ec_group (f:A ring,a1,a2,a3,a4,a6)) /\
          y IN group_carrier (ec_group (f,a1,a2,a3,a4,a6)) /\
          ec_cov_point f (u,ring_neg f (ring_mul f s (ring_inv f c)),s1,t1) x =
          ec_cov_point f (u,ring_neg f (ring_mul f s (ring_inv f c)),s1,t1) y
          ==> x = y` (K ALL_TAC) THEN
  UNDISCH_THEN
   `!P. P IN group_carrier (ec_group (f:A ring,a1,a2,a3,a4,a6)) /\
        group_pow (ec_group (f,a1,a2,a3,a4,a6)) P q =
        group_id (ec_group (f,a1,a2,a3,a4,a6))
        ==> P = group_id (ec_group (f,a1,a2,a3,a4,a6))` (K ALL_TAC) THEN
  ASM_SIMP_TAC[]);;

prioritize_real();;

the_interface := ecfrobsqrigid_saved_interface;;
