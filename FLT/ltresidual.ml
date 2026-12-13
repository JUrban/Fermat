(* ========================================================================= *)
(* Pinning of the residual Deligne-Serre representation (Langlands-Tunnell   *)
(* replacement route): under the residual weight-one hypothesis              *)
(* lt_residual_ds_hyp (over every algebraic closure of Q and every finite    *)
(* field), a Hecke eigensystem matching the explicit GL2(F3)-representation  *)
(* away from a finite set has, at every unramified good prime, Frobenius     *)
(* trace and determinant given by the lift to Z[sqrt(-2)] up to the sign     *)
(* character c. The helper lemmas are top-level theorems in front of it.     *)
(* ========================================================================= *)
(* Pruned for this repository: 87 of the 93 theorems of this file are kept.  *)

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
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/agm.ml";;
needs "Library/pocklington.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/integer.ml";;
needs "100/sqrt.ml";;
needs "Library/ring_det.ml";;
needs "Library/modules.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/integral.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "ANT/ideal_arith.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/integral.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Algebra/completion.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/dedekind_extension.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/primitive.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/rational_field.ml";;
needs "Library/sl2z.ml";;
needs "Library/dickson.ml";;
needs "ANT/hensel.ml";;
needs "Library/rstc.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/decomposition_field.ml";;
needs "FLT/galrep.ml";;
needs "FLT/galrepfrob.ml";;
needs "FLT/frobdensity.ml";;
needs "FLT/eigensystem.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/ltlift.ml";;
needs "FLT/ltcond.ml";;
needs "FLT/idele_frobenius.ml";;
needs "FLT/cyclotomic_reciprocity.ml";;
needs "FLT/adele_l2box.ml";;
needs "FLT/ratidele.ml";;
needs "FLT/mf_character.ml";;
needs "FLT/mf_eisspace.ml";;
needs "FLT/cuspdescent.ml";;
needs "FLT/cuspheckedescent.ml";;
needs "FLT/mf_weightone.ml";;
needs "FLT/dirichletidele.ml";;

(* ------------------------------------------------------------------------- *)
(* Fourteen lemmas of the proof of LT_PINNING_OF_RESIDUAL_DS below that      *)
(* FLT/ltcentralchar.ml uses as well.                                        *)
(* ------------------------------------------------------------------------- *)

let LT_G7_Q8 = prove
 (`!x:int^2^2.
     x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
     ring_matrix_det (integer_mod_ring 3) x = (&1:int) /\
     group_pow (general_linear_group(integer_mod_ring 3)) x 4 =
     ring_matrix_1 (integer_mod_ring 3)
     ==> x IN IMAGE (ring_matrix_map lt_red) lt_p16`,
  REWRITE_TAC[LT_P16_EXPLICIT; IMAGE_CLAUSES; RING_MATRIX_MAP_MAT2; lt_red;
              FST; SND] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_MOD_RING;
              RING_MATRIX_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING;
              IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_G7_SL2F3B = prove
 (`!x:int^2^2.
     x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
     ring_matrix_det (integer_mod_ring 3) x = (&1:int)
     ==> group_pow (general_linear_group(integer_mod_ring 3))
          (group_pow (general_linear_group(integer_mod_ring 3)) x 3) 4 =
         ring_matrix_1 (integer_mod_ring 3) /\
         ring_matrix_det (integer_mod_ring 3)
          (group_pow (general_linear_group(integer_mod_ring 3)) x 3) = &1 /\
         group_pow (general_linear_group(integer_mod_ring 3))
          (ring_matrix_mul (integer_mod_ring 3)
            (ring_mat2 (&1:int) (&0) (&0) (&2))
            (ring_matrix_mul (integer_mod_ring 3) x
              (ring_matrix_mul (integer_mod_ring 3)
                (ring_mat2 (&1:int) (&0) (&0) (&2)) x))) 4 =
         ring_matrix_1 (integer_mod_ring 3) /\
         ring_matrix_det (integer_mod_ring 3)
          (ring_matrix_mul (integer_mod_ring 3)
            (ring_mat2 (&1:int) (&0) (&0) (&2))
            (ring_matrix_mul (integer_mod_ring 3) x
              (ring_matrix_mul (integer_mod_ring 3)
                (ring_mat2 (&1:int) (&0) (&0) (&2)) x))) = &1`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(TOP_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_MOD_RING;
              RING_MATRIX_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_G5_UNRAMIFIED_COFINITE = prove
 (`!L:B ring.
     number_field L
     ==> ?t. FINITE t /\
             !l Q. prime l /\ ~(l IN t) /\
                   prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
                   ==> ramification_index (integer_ring,ring_of_integers L)
                         (ring_of_int L) Q = 1`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP NUMBER_FIELD_FINITE_RAMIFIED_PRIMES th in
    EXISTS_TAC(rand(concl th')) THEN REWRITE_TAC[th']) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `Q:B->bool`; `l:num`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ARITH_RULE `!e:num. 1 <= e /\ ~(1 < e) ==> e = 1`]);;

let LT_G4_HOM_CONJ_TRACE = prove
 (`!(G:H group) (a:A ring) (r:H->A^2^2) c x.
     group_homomorphism(G,general_linear_group a) r /\
     c IN group_carrier G /\ x IN group_carrier G
     ==> ring_matrix_trace a (r(group_conjugation G c x)) =
         ring_matrix_trace a (r x) /\
         ring_matrix_det a (r(group_conjugation G c x)) =
         ring_matrix_det a (r x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `group_homomorphism(G,general_linear_group a) (r:H->A^2^2)` THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `(r:H->A^2^2) c IN group_carrier(general_linear_group (a:A ring)) /\
    (r:H->A^2^2) x IN group_carrier(general_linear_group (a:A ring))`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE]);;

let LT_G4_DEG0 = prove
 (`!(L:B ring) H Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
     ==> prime_ideal
           (ring_of_integers(subfield_generated L (fixed_field L H)))
           {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q} /\
         ~({x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q} =
           {ring_0(subfield_generated L (fixed_field L H))}) /\
         {x | x IN ring_carrier(ring_of_integers
                (subfield_generated L {})) /\
              I x IN {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q}} =
         lt_rat_prime L l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[lt_rat_prime] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [USE_THEN "P0im" (MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:B ring) {}) = ring_0 L /\
                ring_0(subfield_generated (L:B ring) (fixed_field L H)) =
                ring_0 L`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC `fr = frobenius_element(subfield_generated (L:B ring) {},L)
                     I (ring_of_integers L) Q` THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION]
      THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!f. f IN H
                    ==> f IN group_carrier(galois_group
                          (subfield_generated L {},L) (I:B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `H subgroup_of galois_group(subfield_generated L {},L) (I:B->B)`) THEN
    SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated L (fixed_field L H)) =
    fixed_field (L:B ring) H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    SUBGOAL_THEN `f IN group_carrier(galois_group(subfield_generated L {},L) (I:B->B))` MP_TAC THENL
     [ASM_SIMP_TAC[]; SIMP_TAC[IN_GALOIS_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated L {}) SUBSET
    ring_carrier(subfield_generated L (fixed_field L H)) /\
    ring_carrier(subfield_generated L (fixed_field L H)) SUBSET
    ring_carrier(L:B ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; fixed_field; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `f IN group_carrier(galois_group
                      (subfield_generated L {},L) (I:B->B))`
      MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[IN_GALOIS_GROUP; I_THM]] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated L {},
                      subfield_generated L (fixed_field L H)) (I:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; I_THM; IMAGE_I] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers(subfield_generated L (fixed_field L
     H)),
                      ring_of_integers L) (I:B->B) /\
    ring_homomorphism(ring_of_integers(subfield_generated L {}),
       ring_of_integers(subfield_generated L (fixed_field L H))) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  ABBREV_TAC
   `P6 = {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ (x:B) IN Q}`
                    THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated L (fixed_field L H)))
                (P6:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated L (fixed_field L H)):B ring`;
      `ring_of_integers L:B ring`; `I:B->B`; `Q:B->bool`]
     PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (P6:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P6" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; I_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ASSUME
       `ring_homomorphism(ring_of_integers(subfield_generated L {}),
          ring_of_integers(subfield_generated L (fixed_field L H))) (I:B->B)`)
      THEN REWRITE_TAC[ring_homomorphism; IMAGE_I; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      UNDISCH_TAC `(x:B) IN P0` THEN SPEC_TAC(`x:B`,`x:B`) THEN
      REWRITE_TAC[GSYM SUBSET] THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL];
      MP_TAC(ASSUME `IMAGE I P0 SUBSET (Q:B->bool)`) THEN
      REWRITE_TAC[IMAGE_I; SUBSET] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P6 = {ring_0(L:B ring)})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(P0 = {ring_0(L:B ring)})` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(a:B) IN s /\ s SUBSET {a} ==> s = {a}`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM(ASSUME `P6 = {ring_0(L:B ring)}`)] THEN
      MP_TAC(ASSUME `IMAGE I P0 SUBSET (P6:B->bool)`) THEN
      REWRITE_TAC[IMAGE_I]] THEN
    MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated L {}):B ring`;
      `P0:B->bool`] IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
   (ABBREV_TAC
     `J = {x | x IN ring_carrier(ring_of_integers
                    (subfield_generated L {})) /\
               I x IN (P6:B->bool)}` THEN
    SUBGOAL_THEN `proper_ideal (ring_of_integers(subfield_generated L {}):B ring) (J:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated L {}):B
          ring`; `ring_of_integers(subfield_generated L (fixed_field L H)):B
          ring`; `I:B->B`; `P6:B->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[prime_ideal]];
      ALL_TAC] THEN
    SUBGOAL_THEN `P0 SUBSET (J:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `(x:B) IN P0` THEN SPEC_TAC(`x:B`,`x:B`) THEN
        REWRITE_TAC[GSYM SUBSET] THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL];
        MP_TAC(ASSUME `IMAGE I P0 SUBSET (P6:B->bool)`) THEN
        REWRITE_TAC[IMAGE_I; SUBSET; I_THM] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated L {}):B ring`;
        `P0:B->bool`]
      DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_SUBFIELD_GENERATED;
                 RING_OF_INTEGERS] THEN
    REWRITE_TAC[maximal_ideal] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `J:B->bool`) THEN
    ASM_REWRITE_TAC[PSUBSET] THEN MESON_TAC[]));;

let LT_G4_DEGD = prove
 (`!(L:B ring) H Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> residue_degree
           (ring_of_integers(subfield_generated L {}),
            ring_of_integers(subfield_generated L (fixed_field L H))) I
           {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q} =
         lt_rel_deg (galois_group(subfield_generated L {},L) I) H
           (frobenius_element(subfield_generated L {},L) I
              (ring_of_integers L) Q) /\
         ?s. s IN H /\
             lt_seed_frob L H
               {x | x IN ring_carrier(ring_of_integers
                      (subfield_generated L (fixed_field L H))) /\ x IN Q} =
             group_conjugation
               (galois_group(subfield_generated L {},L) I) s
               (group_pow (galois_group(subfield_generated L {},L) I)
                 (frobenius_element(subfield_generated L {},L) I
                    (ring_of_integers L) Q)
                 (lt_rel_deg
                   (galois_group(subfield_generated L {},L) I) H
                   (frobenius_element(subfield_generated L {},L) I
                      (ring_of_integers L) Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`L:B ring`; `H:(B->B)->bool`; `Q:B->bool`; `l:num`]
    LT_G4_DEG0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `field(subfield_generated (L:B ring) {}) /\
    field(subfield_generated (L:B ring) (fixed_field L H)) /\
    ring_homomorphism(subfield_generated L {},L) (I:B->B) /\
    ring_homomorphism(subfield_generated L (fixed_field L H),L) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (L:B ring) {}`; `L:B ring`;
                 `I:B->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "galH"))) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) H`]
    GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x | x IN ring_carrier(ring_of_integers (subfield_generated L
      (fixed_field L H))) /\ x IN (Q:B->bool)} SUBSET (Q:B->bool)` ASSUME_TAC
          THENL
   [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) (fixed_field L H)`;
                 `L:B ring`; `{x | x IN ring_carrier(ring_of_integers
                     (subfield_generated L (fixed_field L H))) /\ x IN
                         (Q:B->bool)}`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!f. f IN H ==> f IN
      group_carrier(galois_group(subfield_generated L {},L)
          (I:B->B))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [USE_THEN "P0im" (MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:B ring) {}) = ring_0 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers(subfield_generated L {}),
      ring_of_integers L) (I:B->B) Q = 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "fchar") (LABEL_TAC "fconj"))) THEN
  SUBGOAL_THEN `frobenius_element(subfield_generated L {},L) I
      (ring_of_integers L) (Q:B->bool) IN
          group_carrier(galois_group(subfield_generated L {},L)
              (I:B->B))` ASSUME_TAC THENL
   [USE_THEN "fchar" (MP_TAC o SPEC `frobenius_element(subfield_generated L
       {},L) I (ring_of_integers L) (Q:B->bool)`) THEN SIMP_TAC[];
           ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated L (fixed_field L H)) =
    fixed_field (L:B ring) H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q INTER fixed_field (L:B ring) H = {x | x IN
      ring_carrier(ring_of_integers (subfield_generated L (fixed_field L H)))
          /\ x IN (Q:B->bool)}` ASSUME_TAC THENL
   [UNDISCH_TAC
     `{a | a IN ring_carrier(subfield_generated L (fixed_field L H)) /\
           I a IN (Q:B->bool)} = {x | x IN ring_carrier(ring_of_integers
               (subfield_generated L (fixed_field L H))) /\ x IN
                   (Q:B->bool)}` THEN
    ASM_REWRITE_TAC[I_THM] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `fixed_field (L:B ring) H`; `P0:B->bool`;
                 `Q:B->bool`] NUMBER_FIELD_INTERMEDIATE_FROBENIUS_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f6 = residue_degree
           (ring_of_integers(subfield_generated L {}),
            ring_of_integers(subfield_generated L (fixed_field L H)))
           (I:B->B) {x | x IN ring_carrier(ring_of_integers
               (subfield_generated L (fixed_field L H))) /\ x IN
                   (Q:B->bool)}` THEN
  DISCH_THEN(LABEL_TAC "ord" o CONJUNCT2) THEN
  SUBGOAL_THEN `~(f6 = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated L {},L)
       (I:B->B)`; `frobenius_element(subfield_generated L {},L) I
           (ring_of_integers L) (Q:B->bool)`]
               FINITE_GROUP_ELEMENT_ORDER_NONZERO) THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GROUP_ELEMENT_ORDER_EQ_0] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "ord" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `f6 = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `lt_rel_deg (galois_group(subfield_generated L {},L)
      (I:B->B)) H (frobenius_element(subfield_generated L {},L) I
          (ring_of_integers L) (Q:B->bool)) = f6` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(subfield_generated L {},L)
       (I:B->B)`; `H:(B->B)->bool`; `frobenius_element(subfield_generated L
           {},L) I (ring_of_integers L) (Q:B->bool)`] LT_REL_DEG) THEN
    USE_THEN "ord" (fun th -> REWRITE_TAC[th]) THEN ANTS_TAC THENL
     [EXISTS_TAC `f6:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL; LT_NZ];
      ALL_TAC] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `f6:num`) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MP_TAC(ASSUME `~(f6 = 0)`) THEN
    MP_TAC(ASSUME `0 < lt_rel_deg (galois_group(subfield_generated L {},L) (I:B->B)) H (frobenius_element(subfield_generated L {},L) I (ring_of_integers L) (Q:B->bool))`) THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[lt_seed_frob] THEN
  MP_TAC(ISPECL [`L:B ring`; `subfield_generated (L:B ring) (fixed_field L
    H)`;
                 `{x | x IN ring_carrier(ring_of_integers (subfield_generated
                     L (fixed_field L H))) /\ x IN (Q:B->bool)}`]
                         LT_PRIME_OVER) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q' = lt_prime_over (L:B ring) (subfield_generated L (fixed_field L H))
          {x | x IN ring_carrier(ring_of_integers (subfield_generated L
              (fixed_field L H))) /\ x IN (Q:B->bool)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP (SET_RULE
      `!a b c:B->bool. a INTER b = c ==> c SUBSET a`) th)) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) (fixed_field L H)`;
                 `L:B ring`; `{x | x IN ring_carrier(ring_of_integers
                     (subfield_generated L (fixed_field L H))) /\ x IN
                         (Q:B->bool)}`; `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_SIMP_TAC[IMAGE_I; MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` MP_TAC) THEN
  USE_THEN "galH" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "fconj" (MP_TAC o SPEC `s:B->B`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `frobenius_element(subfield_generated L {},L) I
      (ring_of_integers L) Q' = group_conjugation
          (galois_group(subfield_generated L {},L) (I:B->B)) s
              (frobenius_element(subfield_generated L {},L) I
                  (ring_of_integers L) (Q:B->bool))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[group_conjugation; GALOIS_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (galois_group(subfield_generated L {},L) (I:B->B))
       (group_conjugation (galois_group(subfield_generated L {},L)
           (I:B->B)) s (frobenius_element(subfield_generated L {},L)
               I (ring_of_integers L) (Q:B->bool))) n =
        group_conjugation (galois_group(subfield_generated L {},L)
            (I:B->B)) s (group_pow (galois_group(subfield_generated L {},L) (I:B->B)) (frobenius_element(subfield_generated L
                    {},L) I (ring_of_integers L) (Q:B->bool)) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated L {},L)
        (I:B->B)`; `galois_group(subfield_generated L {},L)
            (I:B->B)`; `group_conjugation (galois_group(subfield_generated L
                {},L) (I:B->B)) s`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(galois_group(subfield_generated L {},L)
       (I:B->B))
        ==> (group_conjugation (galois_group(subfield_generated L {},L) (I:B->B)) s y IN H <=> y IN H)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B->B` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`galois_group(subfield_generated L {},L)
         (I:B->B)`; `s:B->B`; `y:B->B`] GROUP_CONJUGATION_LINV) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBGROUP_CONJUGATION THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_CONJUGATION THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lt_rel_deg (galois_group(subfield_generated L {},L) (I:B->B)) H
       (group_conjugation (galois_group(subfield_generated L {},L)
           (I:B->B)) s (frobenius_element(subfield_generated L {},L)
               I (ring_of_integers L) (Q:B->bool))) = f6`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `lt_rel_deg
       (galois_group(subfield_generated L {},L) (I:B->B)) H
           (frobenius_element(subfield_generated L {},L) I
               (ring_of_integers L) (Q:B->bool))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[lt_rel_deg] THEN AP_TERM_TAC THEN ABS_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ASM_REWRITE_TAC[]]);;

let LT_G4_FROB_IN = prove
 (`!(L:B ring) Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> frobenius_element(subfield_generated L {},L) I
           (ring_of_integers L) Q IN
         group_carrier(galois_group(subfield_generated L {},L) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [USE_THEN "P0im" (MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:B ring) {}) = ring_0 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers(subfield_generated L {}),
      ring_of_integers L) (I:B->B) Q = 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "fchar") (LABEL_TAC "fconj"))) THEN
  USE_THEN "fchar" (MP_TAC o SPEC `frobenius_element(subfield_generated L
       {},L) I (ring_of_integers L) (Q:B->bool)`) THEN SIMP_TAC[]);;

let LT_G4_AGREE_D = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) H (N:B->bool) a b.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     agrees_away_from_finite (subfield_generated L (fixed_field L H))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L H))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e H))
     ==> ?t. FINITE t /\
         !l Q. prime l /\ ~(l IN t) /\
               prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
               ramification_index (integer_ring,ring_of_integers L)
                 (ring_of_int L) Q = 1
               ==> satake_pow complex_ring
                    (lt_rel_deg
                      (galois_group(subfield_generated L {},L) I) H
                      (frobenius_element(subfield_generated L {},L)
                         I (ring_of_integers L) Q))
                    (a(lt_rat_prime L l)) (b(lt_rat_prime L l)) =
                   lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                    (lt_lift_of(e(group_pow
                      (galois_group(subfield_generated L {},L) I)
                      (frobenius_element(subfield_generated L {},L)
                         I (ring_of_integers L) Q)
                      (lt_rel_deg
                        (galois_group(subfield_generated L {},L) I)
                        H
                        (frobenius_element
                           (subfield_generated L {},L)
                           I (ring_of_integers L) Q)))))) /\
                   ring_pow complex_ring (b(lt_rat_prime L l))
                    (lt_rel_deg
                      (galois_group(subfield_generated L {},L) I) H
                      (frobenius_element(subfield_generated L {},L)
                         I (ring_of_integers L) Q)) =
                   lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
                    (lt_lift_of(e(group_pow
                      (galois_group(subfield_generated L {},L) I)
                      (frobenius_element(subfield_generated L {},L)
                         I (ring_of_integers L) Q)
                      (lt_rel_deg
                        (galois_group(subfield_generated L {},L) I)
                        H
                        (frobenius_element
                           (subfield_generated L {},L)
                           I (ring_of_integers L) Q))))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_base_change; eigensystem_map; lt_lift_trace_seed;
              agrees_away_from_finite] THEN
  BETA_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (\P. ring_char(quotient_ring (ring_of_integers
             (subfield_generated (L:B ring) (fixed_field L H))) P)) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `Q:B->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `H:(B->B)->bool`; `Q:B->bool`; `l:num`]
    LT_G4_DEG0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `H:(B->B)->bool`; `Q:B->bool`; `l:num`]
    LT_G4_DEGD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`L:B ring`; `Q:B->bool`; `l:num`] LT_G4_FROB_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{x | x IN ring_carrier(ring_of_integers
           (subfield_generated L (fixed_field L H))) /\ x IN (Q:B->bool)}`)
             THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((l:num) IN IMAGE (\P. ring_char(quotient_ring (ring_of_integers
             (subfield_generated (L:B ring) (fixed_field L H))) P)) s)` THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `{x | x IN ring_carrier(ring_of_integers
             (subfield_generated L (fixed_field L H))) /\
           x IN (Q:B->bool)}` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated (L:B ring) (fixed_field L H))`;
      `{x | x IN ring_carrier(ring_of_integers
              (subfield_generated L (fixed_field L H))) /\
            x IN (Q:B->bool)}`; `l:num`] RING_OF_NUM_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
                    RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN H
                    ==> f IN group_carrier(galois_group
                          (subfield_generated L {},L) (I:B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `H subgroup_of galois_group(subfield_generated L {},L) (I:B->B)`) THEN
    SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated L {},L) (I:B->B)`;
                 `zsqrtd_ring(--(&2))`;
                 `lt_lift_of o (e:(B->B)->int^2^2)`; `g:B->B`;
                 `group_pow
                    (galois_group(subfield_generated L {},L) (I:B->B))
                    (frobenius_element(subfield_generated L {},L) I
                       (ring_of_integers L) (Q:B->bool))
                    (lt_rel_deg
                      (galois_group(subfield_generated L {},L) I) H
                      (frobenius_element(subfield_generated L {},L)
                         I (ring_of_integers L) Q))`]
    LT_G4_HOM_CONJ_TRACE) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM];
    SIMP_TAC[]]);;

let LT_G4_DET2_POW8 = prove
 (`!x:int^2^2.
     x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
     ring_matrix_det (integer_mod_ring 3) x = (&2:int)
     ==> group_pow (general_linear_group(integer_mod_ring 3)) x 8 =
         ring_matrix_1 (integer_mod_ring 3) /\
         ring_matrix_det (integer_mod_ring 3)
          (group_pow (general_linear_group(integer_mod_ring 3)) x 2) = &1`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_MOD_RING;
              RING_MATRIX_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_G4_Q8_EXPLICIT = prove
 (`!x:int^2^2.
     x IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
     ring_matrix_det (integer_mod_ring 3) x = (&1:int) <=>
     x IN
     {ring_mat2 (&1:int) (&0) (&0) (&1),
     ring_mat2 (&2:int) (&0) (&0) (&2),
     ring_mat2 (&0:int) (&1) (&2) (&0), ring_mat2 (&0:int) (&2) (&1) (&0),
     ring_mat2 (&1:int) (&1) (&1) (&2), ring_mat2 (&1:int) (&2) (&2) (&2),
     ring_mat2 (&2:int) (&1) (&1) (&1), ring_mat2 (&2:int) (&2) (&2) (&1)}`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[LT_P16_EXPLICIT; IMAGE_CLAUSES; RING_MATRIX_MAP_MAT2; lt_red;
                FST; SND] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IMP_CONJ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[LT_P16_EXPLICIT; IMAGE_CLAUSES; RING_MATRIX_MAP_MAT2; lt_red;
                FST; SND] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ; ring_sub;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV]);;

let LT_G4_QUAT8_SUBGROUP = prove
 (`{ring_mat2 (&1:int) (&0) (&0) (&1),
     ring_mat2 (&2:int) (&0) (&0) (&2),
     ring_mat2 (&0:int) (&1) (&2) (&0), ring_mat2 (&0:int) (&2) (&1) (&0),
     ring_mat2 (&1:int) (&1) (&1) (&2), ring_mat2 (&1:int) (&2) (&2) (&2),
     ring_mat2 (&2:int) (&1) (&1) (&1), ring_mat2 (&2:int) (&2) (&2) (&1)}
   subgroup_of general_linear_group(integer_mod_ring 3)`,
  SIMP_TAC[FINITE_SUBGROUP_OF_SETWISE; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[NOT_INSERT_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_INSERT; NOT_IN_EMPTY; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; ring_sub; INTEGER_MOD_RING;
                LT_Z3_CARRIER_CASES] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[group_setmul; SUBSET; IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN
    CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV]);;

let LT_G4_QUAT_H_SUBGROUP = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e
     ==> lt_quat_h L e subgroup_of
         galois_group(subfield_generated L {},L) I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `lt_quat_h L (e:(B->B)->int^2^2) =
    {g | g IN group_carrier
                (galois_group(subfield_generated L {},L) I) /\
         e g IN
     {ring_mat2 (&1:int) (&0) (&0) (&1),
     ring_mat2 (&2:int) (&0) (&0) (&2),
     ring_mat2 (&0:int) (&1) (&2) (&0), ring_mat2 (&0:int) (&2) (&1) (&0),
     ring_mat2 (&1:int) (&1) (&1) (&2), ring_mat2 (&1:int) (&2) (&2) (&2),
     ring_mat2 (&2:int) (&1) (&1) (&1), ring_mat2 (&2:int) (&2) (&2) (&1)}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER;
                IN_ELIM_THM; GSYM LT_G4_Q8_EXPLICIT; IN_IMAGE;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[LT_G4_QUAT8_SUBGROUP]]);;

let LT_G8_SATAKE_23 = prove
 (`!(r:A ring) s e.
     satake_pow r 2 s e =
     ring_sub r (ring_mul r s s) (ring_mul r e (ring_of_num r 2)) /\
     satake_pow r 3 s e =
     ring_sub r
      (ring_mul r s
        (ring_sub r (ring_mul r s s) (ring_mul r e (ring_of_num r 2))))
      (ring_mul r e s)`,
  REWRITE_TAC
   [CONV_RULE NUM_REDUCE_CONV
     (INST [`1`,`n:num`] (SPEC_ALL(CONJUNCT2(CONJUNCT2 satake_pow))));
    CONV_RULE NUM_REDUCE_CONV
     (INST [`0`,`n:num`] (SPEC_ALL(CONJUNCT2(CONJUNCT2 satake_pow))));
    satake_pow]);;

let LT_G9_UNRAM_INERTIA = prove
 (`!(L:B ring) l Q.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> group_carrier(inertia_group(subfield_generated L {},L) I
                         (ring_of_integers L) Q) = {I}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers L) (Q:B->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `prime_ideal (ring_of_integers L) (Q:B->bool)` THEN
    SIMP_TAC[prime_ideal; proper_ideal]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`] RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `Q:B->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated (L:B ring) {}`; `L:B ring`;
    `ideal_generated (ring_of_integers(subfield_generated L {}))
       {ring_of_num L l:B}`; `Q:B->bool`]
   NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD]);;

(* ------------------------------------------------------------------------- *)
(* The other lemmas of the proof of LT_PINNING_OF_RESIDUAL_DS, in the order  *)
(* of the proof. They are top-level theorems, so that variants of the proof  *)
(* can use them (FLT/ltweightoneform.ml). The theorem itself is the          *)
(* last one of the file.                                                     *)
(* ------------------------------------------------------------------------- *)

let LT_Z24_ORDER = prove
 (`ring_order complex_ring (cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))) = 24`,
  SUBGOAL_THEN `!x:complex n. ring_pow complex_ring x n = x pow n`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; complex_pow; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24)) pow n =
    cexp(Cx(&2) * Cx pi * ii * Cx(&n / &24))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC COMPLEX_ROOT_UNITY_EQ_1 THEN CONV_TAC NUM_REDUCE_CONV]);;

let LT_F409_SEVEN_ORDER =
  let th7 = prove
   (`(&7:int) IN ring_carrier(integer_mod_ring 409)`,
    SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH_RULE `0 < 409`;
             IN_ELIM_THM] THEN
    CONV_TAC INT_REDUCE_CONV)
  and thd = prove
   (`!d. d < 25
         ==> d divides 24 /\ ~(d divides 12) /\ ~(d divides 8) ==> d = 24`,
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[DIVIDES_MOD] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  prove
   (`ring_order (integer_mod_ring 409) (&7) = 24`,
    MP_TAC(ISPECL [`integer_mod_ring 409`; `&7:int`] RING_ORDER_DIVIDES) THEN
    REWRITE_TAC[th7; INTEGER_MOD_RING_POW; INTEGER_MOD_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `24` th) THEN MP_TAC(SPEC `12` th) THEN
                         MP_TAC(SPEC `8` th)) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    SPEC_TAC(`ring_order (integer_mod_ring 409) (&7:int)`,`d:num`) THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] thd)
      THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`d:num`; `24`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC);;

let LT_G1_HOM = prove
 (`?ph. ring_homomorphism(subring_generated complex_ring
           {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},integer_mod_ring 409) ph
             /\
         ph(cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))) = &7`,
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))` THEN
  SUBGOAL_THEN `ring_order complex_ring z = 24` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[LT_Z24_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:complex. x IN ring_carrier complex_ring` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow complex_ring z 24 = ring_1 complex_ring` ASSUME_TAC
  THENL
   [MP_TAC(ISPECL [`complex_ring`; `z:complex`; `24`] RING_ORDER_DIVIDES) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  ABBREV_TAC `K = subfield_generated complex_ring {z}` THEN
  SUBGOAL_THEN `number_field(K:complex ring)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC NUMBER_FIELD_SUBFIELD_GENERATED_ALGEBRAIC
     THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING; FINITE_SING;
                IN_SING; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:complex` THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`I:complex->complex`;
       `subfield_generated complex_ring {}`;
       `complex_ring`; `z:complex`; `24`] ALGEBRAIC_OVER_POW_EQ) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING;
                    ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ALGEBRAIC_OVER_1 THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) IN ring_carrier K /\ ring_order K z = 24`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "K" THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SING; NOT_IN_EMPTY];
      EXPAND_TAC "K" THEN ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(K,complex_ring) (\x:complex. x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring integer_ring (:1)`;
    `subring_generated complex_ring {z}`; `integer_mod_ring 409`;
    `poly_extend(integer_ring,complex_ring) (ring_of_int complex_ring)
       (\v:1. z)`;
    `poly_extend(integer_ring,integer_mod_ring 409)
       (ring_of_int (integer_mod_ring 409)) (\v:1. &7)`]
   RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  SUBGOAL_THEN `(&7:int) IN ring_carrier(integer_mod_ring 409)` ASSUME_TAC
    THENL
   [SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH_RULE `0 < 409`; IN_ELIM_THM] THEN
    CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_epimorphism; RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]
       THEN
      MP_TAC(ISPECL [`complex_ring`; `z:complex`]
        IMAGE_POLY_EXTEND_INTEGER_RING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET_REFL] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
      ALL_TAC] THEN
    REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM; CONJUNCT2 SUBRING_GENERATED]
      THEN
    X_GEN_TAC `q:(1->num)->int` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:complex ring`; `z:complex`; `24`; `q:(1->num)->int`]
      CYCLOTOMIC_POLY_DIVIDES_INTEGER_POLY) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    MP_TAC(ISPECL [`K:complex ring`; `complex_ring`; `\x:complex. x`;
      `z:complex`; `q:(1->num)->int`]
        POLY_EXTEND_INTEGER_RING_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "K" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    REWRITE_TAC[ring_divides] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_ring`; `integer_mod_ring 409`;
      `(:1)`; `ring_of_int (integer_mod_ring 409)`; `(\v:1. &7):1->int`]
      RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(REWRITE_RULE
      [ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th)) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MP_TAC(ISPECL [`integer_mod_ring 409`; `&7:int`; `24`]
      CYCLOTOMIC_POLY_INTEGER_ROOT) THEN
    ASM_REWRITE_TAC[LT_F409_SEVEN_ORDER; INTEGRAL_DOMAIN_INTEGER_MOD_RING;
      ARITH_EQ] THEN
    ANTS_TAC THENL [CONV_TAC PRIME_CONV; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:complex->int` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `poly_var integer_ring one:(1->num)->int`)
      THEN
    REWRITE_TAC[POLY_VAR_UNIV] THEN
    ASM_SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_INTEGER_RING_OF_INT]]);;

let LT_G2_MSET = INTEGRAL_DOMAIN_RULE
 `!(r:A ring) a b c d. integral_domain r /\ a IN ring_carrier r /\
     b IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
     ring_add r a b = ring_add r c d /\ ring_mul r a b = ring_mul r c d
     ==> (c = a /\ d = b) \/ (c = b /\ d = a)`;;

let LT_G2_INJF = prove
 (`!i j. i < 24 /\ j < 24 /\
         ring_pow (integer_mod_ring 409) (&7:int) i =
         ring_pow (integer_mod_ring 409) (&7:int) j ==> i = j`,
  SUBGOAL_THEN `integral_domain(integer_mod_ring 409)` ASSUME_TAC THENL
   [REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_MOD_RING] THEN DISJ2_TAC THEN
    CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `(&7:int) IN ring_carrier(integer_mod_ring 409)` ASSUME_TAC
    THENL
   [SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH_RULE `0 < 409`; IN_ELIM_THM] THEN
    CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring 409`; `&7:int`; `24`]
    ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_REWRITE_TAC[LT_F409_SEVEN_ORDER; ARITH_EQ] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT2(REWRITE_RULE[HAS_SIZE]
    (CONJUNCT2 th))) THEN REWRITE_TAC[CONJUNCT1 th]) THEN
  MP_TAC(ISPECL [`ring_pow (integer_mod_ring 409) (&7:int)`; `{j:num | j <
    24}`]
    CARD_IMAGE_EQ_INJ) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN MESON_TAC[]);;

let LT_G2_INJ = prove
 (`!ph x y.
     ring_homomorphism(subring_generated complex_ring
       {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},integer_mod_ring 409) ph /\
     ph(cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))) = &7 /\
     x pow 24 = Cx(&1) /\ y pow 24 = Cx(&1) /\ ph x = ph y ==> x = y`,
  let rpow = prove
   (`!x n. ring_pow complex_ring x n = x pow n`,
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; complex_pow; COMPLEX_RING_CLAUSES]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))` THEN
  ABBREV_TAC `S = subring_generated complex_ring {z}` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_order complex_ring z = 24` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[LT_Z24_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain complex_ring` ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:complex. x IN ring_carrier complex_ring` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `z:complex`; `24`]
      ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; rpow] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `x:complex` th) THEN
    MP_TAC(SPEC `y:complex` th)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC LT_G2_INJF THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(z:complex) IN ring_carrier S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC ROOT_OF_UNITY_IN_SUBRING_GENERATED THEN
    EXISTS_TAC `24` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
    MP_TAC(ISPECL [`complex_ring`; `z:complex`; `24`] RING_ORDER_DIVIDES) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:complex ring`; `integer_mod_ring 409`; `ph:complex->int`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED; rpow] THEN DISCH_TAC THEN
  UNDISCH_TAC `(ph:complex->int) x = ph y` THEN ASM_REWRITE_TAC[]);;

let LT_G2_ROOTS = prove
 (`!ph u1 u2 w1 w2.
     ring_homomorphism(subring_generated complex_ring
       {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},integer_mod_ring 409) ph /\
     ph(cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))) = &7 /\
     u1 pow 24 = Cx(&1) /\ u2 pow 24 = Cx(&1) /\
     w1 pow 24 = Cx(&1) /\ w2 pow 24 = Cx(&1) /\
     ph(u1 + u2) = ph(w1 + w2) /\
     ph(u1 * u2) = ph(w1 * w2)
     ==> u1 + u2 = w1 + w2`,

  let rpow = prove
   (`!x n. ring_pow complex_ring x n = x pow n`,
    GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; complex_pow; COMPLEX_RING_CLAUSES]) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))` THEN
  ABBREV_TAC `S = subring_generated complex_ring {z}` THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(integer_mod_ring 409)` ASSUME_TAC THENL
   [REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_MOD_RING] THEN DISJ2_TAC THEN
    CONV_TAC PRIME_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `ring_order complex_ring z = 24` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[LT_Z24_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain complex_ring` ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:complex. x IN ring_carrier complex_ring` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) pow 24 = Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `z:complex`; `24`] RING_ORDER_DIVIDES) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; rpow; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:complex. x pow 24 = Cx(&1) ==> x IN ring_carrier S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN
    MATCH_MP_TAC ROOT_OF_UNITY_IN_SUBRING_GENERATED THEN EXISTS_TAC `24` THEN
    ASM_REWRITE_TAC[rpow; COMPLEX_RING_CLAUSES; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:complex. x IN ring_carrier(S:complex ring)
                ==> (ph:complex->int) x IN ring_carrier(integer_mod_ring 409)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(S,integer_mod_ring 409) (ph:complex->int)`
     THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:complex. x IN ring_carrier S /\ y IN ring_carrier S
           ==> (ph:complex->int)(x + y) =
               ring_add (integer_mod_ring 409) (ph x) (ph y)) /\
    (!x y:complex. x IN ring_carrier S /\ y IN ring_carrier S
           ==> (ph:complex->int)(x * y) =
               ring_mul (integer_mod_ring 409) (ph x) (ph y)) /\
    (!x:complex n. x IN ring_carrier S
           ==> (ph:complex->int)(x pow n) =
               ring_pow (integer_mod_ring 409) (ph x) n)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`S:complex ring`; `integer_mod_ring 409`;
       `ph:complex->int`]
        RING_HOMOMORPHISM_ADD);
      MP_TAC(ISPECL [`S:complex ring`; `integer_mod_ring 409`;
        `ph:complex->int`]
        RING_HOMOMORPHISM_MUL);
      MP_TAC(ISPECL [`S:complex ring`; `integer_mod_ring 409`;
        `ph:complex->int`]
        RING_HOMOMORPHISM_POW)] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                COMPLEX_RING_CLAUSES; rpow] THEN
    DISCH_THEN MATCH_ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&7:int) IN ring_carrier(integer_mod_ring 409)` ASSUME_TAC
    THENL
   [SIMP_TAC[INTEGER_MOD_RING_CLAUSES; ARITH_RULE `0 < 409`; IN_ELIM_THM] THEN
    CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (integer_mod_ring 409) ((ph:complex->int) u1) (ph u2) =
    ring_add (integer_mod_ring 409) (ph w1) (ph w2) /\
    ring_mul (integer_mod_ring 409) ((ph:complex->int) u1) (ph u2) =
    ring_mul (integer_mod_ring 409) (ph w1) (ph w2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(ph:complex->int)(u1 + u2) = ph(w1 + w2)` THEN
    UNDISCH_TAC `(ph:complex->int)(u1 * u2) = ph(w1 * w2)` THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring 409`; `(ph:complex->int) u1`;
    `(ph:complex->int) u2`; `(ph:complex->int) w1`;
    `(ph:complex->int) w2`] LT_G2_MSET) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `(w1:complex) = u1 /\ (w2:complex) = u2`
      (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC LT_G2_INJ THEN EXISTS_TAC `ph:complex->int`
      THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(w1:complex) = u2 /\ (w2:complex) = u1`
      (fun th -> REWRITE_TAC[th; COMPLEX_ADD_SYM]) THEN
    CONJ_TAC THEN MATCH_MP_TAC LT_G2_INJ THEN EXISTS_TAC `ph:complex->int`
      THEN
    ASM_REWRITE_TAC[]]);;

let LT_G6_ENTRY = INTEGRAL_DOMAIN_RULE
 `!(k:A ring) p q r s t u v w m1 m2 m3 m4 h.
  integral_domain k /\
  p IN ring_carrier k /\
  q IN ring_carrier k /\
  r IN ring_carrier k /\
  s IN ring_carrier k /\
  t IN ring_carrier k /\
  u IN ring_carrier k /\
  v IN ring_carrier k /\
  w IN ring_carrier k /\
  m1 IN ring_carrier k /\
  m2 IN ring_carrier k /\
  m3 IN ring_carrier k /\
  m4 IN ring_carrier k /\
  h IN ring_carrier k /\
  ring_mul k h (ring_of_num k 2) = ring_1 k /\
  ring_add k (p) (s) = ring_0 k /\
  ring_sub k (ring_mul k (p) (s)) (ring_mul k (q) (r)) = ring_1 k /\
  ring_add k (t) (w) = ring_0 k /\
  ring_sub k (ring_mul k (t) (w)) (ring_mul k (u) (v)) = ring_1 k /\
  ring_add k (ring_add k (ring_mul k (p) (t)) (ring_mul k (q) (v))) (ring_add
    k (ring_mul k (r) (u)) (ring_mul k (s) (w))) = ring_0 k
  ==> m1 = ring_add k (ring_add k (ring_mul k (ring_mul k (h) (ring_add k (m1)
    (m4))) (ring_1 k)) (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k
    (ring_add k (ring_mul k (m1) (p)) (ring_mul k (m2) (r))) (ring_add k
    (ring_mul k (m3) (q)) (ring_mul k (m4) (s)))))) (p))) (ring_add k
    (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k (ring_add k (ring_mul
    k (m1) (t)) (ring_mul k (m2) (v))) (ring_add k (ring_mul k (m3) (u))
    (ring_mul k (m4) (w)))))) (t)) (ring_mul k (ring_neg k (ring_mul k (h)
    (ring_add k (ring_add k (ring_mul k (m1) (ring_add k (ring_mul k (p) (t))
    (ring_mul k (q) (v)))) (ring_mul k (m2) (ring_add k (ring_mul k (r) (t))
    (ring_mul k (s) (v))))) (ring_add k (ring_mul k (m3) (ring_add k (ring_mul
    k (p) (u)) (ring_mul k (q) (w)))) (ring_mul k (m4) (ring_add k (ring_mul k
    (r) (u)) (ring_mul k (s) (w)))))))) (ring_add k (ring_mul k (p) (t))
    (ring_mul k (q) (v))))) /\
      m2 = ring_add k (ring_add k (ring_mul k (ring_mul k (h) (ring_add k (m1)
        (m4))) (ring_0 k)) (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k
        (ring_add k (ring_mul k (m1) (p)) (ring_mul k (m2) (r))) (ring_add k
        (ring_mul k (m3) (q)) (ring_mul k (m4) (s)))))) (q))) (ring_add k
        (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k (ring_add k
        (ring_mul k (m1) (t)) (ring_mul k (m2) (v))) (ring_add k (ring_mul k
        (m3) (u)) (ring_mul k (m4) (w)))))) (u)) (ring_mul k (ring_neg k
        (ring_mul k (h) (ring_add k (ring_add k (ring_mul k (m1) (ring_add k
        (ring_mul k (p) (t)) (ring_mul k (q) (v)))) (ring_mul k (m2) (ring_add
        k (ring_mul k (r) (t)) (ring_mul k (s) (v))))) (ring_add k (ring_mul k
        (m3) (ring_add k (ring_mul k (p) (u)) (ring_mul k (q) (w)))) (ring_mul
        k (m4) (ring_add k (ring_mul k (r) (u)) (ring_mul k (s) (w))))))))
        (ring_add k (ring_mul k (p) (u)) (ring_mul k (q) (w))))) /\
      m3 = ring_add k (ring_add k (ring_mul k (ring_mul k (h) (ring_add k (m1)
        (m4))) (ring_0 k)) (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k
        (ring_add k (ring_mul k (m1) (p)) (ring_mul k (m2) (r))) (ring_add k
        (ring_mul k (m3) (q)) (ring_mul k (m4) (s)))))) (r))) (ring_add k
        (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k (ring_add k
        (ring_mul k (m1) (t)) (ring_mul k (m2) (v))) (ring_add k (ring_mul k
        (m3) (u)) (ring_mul k (m4) (w)))))) (v)) (ring_mul k (ring_neg k
        (ring_mul k (h) (ring_add k (ring_add k (ring_mul k (m1) (ring_add k
        (ring_mul k (p) (t)) (ring_mul k (q) (v)))) (ring_mul k (m2) (ring_add
        k (ring_mul k (r) (t)) (ring_mul k (s) (v))))) (ring_add k (ring_mul k
        (m3) (ring_add k (ring_mul k (p) (u)) (ring_mul k (q) (w)))) (ring_mul
        k (m4) (ring_add k (ring_mul k (r) (u)) (ring_mul k (s) (w))))))))
        (ring_add k (ring_mul k (r) (t)) (ring_mul k (s) (v))))) /\
      m4 = ring_add k (ring_add k (ring_mul k (ring_mul k (h) (ring_add k (m1)
        (m4))) (ring_1 k)) (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k
        (ring_add k (ring_mul k (m1) (p)) (ring_mul k (m2) (r))) (ring_add k
        (ring_mul k (m3) (q)) (ring_mul k (m4) (s)))))) (s))) (ring_add k
        (ring_mul k (ring_neg k (ring_mul k (h) (ring_add k (ring_add k
        (ring_mul k (m1) (t)) (ring_mul k (m2) (v))) (ring_add k (ring_mul k
        (m3) (u)) (ring_mul k (m4) (w)))))) (w)) (ring_mul k (ring_neg k
        (ring_mul k (h) (ring_add k (ring_add k (ring_mul k (m1) (ring_add k
        (ring_mul k (p) (t)) (ring_mul k (q) (v)))) (ring_mul k (m2) (ring_add
        k (ring_mul k (r) (t)) (ring_mul k (s) (v))))) (ring_add k (ring_mul k
        (m3) (ring_add k (ring_mul k (p) (u)) (ring_mul k (q) (w)))) (ring_mul
        k (m4) (ring_add k (ring_mul k (r) (u)) (ring_mul k (s) (w))))))))
        (ring_add k (ring_mul k (r) (u)) (ring_mul k (s) (w)))))`;;

let LT_G6_FIBER = prove
 (`!(k:A ring) (e:num->H) (x:num->A) (f:H->A) s.
     FINITE s /\ (!n. n IN s ==> x n IN ring_carrier k) /\
     (!n. n IN s ==> f(e n) IN ring_carrier k)
     ==> ring_sum k (IMAGE e s)
           (\y. ring_mul k (ring_sum k {n | n IN s /\ e n = y} x) (f y)) =
         ring_sum k s (\n. ring_mul k (x n) (f(e n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:num->H`;
    `\n:num. ring_mul k ((x:num->A) n) ((f:H->A)(e n))`; `s:num->bool`]
    RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:H` THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC) THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {n | n IN s /\ (e:num->H) n = y}
      (\n. ring_mul k ((x:num->A) n) ((f:H->A) y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC RING_SUM_RMUL THEN
    ASM_SIMP_TAC[IN_ELIM_THM; FINITE_RESTRICT]]);;

let LT_G6_SUM4 = prove
 (`!(k:A ring) (f:num->A).
     f 0 IN ring_carrier k /\ f 1 IN ring_carrier k /\
     f 2 IN ring_carrier k /\ f 3 IN ring_carrier k
     ==> ring_sum k {n | n < 4} f =
         ring_add k (ring_add k (f 0) (f 1)) (ring_add k (f 2) (f 3))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{n:num | n < 4} = {0,1,2,3}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
     ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  MATCH_MP_TAC RING_ADD_ASSOC THEN ASM_SIMP_TAC[RING_ADD]);;

let LT_G6_QUAT = prove
 (`!(k:A ring) (G:H group) (r:H->A^2^2) g1 g2.
   field k /\ ~(ring_of_num k 2 = ring_0 k) /\
   group_homomorphism(G,general_linear_group k) r /\
   g1 IN group_carrier G /\ g2 IN group_carrier G /\
   ring_matrix_trace k (r g1) = ring_0 k /\ ring_matrix_det k (r g1) = ring_1
     k /\
   ring_matrix_trace k (r g2) = ring_0 k /\ ring_matrix_det k (r g2) = ring_1
     k /\
   ring_matrix_trace k (ring_matrix_mul k (r g1) (r g2)) = ring_0 k
   ==> absolutely_irreducible_group_module k G
         (free_module k {i | i < dimindex(:2)}) (matrix_action k r)`,
  let LT_G6_CARRIER_TAC =
  REPEAT((MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_MUL ORELSE
          MATCH_MP_TAC RING_ADD) THEN TRY CONJ_TAC) THEN
  TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV in
  let ctac =
  REPEAT((MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_MUL ORELSE
          MATCH_MP_TAC RING_ADD) THEN TRY CONJ_TAC) THEN
  TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_MUL; ARITH] in
  let etac =
  MP_TAC(ISPECL [`k:A ring`; `(r:H->A^2^2) g1$1$1`; `(r:H->A^2^2) g1$1$2`;
    `(r:H->A^2^2) g1$2$1`; `(r:H->A^2^2) g1$2$2`; `(r:H->A^2^2) g2$1$1`;
    `(r:H->A^2^2) g2$1$2`; `(r:H->A^2^2) g2$2$1`; `(r:H->A^2^2) g2$2$2`;
    `(m:A^2^2)$1$1`; `(m:A^2^2)$1$2`; `(m:A^2^2)$2$1`; `(m:A^2^2)$2$2`;
    `h:A`] LT_G6_ENTRY) THEN
  REPEAT(ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ARITH] THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]; ALL_TAC]) THEN
  DISCH_THEN(fun th -> FIRST(map ACCEPT_TAC (CONJUNCTS th))) in
  (REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> ring_matrix k ((r:H->A^2^2) g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (r:H->A^2^2)`
     THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
      GENERAL_LINEAR_GROUP;
             IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:H->A^2^2)(group_id G) = ring_matrix_1 k /\
                r(group_mul G g1 g2) = ring_matrix_mul k (r g1) (r g2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,general_linear_group k) (r:H->A^2^2)`
     THEN
    ASM_SIMP_TAC[group_homomorphism; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:H group`; `r:H->A^2^2`]
    (INST_TYPE [`:2`,`:N`] ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION)) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `m:A^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?h:A. h IN ring_carrier k /\ ring_mul k h (ring_of_num k 2) =
    ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv (k:A ring) (ring_of_num k 2)` THEN
    ASM_SMT_TAC[RING_INV; RING_MUL_LINV; FIELD_UNIT; RING_OF_NUM]; ALL_TAC]
      THEN
  EXISTS_TAC `IMAGE (\n. if n = 0 then group_id (G:H group) else if n = 1 then
    (g1:H) else if n = 2 then (g2:H) else group_mul (G:H group) g1 g2) {n | n
    < 4}` THEN
  EXISTS_TAC `\y:H. ring_sum (k:A ring) {n | n IN {n | n < 4} /\ (\n. if n = 0
    then group_id (G:H group) else if n = 1 then (g1:H) else if n = 2 then
    (g2:H) else group_mul (G:H group) g1 g2) n = y} (\n. if n = 0 then
    ring_mul k (h) (ring_add k ((m:A^2^2)$1$1) ((m:A^2^2)$2$2)) else if n = 1
    then ring_neg k (ring_mul k (h) (ring_add k (ring_add k (ring_mul k
    ((m:A^2^2)$1$1) (((r:H->A^2^2) g1)$1$1)) (ring_mul k ((m:A^2^2)$1$2)
    (((r:H->A^2^2) g1)$2$1))) (ring_add k (ring_mul k ((m:A^2^2)$2$1)
    (((r:H->A^2^2) g1)$1$2)) (ring_mul k ((m:A^2^2)$2$2) (((r:H->A^2^2)
    g1)$2$2))))) else if n = 2 then ring_neg k (ring_mul k (h) (ring_add k
    (ring_add k (ring_mul k ((m:A^2^2)$1$1) (((r:H->A^2^2) g2)$1$1)) (ring_mul
    k ((m:A^2^2)$1$2) (((r:H->A^2^2) g2)$2$1))) (ring_add k (ring_mul k
    ((m:A^2^2)$2$1) (((r:H->A^2^2) g2)$1$2)) (ring_mul k ((m:A^2^2)$2$2)
    (((r:H->A^2^2) g2)$2$2))))) else ring_neg k (ring_mul k (h) (ring_add k
    (ring_add k (ring_mul k ((m:A^2^2)$1$1) (ring_add k (ring_mul k
    (((r:H->A^2^2) g1)$1$1) (((r:H->A^2^2) g2)$1$1)) (ring_mul k
    (((r:H->A^2^2) g1)$1$2) (((r:H->A^2^2) g2)$2$1)))) (ring_mul k
    ((m:A^2^2)$1$2) (ring_add k (ring_mul k (((r:H->A^2^2) g1)$2$1)
    (((r:H->A^2^2) g2)$1$1)) (ring_mul k (((r:H->A^2^2) g1)$2$2)
    (((r:H->A^2^2) g2)$2$1))))) (ring_add k (ring_mul k ((m:A^2^2)$2$1)
    (ring_add k (ring_mul k (((r:H->A^2^2) g1)$1$1) (((r:H->A^2^2) g2)$1$2))
    (ring_mul k (((r:H->A^2^2) g1)$1$2) (((r:H->A^2^2) g2)$2$2)))) (ring_mul k
    ((m:A^2^2)$2$2) (ring_add k (ring_mul k (((r:H->A^2^2) g1)$2$1)
    (((r:H->A^2^2) g2)$1$2)) (ring_mul k (((r:H->A^2^2) g1)$2$2)
    (((r:H->A^2^2) g2)$2$2))))))))` THEN
  REWRITE_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; RING_SUM]) THEN
  (CONJ_TAC THENL [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g i j. g IN group_carrier G /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
             ==> ((r:H->A^2^2) g)$i$j IN ring_carrier k) /\
    (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> (m:A^2^2)$i$j IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `g:H`) THEN
      ASM_SIMP_TAC[ring_matrix; DIMINDEX_2];
      UNDISCH_TAC `ring_matrix k (m:A^2^2)` THEN
      ASM_SIMP_TAC[ring_matrix; DIMINDEX_2]]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL]; ALL_TAC]) THEN
  (REWRITE_TAC[DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `\n. if n = 0 then group_id (G:H group) else if n
    = 1 then (g1:H) else if n = 2 then (g2:H) else group_mul (G:H group) g1
    g2`; `\n. if n = 0 then ring_mul k (h) (ring_add k ((m:A^2^2)$1$1)
    ((m:A^2^2)$2$2)) else if n = 1 then ring_neg k (ring_mul k (h) (ring_add k
    (ring_add k (ring_mul k ((m:A^2^2)$1$1) (((r:H->A^2^2) g1)$1$1)) (ring_mul
    k ((m:A^2^2)$1$2) (((r:H->A^2^2) g1)$2$1))) (ring_add k (ring_mul k
    ((m:A^2^2)$2$1) (((r:H->A^2^2) g1)$1$2)) (ring_mul k ((m:A^2^2)$2$2)
    (((r:H->A^2^2) g1)$2$2))))) else if n = 2 then ring_neg k (ring_mul k (h)
    (ring_add k (ring_add k (ring_mul k ((m:A^2^2)$1$1) (((r:H->A^2^2)
    g2)$1$1)) (ring_mul k ((m:A^2^2)$1$2) (((r:H->A^2^2) g2)$2$1))) (ring_add
    k (ring_mul k ((m:A^2^2)$2$1) (((r:H->A^2^2) g2)$1$2)) (ring_mul k
    ((m:A^2^2)$2$2) (((r:H->A^2^2) g2)$2$2))))) else ring_neg k (ring_mul k
    (h) (ring_add k (ring_add k (ring_mul k ((m:A^2^2)$1$1) (ring_add k
    (ring_mul k (((r:H->A^2^2) g1)$1$1) (((r:H->A^2^2) g2)$1$1)) (ring_mul k
    (((r:H->A^2^2) g1)$1$2) (((r:H->A^2^2) g2)$2$1)))) (ring_mul k
    ((m:A^2^2)$1$2) (ring_add k (ring_mul k (((r:H->A^2^2) g1)$2$1)
    (((r:H->A^2^2) g2)$1$1)) (ring_mul k (((r:H->A^2^2) g1)$2$2)
    (((r:H->A^2^2) g2)$2$1))))) (ring_add k (ring_mul k ((m:A^2^2)$2$1)
    (ring_add k (ring_mul k (((r:H->A^2^2) g1)$1$1) (((r:H->A^2^2) g2)$1$2))
    (ring_mul k (((r:H->A^2^2) g1)$1$2) (((r:H->A^2^2) g2)$2$2)))) (ring_mul k
    ((m:A^2^2)$2$2) (ring_add k (ring_mul k (((r:H->A^2^2) g1)$2$1)
    (((r:H->A^2^2) g2)$1$2)) (ring_mul k (((r:H->A^2^2) g1)$2$2)
    (((r:H->A^2^2) g2)$2$2)))))))`;
    `\g:H. ((r:H->A^2^2) g)$i$j`; `{n:num | n < 4}`] LT_G6_FIBER) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG; GROUP_ID; GROUP_MUL; ARITH]
      THEN
    LT_G6_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC]) THEN
  (SUBGOAL_THEN `ring_matrix k ((r:H->A^2^2) g1) /\
                        ring_matrix k ((r:H->A^2^2) g2)`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_matrix_mul k ((r:H->A^2^2) g1) (r g2)`]
           RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `(r:H->A^2^2) g2`] RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `(r:H->A^2^2) g1`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o GSYM))) THEN
  (W(fun (asl,w) -> let s = rand w in
            MP_TAC(ISPECL [rand(rator(rator s)); rand s] LT_G6_SUM4)) THEN
  BETA_TAC THEN REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ctac; DISCH_THEN SUBST1_TAC]) THEN
  (ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH; RING_MATRIX_MUL_2])
    THEN
  etac);;

let LT_G7_EQUIV = prove
 (`!(a:A ring) (G:H group) (r1:H->A^N^N) r2.
        field a /\
        group_homomorphism(G,general_linear_group a) r1 /\
        group_homomorphism(G,general_linear_group a) r2 /\
        absolutely_irreducible_group_module a G
          (free_module a {i | i < dimindex(:N)}) (matrix_action a r1) /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g))
        ==> ?c. c IN group_carrier(general_linear_group a) /\
                !g. g IN group_carrier G
                    ==> ring_matrix_mul a c (r1 g) =
                        ring_matrix_mul a (r2 g) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_ISOMORPHISM_MATRIX_ACTION THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `a:A ring`; `I:A->A`;
    `G:H group`; `{i:num | i < dimindex(:N)}`;
    `matrix_action (a:A ring) (r1:H->A^N^N)`;
    `matrix_action (a:A ring) (r2:H->A^N^N)`;
    `matrix_action (a:A ring) (r1:H->A^N^N)`] CARAYOL_THEOREM) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_EPIMORPHISM_I;
    GROUP_MODULE_MATRIX_ACTION;
               GROUP_CHARACTER_MATRIX_ACTION; FIELD_NONTRIVIAL; I_O_ID] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; I_THM] THEN
    ASM_SMT_TAC[FIELD_UNIT; RING_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:H`; `x:num->A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP GROUP_MODULE_ACTION o
    MATCH_MP GROUP_MODULE_MATRIX_ACTION o
    check (fun th -> concl th = `group_homomorphism
      (G:H group,general_linear_group (a:A ring)) (r1:H->A^N^N)`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`g:H`; `x:num->A`]) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(x:num->A) IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))`
     THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  SIMP_TAC[MESON[RESTRICTION_FIXPOINT; IN]
    `!s (f:num->A). EXTENSIONAL s f ==> RESTRICTION s f = f`]);;

let LT_G7_GROUP = prove
 (`!(M:B group) c x y p q.
     c IN group_carrier M /\ x IN group_carrier M /\ y IN group_carrier M /\
     p IN group_carrier M /\ q IN group_carrier M /\
     group_mul M c x = group_mul M y c /\
     group_mul M c (group_mul M p (group_mul M x (group_inv M p))) =
     group_mul M (group_mul M q (group_mul M y (group_inv M q))) c
     ==> group_mul M (group_mul M (group_inv M c)
                  (group_mul M (group_inv M q) (group_mul M c p))) x =
         group_mul M x (group_mul M (group_inv M c)
                  (group_mul M (group_inv M q) (group_mul M c p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `y = group_mul M c (group_mul M x (group_inv M (c:B)))`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC `group_mul M c x = group_mul M y (c:B)` THEN GROUP_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul M c (group_mul M p (group_mul M x (group_inv M p))) =
    group_mul M (group_mul M q (group_mul M
     (group_mul M c (group_mul M x (group_inv M c))) (group_inv M q))) (c:B)`
       THEN
  GROUP_TAC);;

let LT_G7_SCALAR = prove
 (`!(a:A ring) (G:H group) (K:H->bool) (r1:H->A^N^N) r2 c g.
     field a /\
     group_homomorphism(G,general_linear_group a) r1 /\
     group_homomorphism(G,general_linear_group a) r2 /\
     K subgroup_of G /\
     absolutely_irreducible_group_module a (subgroup_generated G K)
       (free_module a {i | i < dimindex(:N)}) (matrix_action a r1) /\
     c IN group_carrier(general_linear_group a) /\
     (!h. h IN K
          ==> ring_matrix_mul a c (r1 h) = ring_matrix_mul a (r2 h) c) /\
     g IN group_carrier G /\
     (!h. h IN K ==> group_mul G g (group_mul G h (group_inv G g)) IN K)
     ==> ?u. u IN ring_carrier a /\
             ring_matrix_mul a (ring_matrix_inv a c)
              (ring_matrix_mul a (ring_matrix_inv a (r2 g))
                (ring_matrix_mul a c (r1 g))) = ring_matrix_scalar a u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `subgroup_generated (G:H group) K`;
                 `r1:H->A^N^N`]
                   ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION_COMMUTANT) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[RING_MATRIX_MUL] THEN X_GEN_TAC `h:H` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:H->A^N^N. group_homomorphism(G,general_linear_group a) r
       ==> r h IN group_carrier(general_linear_group a) /\
           r g IN group_carrier(general_linear_group a) /\
           group_mul (general_linear_group a) (r g)
            (group_mul (general_linear_group a) (r h)
              (group_inv (general_linear_group a) (r g))) =
           r(group_mul G g (group_mul G h (group_inv G g)))`
  (fun th -> MP_TAC(SPEC `r1:H->A^N^N` th) THEN
             MP_TAC(SPEC `r2:H->A^N^N` th)) THENL
   [GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
              GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC LT_G7_GROUP THEN EXISTS_TAC `(r2:H->A^N^N) h` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[]);;

let LT_G7_GRP2 = prove
 (`!(M:B group) a b.
     a IN group_carrier M /\ b IN group_carrier M /\
     group_mul M b (group_inv M a) = group_mul M (group_inv M a) b /\
     group_mul M a (group_mul M b (group_mul M (group_inv M a) b)) =
     group_id M /\
     group_mul M b (group_mul M b b) = group_id M
     ==> b = group_id M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_mul M b b = group_id (M:B group)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul M b b =
      group_mul M a (group_mul M (group_mul M (group_inv M a) b) (b:B))`
    SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM(ASSUME `group_mul M b (group_inv M a) =
                             group_mul M (group_inv M a) (b:B)`)] THEN
    SUBGOAL_THEN
     `group_mul M a (group_mul M (group_mul M b (group_inv M a)) b) =
      group_mul M a (group_mul M b (group_mul M (group_inv M a) (b:B)))`
    SUBST1_TAC THENL [GROUP_TAC; ASM_REWRITE_TAC[]];
    UNDISCH_TAC `group_mul M b (group_mul M b b) = group_id (M:B group)` THEN
    ASM_SIMP_TAC[GROUP_MUL_RID]]);;

let LT_G7_CHAR_TRIVIAL = prove
 (`!(G:H group) (M:B group) (lam:H->B) K w0 z.
     group_homomorphism(G,M) lam /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul M (lam x) (lam y) = group_mul M (lam y) (lam x)) /\
     (!k. k IN K ==> lam k = group_id M) /\
     w0 IN group_carrier G /\ z IN group_carrier G /\
     group_pow G z 3 IN K /\
     group_mul G w0 (group_mul G z (group_mul G (group_inv G w0) z)) IN K
     ==> lam z = group_id M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  MATCH_MP_TAC LT_G7_GRP2 THEN EXISTS_TAC `(lam:H->B) w0` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `group_inv M ((lam:H->B) w0) = lam(group_inv G w0)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_SIMP_TAC[GROUP_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv G w0 IN group_carrier G /\
    group_mul G (group_inv G w0) z IN group_carrier G /\
    group_mul G z (group_mul G (group_inv G w0) z) IN group_carrier G /\
    group_mul G z z IN group_carrier (G:H group)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  UNDISCH_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> group_mul M ((lam:H->B) x) (lam y) = group_mul M (lam y) (lam
            x)`
   (K ALL_TAC) THEN
  UNDISCH_THEN `!k. k IN K ==> (lam:H->B) k = group_id M`
   (fun th -> MP_TAC(SPEC
      `group_mul G w0 (group_mul G z (group_mul G (group_inv G w0) z)):H` th)
        THEN
              MP_TAC(SPEC `group_pow G z 3:H` th)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

let LT_G7_W_INV = prove
 (`ring_mat2 (&1:int) (&0) (&0) (&2) IN
     group_carrier(general_linear_group(integer_mod_ring 3)) /\
   group_inv (general_linear_group(integer_mod_ring 3))
     (ring_mat2 (&1:int) (&0) (&0) (&2)) = ring_mat2 (&1) (&0) (&0) (&2)`,
  MATCH_MP_TAC(MESON[] `!p q r. p /\ q /\ (p ==> (q <=> r)) ==> p /\ r`) THEN
  EXISTS_TAC
   `group_mul (general_linear_group(integer_mod_ring 3))
      (ring_mat2 (&1:int) (&0) (&0) (&2)) (ring_mat2 (&1) (&0) (&0) (&2)) =
    group_id (general_linear_group(integer_mod_ring 3))` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES; ring_sub; INTEGER_MOD_RING;
                LT_Z3_CARRIER_CASES] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
    CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN
    CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN REWRITE_TAC[];
    REWRITE_TAC[GROUP_RULE
     `!G x:A. x IN group_carrier G
              ==> (group_mul G x x = group_id G <=> group_inv G x = x)`]]);;

let LT_G7_DETCHAR = prove
 (`!(G:H group) (M:B group) (E:H->int^2^2) (lam:H->B) w0 z.
     group_homomorphism(G,general_linear_group(integer_mod_ring 3)) E /\
     group_homomorphism(G,M) lam /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> group_mul M (lam x) (lam y) = group_mul M (lam y) (lam x)) /\
     (!k. k IN group_carrier G /\
          E k IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
          ring_matrix_det (integer_mod_ring 3) (E k) = &1
          ==> lam k = group_id M) /\
     w0 IN group_carrier G /\ E w0 = ring_mat2 (&1) (&0) (&0) (&2) /\
     z IN group_carrier G /\ ring_matrix_det (integer_mod_ring 3) (E z) = &1
     ==> lam z = group_id M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `group_homomorphism(G,general_linear_group(integer_mod_ring
    3))
                   (E:H->int^2^2)`) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv G w0 IN group_carrier G /\
    group_mul G (group_inv G w0) z IN group_carrier G /\
    group_mul G z (group_mul G (group_inv G w0) z) IN group_carrier G /\
    group_mul G w0 (group_mul G z (group_mul G (group_inv G w0) z)) IN
      group_carrier G /\
    group_pow G z 3 IN group_carrier (G:H group)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(E:H->int^2^2)(group_pow G z 3) =
    group_pow (general_linear_group(integer_mod_ring 3)) (E z) 3 /\
    E(group_mul G w0 (group_mul G z (group_mul G (group_inv G w0) z))) =
    ring_matrix_mul (integer_mod_ring 3) (ring_mat2 (&1) (&0) (&0) (&2))
     (ring_matrix_mul (integer_mod_ring 3) (E z)
       (ring_matrix_mul (integer_mod_ring 3)
         (ring_mat2 (&1) (&0) (&0) (&2)) (E z))) /\
    ring_matrix_mul (integer_mod_ring 3) (ring_mat2 (&1) (&0) (&0) (&2))
     (ring_matrix_mul (integer_mod_ring 3) (E z)
       (ring_matrix_mul (integer_mod_ring 3)
         (ring_mat2 (&1) (&0) (&0) (&2)) (E z))) IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
        [`G:H group`;
         `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
         `E:H->int^2^2`] GROUP_HOMOMORPHISM_POW) THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN REWRITE_TAC[LT_G7_W_INV; GENERAL_LINEAR_GROUP];
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)))] THEN
      REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[LT_G7_W_INV]];
    ALL_TAC] THEN
  MP_TAC(SPEC `(E:H->int^2^2) z` LT_G7_SL2F3B) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC LT_G7_CHAR_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC
   [`G:H group`;
    `{k | k IN group_carrier G /\
          (E:H->int^2^2) k IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
          ring_matrix_det (integer_mod_ring 3) (E k) = &1}`; `w0:H`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC LT_G7_Q8 THEN ASM_SIMP_TAC[GROUP_POW]);;

let LT_G7_YMUL = prove
 (`!(M:B group) c p1 p2 q1 q2.
     c IN group_carrier M /\ p1 IN group_carrier M /\ p2 IN group_carrier M /\
     q1 IN group_carrier M /\ q2 IN group_carrier M /\
     group_mul M
      (group_mul M (group_inv M c)
        (group_mul M (group_inv M q1) (group_mul M c p1)))
      (group_mul M (group_inv M c) (group_mul M (group_inv M q2) c)) =
     group_mul M
      (group_mul M (group_inv M c) (group_mul M (group_inv M q2) c))
      (group_mul M (group_inv M c)
        (group_mul M (group_inv M q1) (group_mul M c p1)))
     ==> group_mul M (group_inv M c)
          (group_mul M (group_inv M (group_mul M q1 q2))
            (group_mul M c (group_mul M p1 p2))) =
         group_mul M
          (group_mul M (group_inv M c)
            (group_mul M (group_inv M q1) (group_mul M c p1)))
          (group_mul M (group_inv M c)
            (group_mul M (group_inv M q2) (group_mul M c p2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `group_mul M
     (group_mul M (group_inv M c)
       (group_mul M (group_inv M q1) (group_mul M c p1)))
     (group_mul M (group_inv M c) (group_mul M (group_inv M q2) c)) =
    group_mul M
     (group_mul M (group_inv M c) (group_mul M (group_inv M q2) c))
     (group_mul M (group_inv M c)
       (group_mul M (group_inv M q1) (group_mul M (c:B) p1)))` THEN
  GROUP_TAC);;

let LT_G7_YHOM = prove
 (`!(a:A ring) (G:H group) (r1:H->A^N^N) r2 c.
     group_homomorphism(G,general_linear_group a) r1 /\
     group_homomorphism(G,general_linear_group a) r2 /\
     c IN group_carrier(general_linear_group a) /\
     (!g. g IN group_carrier G
          ==> ?u. u IN ring_carrier a /\
                  group_mul (general_linear_group a)
                   (group_inv (general_linear_group a) c)
                   (group_mul (general_linear_group a)
                     (group_inv (general_linear_group a) (r2 g))
                     (group_mul (general_linear_group a) c (r1 g))) =
                  ring_matrix_scalar a u)
     ==> group_homomorphism(G,general_linear_group a)
          (\g. group_mul (general_linear_group a)
                (group_inv (general_linear_group a) c)
                (group_mul (general_linear_group a)
                  (group_inv (general_linear_group a) (r2 g))
                  (group_mul (general_linear_group a) c (r1 g)))) /\
         (!g z. g IN group_carrier G /\
                z IN group_carrier(general_linear_group a)
                ==> group_mul (general_linear_group a)
                     (group_mul (general_linear_group a)
                      (group_inv (general_linear_group a) c)
                      (group_mul (general_linear_group a)
                        (group_inv (general_linear_group a) (r2 g))
                        (group_mul (general_linear_group a) c (r1 g)))) z =
                    group_mul (general_linear_group a) z
                     (group_mul (general_linear_group a)
                      (group_inv (general_linear_group a) c)
                      (group_mul (general_linear_group a)
                        (group_inv (general_linear_group a) (r2 g))
                        (group_mul (general_linear_group a) c (r1 g)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:H`; `z:A^N^N`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(g:H) IN group_carrier G`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:A^N^N) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE])
    THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:H`; `y:H`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC LT_G7_YMUL THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

let LT_G7_DET_FLIP = prove
 (`!x:int^2^2.
     x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
     ~(ring_matrix_det (integer_mod_ring 3) x = (&1:int))
     ==> ring_matrix_det (integer_mod_ring 3)
          (ring_matrix_mul (integer_mod_ring 3)
            (ring_mat2 (&1:int) (&0) (&0) (&2)) x) = &1`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; ring_sub; INTEGER_MOD_RING;
              IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_G7_YONE = prove
 (`!(M:B group) c p q.
     c IN group_carrier M /\ p IN group_carrier M /\ q IN group_carrier M /\
     group_mul M c p = group_mul M q c
     ==> group_mul M (group_inv M c)
          (group_mul M (group_inv M q) (group_mul M c p)) = group_id M /\
         p = group_mul M
              (group_mul M (group_inv M c) (group_mul M q c))
              (group_mul M (group_inv M c)
                (group_mul M (group_inv M q) (group_mul M c p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `group_mul M c p = group_mul M q (c:B)` THEN GROUP_TAC;
    GROUP_TAC]);;

let LT_G7_TRACE_SCALAR_CONJ = prove
 (`!(a:A ring) c (q:A^2^2) e.
     c IN group_carrier(general_linear_group a) /\
     q IN group_carrier(general_linear_group a) /\ e IN ring_carrier a
     ==> ring_matrix_trace a
          (group_mul (general_linear_group a)
            (group_mul (general_linear_group a)
              (group_inv (general_linear_group a) c)
              (group_mul (general_linear_group a) q c))
            (ring_matrix_scalar a e)) =
         ring_mul a e (ring_matrix_trace a q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m:A^2^2. m IN group_carrier(general_linear_group a)
                          ==> ring_matrix a m` ASSUME_TAC THENL
   [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group a)
     (group_inv (general_linear_group a) c)
     (group_mul (general_linear_group a) q c) IN
      group_carrier(general_linear_group a) /\
    group_mul (general_linear_group a) q c IN
      group_carrier(general_linear_group a) /\
    group_inv (general_linear_group a) (c:A^2^2) IN
      group_carrier(general_linear_group a)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace a
     (group_mul (general_linear_group a)
       (group_inv (general_linear_group a) c)
       (group_mul (general_linear_group a) q c)) =
    ring_matrix_trace a (q:A^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `group_inv (general_linear_group a) (c:A^2^2)`;
                   `group_mul (general_linear_group a) (q:A^2^2) c`]
          RING_MATRIX_TRACE_MUL_SYM_2) THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN GROUP_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `e:A`;
    `group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a) q c):A^2^2`]
    RING_MATRIX_SCALAR_CENTRAL) THEN
  MP_TAC(ISPECL [`a:A ring`; `e:A`;
    `group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a) q c):A^2^2`]
    RING_MATRIX_TRACE_DET_SCALAR_MUL) THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let LT_G7_SCALAR_INJ = prove
 (`!(a:A ring) x y.
     (ring_matrix_scalar a x:A^2^2) = ring_matrix_scalar a y ==> x = y`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `\m:A^2^2. m$1$1`) THEN
  SIMP_TAC[ring_matrix_scalar; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let LT_G7_TWIST = prove
 (`!(a:A ring) (G:H group) (K:H->bool) (r1:H->A^2^2) (r2:H->A^2^2)
   (E:H->int^2^2) w0.
     field a /\
     group_homomorphism(G,general_linear_group a) r1 /\
     group_homomorphism(G,general_linear_group a) r2 /\
     K subgroup_of G /\
     (!g h. g IN group_carrier G /\ h IN K
            ==> group_mul G g (group_mul G h (group_inv G g)) IN K) /\
     absolutely_irreducible_group_module a (subgroup_generated G K)
       (free_module a {i | i < dimindex(:2)}) (matrix_action a r1) /\
     (!h. h IN K ==> ring_matrix_trace a (r1 h) = ring_matrix_trace a (r2 h))
       /\
     group_homomorphism(G,general_linear_group(integer_mod_ring 3)) E /\
     (!k. k IN group_carrier G /\
          E k IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
          ring_matrix_det (integer_mod_ring 3) (E k) = &1
          ==> k IN K) /\
     w0 IN group_carrier G /\ E w0 = ring_mat2 (&1) (&0) (&0) (&2)
     ==> ?e. e IN ring_carrier a /\ ring_mul a e e = ring_1 a /\
             !g. g IN group_carrier G
                 ==> ring_matrix_trace a (r2 g) =
                     ring_mul a
                      (if ring_matrix_det (integer_mod_ring 3) (E g) = &1
                       then ring_1 a else e)
                      (ring_matrix_trace a (r1 g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k:H. k IN K ==> k IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:H. g IN group_carrier G
          ==> (r1:H->A^2^2) g IN group_carrier(general_linear_group a) /\
              (r2:H->A^2^2) g IN group_carrier(general_linear_group a)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(G,general_linear_group a) (r1:H->A^2^2)` THEN
    UNDISCH_TAC
     `group_homomorphism(G,general_linear_group a) (r2:H->A^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `subgroup_generated G (K:H->bool)`;
                 `r1:H->A^2^2`; `r2:H->A^2^2`] LT_G7_EQUIV) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r1:H->A^2^2`; `r2:H->A^2^2`;
                 `c:A^2^2`] LT_G7_YHOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC LT_G7_SCALAR THEN
    MAP_EVERY EXISTS_TAC [`G:H group`; `K:H->bool`] THEN ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN K ==> group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) k))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) k))) =
          group_id(general_linear_group a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group(a:A ring):(A^2^2)group`; `c:A^2^2`;
                   `(r1:H->A^2^2) k`; `(r2:H->A^2^2) k`] LT_G7_YONE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
       ASM_SIMP_TAC[];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G /\
        ring_matrix_det (integer_mod_ring 3) ((E:H->int^2^2) z) = &1
        ==> group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) z))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) z))) =
          group_id(general_linear_group a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `general_linear_group(a:A ring):(A^2^2)group`;
                   `E:H->int^2^2`; `\g:H. group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) g))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) g)))`; `w0:H`;
          `z:H`]
           LT_G7_DETCHAR) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:H`; `y:H`] THEN STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[GROUP_INV];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `K:H->bool`; `r1:H->A^2^2`;
                 `r2:H->A^2^2`; `c:A^2^2`; `w0:H`] LT_G7_SCALAR) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
    GENERAL_LINEAR_GROUP))); GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2
      GENERAL_LINEAR_GROUP)))] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3)
     ((E:H->int^2^2)(group_mul G w0 w0)) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `group_homomorphism(G,general_linear_group(integer_mod_ring
     3))
                    (E:H->int^2^2)`) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPECL [`w0:H`; `w0:H`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
    REWRITE_TAC[ring_sub; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul a e e = ring_1 (a:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_G7_SCALAR_INJ THEN EXISTS_TAC `a:A ring` THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_SCALAR_MUL; RING_MATRIX_SCALAR_1] THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o
    check (is_abs o rand o concl)) THEN
    DISCH_THEN(MP_TAC o SPECL [`w0:H`; `w0:H`]) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(r1:H->A^2^2) g IN group_carrier(general_linear_group a) /\
    (r2:H->A^2^2) g IN group_carrier(general_linear_group a) /\
    (E:H->int^2^2) g IN
      group_carrier(general_linear_group(integer_mod_ring 3))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MP_TAC(ASSUME
     `group_homomorphism(G,general_linear_group(integer_mod_ring 3))
                    (E:H->int^2^2)`) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:H->A^2^2) g =
    group_mul (general_linear_group a)
     (group_mul (general_linear_group a)
       (group_inv (general_linear_group a) c)
       (group_mul (general_linear_group a) (r2 g) c))
     (group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) g))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) g))))`
  SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN `group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) g))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) g))) =
          ring_matrix_scalar a (ring_1 a)` SUBST1_TAC THENL
     [REWRITE_TAC[RING_MATRIX_SCALAR_1; GSYM(CONJUNCT1(CONJUNCT2
       GENERAL_LINEAR_GROUP))] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LT_G7_TRACE_SCALAR_CONJ; RING_1; RING_MUL_LID;
                 RING_MATRIX_TRACE_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) g))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) g))) =
          ring_matrix_scalar a e` SUBST1_TAC THENL
   [SUBGOAL_THEN
     `group_mul (general_linear_group a) (ring_matrix_scalar a e:A^2^2)
       (group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) g))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) g)))) =
          group_id(general_linear_group a) /\
      group_mul (general_linear_group a) (ring_matrix_scalar a e)
       (ring_matrix_scalar a e:A^2^2) = group_id(general_linear_group a) /\
      (ring_matrix_scalar a e:A^2^2) IN group_carrier(general_linear_group a)
        /\
      (group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) g))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) g)))) IN
          group_carrier(general_linear_group a)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
         [GROUP_HOMOMORPHISM] o
    check (is_abs o rand o concl)) THEN
        DISCH_THEN(MP_TAC o SPECL [`w0:H`; `g:H`]) THEN
        REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL] THEN MP_TAC(ASSUME
          `group_homomorphism(G,general_linear_group(integer_mod_ring 3))
                    (E:H->int^2^2)`) THEN
        REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
        DISCH_THEN(MP_TAC o SPECL [`w0:H`; `g:H`] o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
        MATCH_MP_TAC LT_G7_DET_FLIP THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
          CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
        ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; GSYM RING_MATRIX_SCALAR_1];
        SUBGOAL_THEN `(group_mul (general_linear_group a)
      (group_inv (general_linear_group a) c)
      (group_mul (general_linear_group a)
        (group_inv (general_linear_group a) ((r2:H->A^2^2) w0))
        (group_mul (general_linear_group a) c ((r1:H->A^2^2) w0)))) IN
          group_carrier(general_linear_group a)`
        MP_TAC THENL
         [REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
          ASM_SIMP_TAC[GROUP_INV];
          ASM_REWRITE_TAC[]];
        REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[GROUP_INV]];
      STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL_LCANCEL_IMP THEN
      MAP_EVERY EXISTS_TAC [`general_linear_group(a:A ring):(A^2^2)group`;
                            `ring_matrix_scalar a (e:A):A^2^2`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LT_G7_TRACE_SCALAR_CONJ] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MATRIX_TRACE_CARRIER; RING_MUL_LID]);;

let LT_G4_TRACE_POW = prove
 (`!(a:A ring) (x:A^2^2) (y:A^2^2).
     x IN group_carrier(general_linear_group a) /\
     y IN group_carrier(general_linear_group a) /\
     ring_matrix_trace a x = ring_matrix_trace a y /\
     ring_matrix_det a x = ring_matrix_det a y
     ==> !n. ring_matrix_trace a (group_pow (general_linear_group a) x n) =
             ring_matrix_trace a (group_pow (general_linear_group a) y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m:A^2^2. m IN group_carrier(general_linear_group a)
                          ==> ring_matrix a m` ASSUME_TAC THENL
   [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_matrix_trace a (group_pow (general_linear_group a) (x:A^2^2) n) =
        ring_matrix_trace a (group_pow (general_linear_group a) y n) /\
        ring_matrix_trace a (group_pow (general_linear_group a) x (SUC n)) =
        ring_matrix_trace a (group_pow (general_linear_group a) (y:A^2^2)
                             (SUC n))`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow] THEN ASM_SIMP_TAC[GROUP_MUL_RID];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[group_pow] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_pow (general_linear_group a) (x:A^2^2) n IN
      group_carrier(general_linear_group a) /\
    group_pow (general_linear_group a) (y:A^2^2) n IN
      group_carrier(general_linear_group a)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]) THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_CAYLEY_HAMILTON_2]);;

let LT_G7_SIGN = prove
 (`!(a:A ring) e.
     field a /\ e IN ring_carrier a /\ ring_mul a e e = ring_1 a
     ==> e = ring_1 a \/ e = ring_neg a (ring_1 a)`,
  (* FLT/ltcond.ml *)
  MATCH_ACCEPT_TAC FIELD_SQUARE_EQ_ONE);;

let LT_G4_CONJ_POW_TRACE = prove
 (`!(a:A ring) (G:H group) (r1:H->A^2^2) (r2:H->A^2^2) s c f j.
     group_homomorphism(G,general_linear_group a) r1 /\
     group_homomorphism(G,general_linear_group a) r2 /\
     s IN group_carrier G /\ c IN group_carrier G /\ f IN group_carrier G /\
     r1 s = r1(group_conjugation G c (group_pow G f j)) /\
     r2 s = r2(group_conjugation G c (group_pow G f j)) /\
     ring_matrix_trace a (r1 f) = ring_matrix_trace a (r2 f) /\
     ring_matrix_det a (r1 f) = ring_matrix_det a (r2 f)
     ==> ring_matrix_trace a (r1 s) = ring_matrix_trace a (r2 s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r:H->A^2^2.
      group_homomorphism(G,general_linear_group a) r
      ==> ring_matrix_trace a
           (r(group_conjugation G c (group_pow G f j))) =
          ring_matrix_trace a
           (group_pow (general_linear_group a:(A^2^2)group) (r f) j) /\
          (r f) IN group_carrier(general_linear_group a:(A^2^2)group)`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:H->A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `general_linear_group(a:A ring):(A^2^2)group`;
                   `r:H->A^2^2`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `group_homomorphism(G,general_linear_group a) (r:H->A^2^2)`
      THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC
      THEN
    ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_POW; GROUP_INV] THEN
    SUBGOAL_THEN
     `group_pow (general_linear_group a) ((r:H->A^2^2) f) j IN
        group_carrier(general_linear_group (a:A ring))`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:H->A^2^2) c IN group_carrier(general_linear_group (a:A ring))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE] THEN
    ASM_MESON_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `r1:H->A^2^2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r2:H->A^2^2`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:A ring`; `(r1:H->A^2^2) f`; `(r2:H->A^2^2) f`]
    LT_G4_TRACE_POW) THEN
  ASM_SIMP_TAC[]);;

let LT_G4_QBAR_TRACE = prove
 (`!(k:A ring) (a:R ring) (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) e K S.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     e IN finite_galois_subfields(subfield_generated k {},k) I /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group a) r1 /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group a) r2 /\
     (!g h. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            h IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            (!x. x IN e ==> g x = h x)
            ==> r1 g = r1 h /\ r2 g = r2 h /\ (g IN K <=> h IN K)) /\
     K subgroup_of galois_group(subfield_generated k {},k) I /\
     (!g h. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            h IN K
            ==> group_conjugation
                 (galois_group(subfield_generated k {},k) I) g h
                IN K) /\
     FINITE S /\
     (!p v m f.
        prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
        f IN K
        ==> ring_matrix_trace a (r1 f) = ring_matrix_trace a (r2 f) /\
            ring_matrix_det a (r1 f) = ring_matrix_det a (r2 f))
     ==> !s. s IN K
             ==> ring_matrix_trace a (r1 s) = ring_matrix_trace a (r2 s)`,
  let isr1 th = can (find_term (fun t -> try fst(dest_var t) = "r1"
                                         with Failure _ -> false)) (concl th)
                                      in
  let isfa th = try fst(dest_const(fst(strip_comb(concl th)))) =
                    "is_frobenius_at" with Failure _ -> false in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `s:A->A`; `S:num->bool`]
    FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ_UNCOND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `j:num` MP_TAC)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `i:num`) (K ALL_TAC)))))))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at] o check isfa)
     THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation (galois_group(subfield_generated k {},k) I)
     c (f:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I) /\
    group_conjugation (galois_group(subfield_generated k {},k) I)
     c (group_pow (galois_group(subfield_generated k {},k) I)
         (f:A->A) j) IN group_carrier
                 (galois_group(subfield_generated k {},k) I) /\
    group_pow (galois_group(subfield_generated k {},k) I) s i IN K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV; GROUP_POW] THEN
    ASM_SMT_TAC[IN_SUBGROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) IN K` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_conjugation (galois_group(subfield_generated k {},k) I)
       c (f:A->A) IN K`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL
       [`group_conjugation (galois_group(subfield_generated k {},k) I)
          c (f:A->A)`;
        `group_pow (galois_group(subfield_generated k {},k) I)
          (s:A->A) i`] o check isr1) THEN
      ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->A) =
      group_conjugation (galois_group(subfield_generated k {},k) I)
       (group_inv (galois_group(subfield_generated k {},k) I) c)
       (group_conjugation (galois_group(subfield_generated k {},k) I)
         c f)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[group_conjugation] THEN GROUP_TAC;
      ASM_SMT_TAC[GROUP_INV]];
    ALL_TAC] THEN
  MATCH_MP_TAC LT_G4_CONJ_POW_TRACE THEN
  MAP_EVERY EXISTS_TAC
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `c:A->A`; `f:A->A`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`s:A->A`;
      `group_conjugation (galois_group(subfield_generated k {},k) I)
        c (group_pow (galois_group(subfield_generated k {},k) I)
            (f:A->A) j)`] o check isr1) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let LT_G4_FL_FIBRE = prove
 (`!(h:A->B) k l (H:C group) (r:(B->B)->C) s g g'.
     group_homomorphism(galois_group(k,l) h,H) r /\
     (!d. d IN group_carrier(galois_group(k,l) h) /\ (!x. x IN s ==> d x = x)
          ==> r d = group_id H) /\
     g IN group_carrier(galois_group(k,l) h) /\
     g' IN group_carrier(galois_group(k,l) h) /\
     (!x. x IN s ==> g x = g' x)
     ==> r g = r g'`,
  (* FLT/galrep.ml *)
  MATCH_ACCEPT_TAC GALOIS_REP_FIXED_SET_AGREE);;

let LT_G4_QBAR_TRACE_FL = prove
 (`!(k:A ring) (a:R ring) (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) s0 K S.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group a) r1 /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group a) r2 /\
     galois_rep_finite_level (subfield_generated k {},k) I
       (general_linear_group a) r1 /\
     galois_rep_finite_level (subfield_generated k {},k) I
       (general_linear_group a) r2 /\
     FINITE s0 /\ s0 SUBSET ring_carrier k /\
     (!g h. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            h IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            (!x. x IN s0 ==> g x = h x)
            ==> (g IN K <=> h IN K)) /\
     K subgroup_of galois_group(subfield_generated k {},k) I /\
     (!g h. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            h IN K
            ==> group_conjugation
                 (galois_group(subfield_generated k {},k) I) g h
                IN K) /\
     FINITE S /\
     (!p v m f.
        prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
        f IN K
        ==> ring_matrix_trace a (r1 f) = ring_matrix_trace a (r2 f) /\
            ring_matrix_det a (r1 f) = ring_matrix_det a (r2 f))
     ==> !s. s IN K
             ==> ring_matrix_trace a (r1 s) = ring_matrix_trace a (r2 s)`,
  let isfl nm th =
    try fst(dest_const(fst(strip_comb(concl th)))) =
          "galois_rep_finite_level" &&
        fst(dest_var(rand(concl th))) = nm
    with Failure _ -> false in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s1:A->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [galois_rep_finite_level] o check (isfl "r1")) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s2:A->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [galois_rep_finite_level] o check (isfl "r2")) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `(s0 UNION s1 UNION s2):A->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LT_G4_QBAR_TRACE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `e:A->bool`; `S:num->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `h:A->A`] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
      `general_linear_group(a:R ring):(R^2^2)group`; `r1:(A->A)->R^2^2`;
      `s1:A->bool`; `g:A->A`; `h:A->A`] LT_G4_FL_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
      `general_linear_group(a:R ring):(R^2^2)group`; `r2:(A->A)->R^2^2`;
      `s2:A->bool`; `g:A->A`; `h:A->A`] LT_G4_FL_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> try fst(dest_var t) = "K"
                               with Failure _ -> false)) (concl th) &&
      can (find_term (fun t -> try fst(dest_var t) = "s0"
                               with Failure _ -> false)) (concl th))) THEN
    ASM SET_TAC[]]);;

let LT_G5_QBAR_EMBED = prove
 (`!L:B ring.
     number_field L
     ==> ?(qb:(B#num)ring) (j:B->B#num).
           qbar_setting qb /\ field qb /\ ring_char qb = 0 /\
           algebraically_closed_field qb /\
           algebraic_extension(subfield_generated qb {},qb) I /\
           ring_monomorphism(L,qb) j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `L:B ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `qb:(B#num)ring` (X_CHOOSE_THEN `j:B->B#num`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`qb:(B#num)ring`; `j:B->B#num`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_char(qb:(B#num)ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_MESON_TAC[number_field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated qb {},qb)
      (I:B#num->B#num)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `algebraic_extension(subfield_generated L {},qb)
        (j:B->B#num)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`I:B->B`; `j:B->B#num`;
        `subfield_generated L {}:B ring`; `L:B ring`;
        `qb:(B#num)ring`] ALGEBRAIC_EXTENSION_TRANS) THEN
      REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[algebraic_extension] THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
        NUMBER_FIELD_ALGEBRAIC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (j:B->B#num) (ring_carrier(subfield_generated L {})) =
      ring_carrier(subfield_generated qb {})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `qb:(B#num)ring`; `j:B->B#num`]
        PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism(subfield_generated L {},qb) (j:B->B#num)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(L,qb) (j:B->B#num)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN
      MESON_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[algebraic_extension] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    X_GEN_TAC `x:B#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->B#num`; `subfield_generated L {}:B ring`;
                   `qb:(B#num)ring`; `x:B#num`] ALGEBRAIC_OVER_RANGE) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[algebraic_extension];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC]);;

let LT_G5_IMAGE_GALOIS = prove
 (`!(L:B ring) (qb:C ring) (j:B->C).
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     field qb /\ ring_monomorphism(L,qb) j
     ==> subfield_generated qb (IMAGE j (ring_carrier L)) =
         subfield_generated qb
          (ring_carrier(subfield_generated qb (IMAGE j (ring_carrier L)))) /\
         ring_carrier(subfield_generated qb (IMAGE j (ring_carrier L))) =
         IMAGE j (ring_carrier L) /\
         ring_isomorphism
          (L,subfield_generated qb (IMAGE j (ring_carrier L))) j /\
         number_field(subfield_generated qb (IMAGE j (ring_carrier L))) /\
         galois_extension
          (subfield_generated
            (subfield_generated qb (IMAGE j (ring_carrier L)))
            {},
           subfield_generated qb (IMAGE j (ring_carrier L))) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(L,qb) (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `L:B ring`; `qb:C ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))) =
    IMAGE (j:B->C) (ring_carrier L)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated qb (IMAGE (j:B->C) (ring_carrier L)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_ISOMORPHIC_IMAGE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (L,subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))) j`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(L,qb) (j:B->C)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (subfield_generated L {},
      subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))) j`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_monomorphism
       (L,subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))) j` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    MESON_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `qb:C ring`]
    GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:C->C`; `j:B->C`;
                 `subfield_generated
                   (subfield_generated qb (IMAGE (j:B->C) (ring_carrier L)))
                   {}`;
                 `subfield_generated L {}:B ring`;
                 `subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED;
                   NUMBER_FIELD_IMP_FIELD];
      REWRITE_TAC[IMAGE_I] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC PRIME_SUBFIELD_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[number_field]];
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])]);;

let LT_G5_FROBENIUS_ELEMENT_EQ_IMAGE = prove
 (`!(h:A->B) (h':C->B) k k' l b Q.
        IMAGE h (ring_carrier k) = IMAGE h' (ring_carrier k')
        ==> frobenius_element(k,l) h b Q = frobenius_element(k',l) h' b Q`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[frobenius_element] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GALOIS_GROUP_EQ_IMAGE th]) THEN
  SUBGOAL_THEN
   `{ring_coset b Q ((h:A->B) a) | a | a IN ring_carrier k /\
                                      h a IN ring_carrier b} =
    IMAGE (ring_coset b Q) (IMAGE h (ring_carrier k) INTER ring_carrier b) /\
    {ring_coset b Q ((h':C->B) a) | a | a IN ring_carrier k' /\
                                       h' a IN ring_carrier b} =
    IMAGE (ring_coset b Q) (IMAGE h' (ring_carrier k') INTER ring_carrier b)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  CONJ_TAC THEN SET_TAC[]);;

let LT_G5_FROB_TRANSPORT = prove
 (`!(L:B ring) (L':C ring) (j:B->C) Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     number_field L' /\
     galois_extension(subfield_generated L' {},L') I /\
     ring_isomorphism(L,L') j /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> !x. x IN ring_carrier L
             ==> frobenius_element(subfield_generated L' {},L') I
                   (ring_of_integers L') (IMAGE j Q) (j x) =
                 j(frobenius_element(subfield_generated L {},L) I
                     (ring_of_integers L) Q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field(L:B ring)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD o
    check (fun th -> concl th = `number_field(L':C ring)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j':C->B` o GEN_REWRITE_RULE I
    [ring_isomorphism]) THEN
  SUBGOAL_THEN `ring_monomorphism(L,L') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) (ring_carrier(subfield_generated L {})) =
    ring_carrier(subfield_generated L' {})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_SUBFIELD_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subfield_generated L {},L') (j:B->C)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(L,L') (j:B->C)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    MESON_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated L {},L') (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `j:B->C`;
                 `subfield_generated L' {}:C ring`;
                 `subfield_generated L {}:B ring`; `L':C ring`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED];
      ASM_REWRITE_TAC[IMAGE_I];
      ASM_MESON_TAC[number_field]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `frobenius_element(subfield_generated L' {},L') I
      (ring_of_integers L') (IMAGE (j:B->C) Q) =
    frobenius_element(subfield_generated L {},L') j
      (ring_of_integers L') (IMAGE j Q)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LT_G5_FROBENIUS_ELEMENT_EQ_IMAGE THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:B ring) {}) = ring_0 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    DISCH_THEN(LABEL_TAC "fc" o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`j:B->C`; `subfield_generated L {}:B ring`;
                 `L':C ring`; `P0:B->bool`; `IMAGE (j:B->C) Q`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers L:B ring`;
                     `ring_of_integers L':C ring`; `j:B->C`; `Q:B->bool`]
        PRIME_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                   RING_IDEAL_IMP_SUBSET];
      UNDISCH_TAC `IMAGE I P0 SUBSET (Q:B->bool)` THEN
      REWRITE_TAC[IMAGE_I] THEN SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `F' = frobenius_element(subfield_generated L {},L') (j:B->C)
           (ring_of_integers L') (IMAGE j Q)` THEN
  ABBREV_TAC
   `n = ideal_norm (ring_of_integers(subfield_generated L {}))
          (P0:B->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(F':C->C) IN
    group_carrier(galois_group(subfield_generated L {},L')
                   (j:B->C))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(F':C->C) IN
      group_carrier(decomposition_group(subfield_generated L {},L')
                     (j:B->C) (IMAGE j Q))` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier L' ==> (F':C->C) y IN ring_carrier L'`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(F':C->C) IN
      group_carrier(galois_group(subfield_generated L {},L')
                   (j:B->C))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN
    MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
              RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `I:B->B`; `j':C->B`; `j:B->C`;
                 `subfield_generated L {}:B ring`; `L':C ring`;
                 `L:B ring`] GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM];
      MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      UNDISCH_TAC `ring_isomorphisms(L,L') (j:B->C,j')` THEN
      REWRITE_TAC[ring_isomorphisms] THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `F':C->C` o CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "fc" (MP_TAC o SPEC
   `\y:B. if y IN ring_carrier L then (j':C->B)((F':C->C)(j y)) else y`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (c ==> d) ==> (b <=> c) ==> d`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->C) x IN ring_carrier(ring_of_integers L')`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_MONOMORPHIC_PREIMAGE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(j:B->C) x` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:C` &&
      free_in `n:num` (concl th))) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(q:B) IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
                    RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `(j':C->B) ((j:B->C) x) = x /\ (j':C->B)(j q) = q /\
                  ring_homomorphism(L',L) j'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_isomorphisms; RING_ISOMORPHISMS_SYM;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_isomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->C) x IN ring_carrier L' /\
                  (F':C->C)(j x) IN ring_carrier L'` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sub L' ((F':C->C)(j x)) (ring_pow L' ((j:B->C) x) n) = j q` THEN
    DISCH_THEN(MP_TAC o AP_TERM `j':C->B`) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_POW; RING_POW] THEN
    MP_TAC(ISPECL [`L':C ring`; `L:B ring`; `j':C->B`]
      RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`L':C ring`; `L:B ring`; `j':C->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(j:B->C) x`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(F':C->C)((j:B->C) x)`; `ring_pow L' ((j:B->C) x) n`]) THEN
    ASM_SIMP_TAC[RING_POW];
    DISCH_THEN(SUBST1_TAC o SYM) THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[ring_isomorphisms; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_isomorphism]]);;

let LT_G5_FROB_LIFT_EMBED = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) l Q.
     qbar_setting qb /\ number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     ring_monomorphism(L,qb) j /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> ?v m g. valuation_lies_over qb (v,m) l /\
                 is_frobenius_at (subfield_generated qb {},qb) I
                   (v,m) l g /\
                 !x. x IN ring_carrier L
                     ==> g(j x) =
                         j(frobenius_element(subfield_generated L {},L)
                             I (ring_of_integers L) Q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(qb:C ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[qbar_setting; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`] LT_G5_IMAGE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L' = subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))`
    THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(L,L') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(L':C ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num L' l IN IMAGE (j:B->C) Q` ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_of_num L l:B` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers L') (IMAGE (j:B->C) Q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers L:B ring`;
                   `ring_of_integers L':C ring`; `j:B->C`; `Q:B->bool`]
      PRIME_IDEAL_ISOMORPHIC_IMAGE_EQ) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                 RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers L')
                         (IMAGE (j:B->C) Q)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L':C ring`; `IMAGE (j:B->C) Q`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_of_num L' l IN IMAGE (j:B->C) Q` THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0;
                      DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:C ring`; `L':C ring`; `l:num`; `IMAGE (j:B->C) Q`]
    LT_FROB_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:C->bool` (X_CHOOSE_THEN `m:C->bool`
    (X_CHOOSE_THEN `g:C->C` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`v:C->bool`; `m:C->bool`; `g:C->C`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `L':C ring`; `j:B->C`; `Q:B->bool`; `l:num`]
    LT_G5_FROB_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(j:B->C) x IN ring_carrier L'` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(j:B->C) x` o check (fun th ->
    is_eq(concl th) && is_abs(lhs(concl th)))) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE]);;

let LT_G5_RESTRICT = prove
 (`!(L:B ring) (qb:C ring) (j:B->C).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     field qb /\ ring_monomorphism(L,qb) j
     ==> ?res. group_homomorphism
                (galois_group(subfield_generated qb {},qb) I,
                 galois_group(subfield_generated L {},L) I) res /\
               (!f x. f IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I)
                         /\
                     x IN ring_carrier L
                     ==> j(res f x) = f(j x)) /\
               ?B. FINITE B /\ B SUBSET ring_carrier L /\
                   !f g. f IN group_carrier
                           (galois_group(subfield_generated qb {},qb)
                             I) /\
                         g IN group_carrier
                           (galois_group(subfield_generated qb {},qb)
                             I) /\
                         (!x. x IN B ==> f(j x) = g(j x))
                         ==> res f = res g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`] LT_G5_IMAGE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L' = subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))`
    THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j':C->B` o GEN_REWRITE_RULE I
    [ring_isomorphism]) THEN
  SUBGOAL_THEN `field(L':C ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(L,L') (j:B->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) (ring_carrier(subfield_generated L {})) =
    ring_carrier(subfield_generated L' {})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_SUBFIELD_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subfield_generated L {},L') (j:B->C)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(L,L') (j:B->C)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    MESON_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated L {},L') (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `j:B->C`;
                 `subfield_generated L' {}:C ring`;
                 `subfield_generated L {}:B ring`; `L':C ring`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED];
      ASM_REWRITE_TAC[IMAGE_I];
      ASM_MESON_TAC[number_field]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(subfield_generated L {},L') (j:B->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `j:B->C`;
                   `subfield_generated L' {}:C ring`;
                   `subfield_generated L {}:B ring`; `L':C ring`]
      FINITE_EXTENSION_EQ_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
        ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED];
        ASM_REWRITE_TAC[IMAGE_I]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[number_field]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subfield_generated L {},qb) (j:B->C)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(L,qb) (j:B->C)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    MESON_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated L {},qb) (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(subfield_generated qb {},qb) I =
    galois_group(subfield_generated L {},qb) (j:B->C)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN REWRITE_TAC[IMAGE_I] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC PRIME_SUBFIELD_MONOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `subfield_generated (qb:C ring) (ring_carrier L') = L'`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (L':C ring) subfield_of qb` ASSUME_TAC THENL
   [EXPAND_TAC "L'" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) (ring_carrier(subfield_generated L {})) SUBSET
    ring_carrier L'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (j:B->C) (ring_carrier L)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN
      REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      ASM_REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `normal_extension(subfield_generated L {},
                     subfield_generated qb (ring_carrier L')) (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `subfield_generated L {}:B ring`;
                 `qb:C ring`; `ring_carrier L':C->bool`]
    GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBST1_TAC(ASSUME
   `subfield_generated (qb:C ring) (ring_carrier L') = L'`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `I:B->B`; `j':C->B`; `j:B->C`;
                 `subfield_generated L {}:B ring`; `L':C ring`;
                 `L:B ring`] GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM];
      MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      UNDISCH_TAC `ring_isomorphisms(L,L') (j:B->C,j')` THEN
      REWRITE_TAC[ring_isomorphisms] THEN SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[group_isomorphisms] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC
   `(\s y. if y IN ring_carrier L then (j':C->B)(s((j:B->C) y)) else y) o
    (\f x. if x IN ring_carrier L' then (f:C->C) x else x)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `galois_group(subfield_generated L {},L') (j:B->C)` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC;
    ALL_TAC] THENL
  [ALL_TAC;
   MP_TAC(ISPECL [`j:B->C`; `subfield_generated L {}:B ring`;
                  `qb:C ring`; `ring_carrier L':C->bool`]
     FINITE_GALOIS_SUBFIELD_RESTRICTION_EQ) THEN
   ANTS_TAC THENL
    [REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN ASM_REWRITE_TAC[] THEN
     ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED];
     ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `b:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "beq")))) THEN
   EXISTS_TAC `IMAGE (j':C->B) b` THEN REPEAT CONJ_TAC THENL
    [ASM_SIMP_TAC[FINITE_IMAGE];
     UNDISCH_TAC `(b:C->bool) SUBSET ring_carrier L'` THEN
     REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
     ASM_SMT_TAC[ring_isomorphisms; RING_HOMOMORPHISM_IN_CARRIER];
     MAP_EVERY X_GEN_TAC [`f:C->C`; `g:C->C`] THEN STRIP_TAC THEN
     GEN_REWRITE_TAC BINOP_CONV [o_THM] THEN AP_TERM_TAC THEN
     CONV_TAC(BINOP_CONV BETA_CONV) THEN
     REMOVE_THEN "beq" (MP_TAC o SPECL [`f:C->C`; `g:C->C`]) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
     X_GEN_TAC `y:C` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `(j':C->B) y`) THEN
     ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
     SUBGOAL_THEN `(j:B->C)((j':C->B) y) = y` (fun th -> REWRITE_TAC[th]) THEN
     ASM_SMT_TAC[ring_isomorphisms; SUBSET]]] THEN
  MAP_EVERY X_GEN_TAC [`f:C->C`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN ring_carrier L' ==> (f:C->C) y IN ring_carrier L'`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated L {},qb) (j:B->C),
        galois_group(subfield_generated L {},L') j)
       (\f x. if x IN ring_carrier L' then (f:C->C) x else x)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:C->C` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PERMUTES_IN_IMAGE o CONJUNCT1) THEN
    DISCH_THEN(fun th -> X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      MP_TAC(SPEC `y:C` th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) x IN ring_carrier L'` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[ring_isomorphisms]);;

let LT_G5_FROB_IN_GALOIS = prove
 (`!(L:B ring) Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> frobenius_element(subfield_generated L {},L) I
           (ring_of_integers L) Q IN
         group_carrier(galois_group(subfield_generated L {},L) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:B ring) {}) = ring_0 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    DISCH_THEN(MP_TAC o SPEC
     `frobenius_element(subfield_generated (L:B ring) {},L) I
       (ring_of_integers L) Q` o CONJUNCT1 o CONJUNCT2) THEN
    MESON_TAC[]]);;

let LT_G5_RESTRICT_FROB = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) res g l Q.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     ring_monomorphism(L,qb) j /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     (!f x. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            x IN ring_carrier L
            ==> j(res f x) = f(j x)) /\
     g IN group_carrier(galois_group(subfield_generated qb {},qb) I)
       /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1 /\
     (!x. x IN ring_carrier L
          ==> g(j x) =
              j(frobenius_element(subfield_generated L {},L) I
                  (ring_of_integers L) Q x))
     ==> res g = frobenius_element(subfield_generated L {},L) I
                   (ring_of_integers L) Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `Q:B->bool`; `l:num`] LT_G5_FROB_IN_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `fq = frobenius_element(subfield_generated (L:B ring) {},L) I
          (ring_of_integers L) Q` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(res:(C->C)->(B->B)) g IN
    group_carrier(galois_group(subfield_generated L {},L) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I)
      (res:(C->C)->(B->B))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f y. f IN group_carrier
              (galois_group(subfield_generated L {},L) I) /\
          y IN ring_carrier L
          ==> (f:B->B) y IN ring_carrier L`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_GALOIS_GROUP] THEN MESON_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f y. f IN group_carrier
              (galois_group(subfield_generated L {},L) I) /\
          ~(y IN ring_carrier L)
          ==> (f:B->B) y = y`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_GALOIS_GROUP; permutes] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier L` THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let LT_G4_RES_REP = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) res B (a:R ring) (rr:(B->B)->R^2^2) H.
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     FINITE B /\ B SUBSET ring_carrier L /\ ring_homomorphism(L,qb) j /\
     (!f g. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            g IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            (!x. x IN B ==> f(j x) = g(j x))
            ==> res f = res g) /\
     group_homomorphism
      (galois_group(subfield_generated L {},L) I,
       general_linear_group a) rr /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     (!g h. g IN group_carrier
              (galois_group(subfield_generated L {},L) I) /\
            h IN H
            ==> group_conjugation
                  (galois_group(subfield_generated L {},L) I) g h
                IN H)
     ==> group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,
           general_linear_group a) (rr o res) /\
         galois_rep_finite_level (subfield_generated qb {},qb) I
           (general_linear_group a) (rr o res) /\
         FINITE(IMAGE j B) /\ IMAGE j B SUBSET ring_carrier qb /\
         (!g h. g IN group_carrier
                  (galois_group(subfield_generated qb {},qb) I) /\
                h IN group_carrier
                  (galois_group(subfield_generated qb {},qb) I) /\
                (!x. x IN IMAGE j B ==> g x = h x)
                ==> (res g IN H <=> res h IN H)) /\
         {f | f IN group_carrier
                (galois_group(subfield_generated qb {},qb) I) /\
              res f IN H} subgroup_of
         galois_group(subfield_generated qb {},qb) I /\
         (!g h. g IN group_carrier
                  (galois_group(subfield_generated qb {},qb) I) /\
                h IN group_carrier
                  (galois_group(subfield_generated qb {},qb) I) /\
                res h IN H
                ==> res(group_conjugation
                         (galois_group(subfield_generated qb {},qb)
                           I)
                         g h) IN H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (j:B->C) B SUBSET ring_carrier qb` ASSUME_TAC THENL
   [UNDISCH_TAC `(B:B->bool) SUBSET ring_carrier L` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(res:(C->C)->(B->B)) I = I /\
    (rr:(B->B)->R^2^2) I = group_id(general_linear_group a)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          galois_group(subfield_generated L {},L) I)
         (res:(C->C)->(B->B))` THEN
      REWRITE_TAC[group_homomorphism; GALOIS_GROUP] THEN SMT_TAC[];
      UNDISCH_TAC
       `group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group a) (rr:(B->B)->R^2^2)` THEN
      REWRITE_TAC[group_homomorphism; GALOIS_GROUP] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `galois_group(subfield_generated L {},L) (I:B->B)` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[galois_rep_finite_level] THEN
    EXISTS_TAC `IMAGE (j:B->C) B` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    X_GEN_TAC `g:C->C` THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(res:(C->C)->(B->B)) g = res I` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[I_THM] THEN
      MP_TAC(ISPEC
        `galois_group(subfield_generated qb {},qb) (I:C->C)`
        GROUP_ID) THEN
      REWRITE_TAC[GALOIS_GROUP];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(res:(C->C)->(B->B)) g = res h`
      (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `galois_group(subfield_generated L {},L) (I:B->B)` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:C->C`; `h:C->C`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated qb {},qb) I,
        galois_group(subfield_generated L {},L) I)
       (res:(C->C)->(B->B))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(res:(C->C)->(B->B)) g`; `(res:(C->C)->(B->B)) h`]) THEN
    ASM_SIMP_TAC[group_conjugation]]);;

let LT_G5_SUBFIELD_OPS = prove
 (`!(qb:C ring) L'.
     L' = subfield_generated qb (ring_carrier L')
     ==> ring_sub L' = ring_sub qb /\ ring_pow L' = ring_pow qb /\
         ring_of_num L' = ring_of_num qb /\
         (!x. x IN ring_carrier(ring_of_integers L') <=>
              x IN ring_carrier(ring_of_integers qb) /\ x IN ring_carrier
                L')`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[th]) THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
    RING_OF_NUM_SUBFIELD_GENERATED; RING_OF_INTEGERS_SUBFIELD_GENERATED;
    IN_INTER]);;

let LT_G5_FROB_RESTRICT_ALL =
  let lt_g5_roi_ops = prove
   (`!k:A ring.
       ring_add(ring_of_integers k) = ring_add k /\
       ring_sub(ring_of_integers k) = ring_sub k /\
       ring_pow(ring_of_integers k) = ring_pow k`,
    REWRITE_TAC[ring_of_integers; SUBRING_GENERATED;
                RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]) in
  let lt_g5_sub3 = RING_RULE
   `!r a g u w:A.
       a IN ring_carrier r /\ g IN ring_carrier r /\
       u IN ring_carrier r /\ w IN ring_carrier r
       ==> ring_sub r a w =
           ring_add r (ring_sub r (ring_sub r a u) (ring_sub r g u))
                      (ring_sub r g w)` in
  prove
 (`!(qb:C ring) (L':C ring) p v m f.
     qbar_setting qb /\ field qb /\
     L' = subfield_generated qb (ring_carrier L') /\ number_field L' /\
     galois_extension(subfield_generated L' {},L') I /\
     galois_extension(subfield_generated qb {},qb) I /\
     prime p /\ valuation_lies_over qb (v,m) p /\
     is_frobenius_at (subfield_generated qb {},qb) I (v,m) p f /\
     (!Q. prime_ideal (ring_of_integers L') Q /\ ring_of_num L' p IN Q
          ==> ramification_index (integer_ring,ring_of_integers L')
                (ring_of_int L') Q = 1)
     ==> (\x. if x IN ring_carrier L' then f x else x) =
         frobenius_element(subfield_generated L' {},L') I
           (ring_of_integers L') (m INTER ring_carrier(ring_of_integers L'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(L',qb) (I:C->C)` ASSUME_TAC THENL
   [SUBST1_TAC(ASSUME
     `L' = subfield_generated (qb:C ring) (ring_carrier L')`) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; I_THM; IMAGE_I;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    REWRITE_TAC[SUBFIELD_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers L')
      (m INTER ring_carrier(ring_of_integers (L':C ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers L':C ring`; `ring_of_integers qb:C ring`;
      `I:C->C`; `m INTER ring_carrier(ring_of_integers (qb:C ring))`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
        ASM_SMT_TAC[ring_monomorphism];
        UNDISCH_TAC `valuation_lies_over (qb:C ring) (v,m) p` THEN
        REWRITE_TAC[valuation_lies_over] THEN
        MESON_TAC[VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS]];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; I_THM] THEN
      REWRITE_TAC[MATCH_MP LT_G5_SUBFIELD_OPS (ASSUME
       `L' = subfield_generated (qb:C ring) (ring_carrier L')`)] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(qb:C ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[QBAR_SETTING_ALGEBRAIC]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(L':C ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (L':C ring) p IN ring_carrier(ring_of_integers
    L')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (L':C ring)`; `p:num`] RING_OF_NUM) THEN
    REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (qb:C ring) p IN m` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_lies_over (qb:C ring) (v,m) p` THEN
    SIMP_TAC[valuation_lies_over; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:C ring`; `p:num`; `v:C->bool`; `m:C->bool`; `p:num`;
                 `f:C->C`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Q1 = m INTER ring_carrier(ring_of_integers (L':C ring))` THEN
  SUBGOAL_THEN `ring_of_num (L':C ring) p IN Q1` ASSUME_TAC THENL
   [EXPAND_TAC "Q1" THEN ASM_REWRITE_TAC[IN_INTER] THEN
    REWRITE_TAC[MATCH_MP LT_G5_SUBFIELD_OPS (ASSUME
     `L' = subfield_generated (qb:C ring) (ring_carrier L')`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L') (ring_of_int L')
      (Q1:C->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers L') (Q1:C->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L':C ring`; `Q1:C->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_of_num (L':C ring) p IN Q1` THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0;
                      DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:C ring`; `L':C ring`; `p:num`; `Q1:C->bool`]
    LT_FROB_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:C->bool` (X_CHOOSE_THEN `m1:C->bool`
    (X_CHOOSE_THEN `g1:C->C` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`L':C ring`; `p:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L':C ring) {}))
           {ring_of_num L' p}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q1:C->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated L' {}:C ring`;
                 `L':C ring`; `P0:C->bool`; `Q1:C->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBFIELD_GENERATED];
      ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fc" o CONJUNCT1 o CONJUNCT2) THEN
  ABBREV_TAC
   `n = ideal_norm (ring_of_integers(subfield_generated L' {}))
          (P0:C->bool)` THEN
  REMOVE_THEN "fc" (fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `(\x. if x IN ring_carrier L' then (f:C->C) x else x) IN
    group_carrier(galois_group(subfield_generated L' {},L') I)`
  ASSUME_TAC THENL
   [
  SUBGOAL_THEN
     `galois_group(subfield_generated qb {},qb) I =
      galois_group(subfield_generated L' {},qb) (I:C->C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN REWRITE_TAC[IMAGE_I] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`L':C ring`; `qb:C ring`; `I:C->C`]
        PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `(f:C->C) IN
      group_carrier(galois_group(subfield_generated L' {},qb) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(f:C->C) IN group_carrier(decomposition_group
          (subfield_generated qb {},qb) I
          (m INTER ring_carrier(ring_of_integers qb)))` THEN
      REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:C->C`; `subfield_generated L' {}:C ring`;
                   `qb:C ring`; `ring_carrier L':C->bool`]
      GALOIS_GROUP_RESTRICTION_HOMOMORPHISM) THEN
    SUBST1_TAC(SYM(ASSUME
      `L' = subfield_generated (qb:C ring) (ring_carrier L')`)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        SUBST1_TAC(ASSUME
         `L' = subfield_generated (qb:C ring) (ring_carrier L')`) THEN
        MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[IMAGE_I; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
        MATCH_MP_TAC GALOIS_IMP_NORMAL_EXTENSION THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:C->C` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN ring_carrier L' ==> f y IN ring_carrier L'`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x. if x IN ring_carrier L' then (f:C->C) x else x) y IN
                  ring_carrier L'` MP_TAC THENL
     [UNDISCH_TAC
       `(\x. if x IN ring_carrier L' then (f:C->C) x else x) IN
        group_carrier(galois_group(subfield_generated L' {},L')
          I)` THEN
      REWRITE_TAC[IN_GALOIS_GROUP] THEN
      ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP LT_G5_SUBFIELD_OPS (ASSUME
     `L' = subfield_generated (qb:C ring) (ring_carrier L')`))))]) THEN
  SUBGOAL_THEN `(f:C->C) x IN ring_carrier(ring_of_integers L')`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated L' {}:C ring`;
                 `L':C ring`; `P0:C->bool`; `Q1:C->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBFIELD_GENERATED];
      ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `ideal_norm (ring_of_integers(subfield_generated
     (L':C ring) {})) (P0:C->bool) = n`] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
    MP_TAC(SPEC `frobenius_element(subfield_generated L' {},L') I
                  (ring_of_integers L') (Q1:C->bool)`
           (CONJUNCT1(CONJUNCT2 th)))) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP DECOMPOSITION_GROUP_RING_OF_INTEGERS) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g1:C->C) x = frobenius_element(subfield_generated L' {},L') I
                    (ring_of_integers L') (Q1:C->bool) x`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(\x. if x IN ring_carrier L' then (g1:C->C) x else x) =
      frobenius_element(subfield_generated L' {},L') I
        (ring_of_integers L') (Q1:C->bool)` THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:C`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALL_TAC THEN
  UNDISCH_TAC
   `!x:C. x IN ring_carrier(ring_of_integers (qb:C ring))
          ==> ring_sub qb ((f:C->C) x) (ring_pow qb x p) IN m` THEN
  DISCH_THEN(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ALL_TAC THEN
  MP_TAC(ISPECL [`qb:C ring`; `p:num`; `v1:C->bool`; `m1:C->bool`; `p:num`;
                 `g1:C->C`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP LT_G5_SUBFIELD_OPS (ASSUME
     `L' = subfield_generated (qb:C ring) (ring_carrier L')`))))]) THEN
  ALL_TAC THEN
  SUBGOAL_THEN
   `(!u w:C. u IN Q1 /\ w IN Q1 ==> ring_add L' u w IN Q1) /\
    (!u w:C. u IN Q1 /\ w IN Q1 ==> ring_sub L' u w IN Q1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ad") (LABEL_TAC "sb")) THENL
   [MP_TAC(ISPECL [`ring_of_integers L':C ring`; `Q1:C->bool`]
      PRIME_IMP_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers L':C ring`; `Q1:C->bool`; `u:C`; `w:C`]
        IN_RING_IDEAL_ADD);
      MP_TAC(ISPECL [`ring_of_integers L':C ring`; `Q1:C->bool`; `u:C`; `w:C`]
        IN_RING_IDEAL_SUB)] THEN
    ASM_REWRITE_TAC[lt_g5_roi_ops];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:C. y IN ring_carrier(ring_of_integers L') /\ (y IN m \/ y IN m1)
          ==> y IN Q1`
  (LABEL_TAC "q1") THENL
   [MAP_EVERY (fun t -> MP_TAC(ASSUME t))
     [`m INTER ring_carrier(ring_of_integers (L':C ring)) = Q1`;
      `m1 INTER ring_carrier(ring_of_integers (L':C ring)) = Q1`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  ALL_TAC THEN
  MP_TAC(ISPECL [`L':C ring`; `(f:C->C) x`;
    `frobenius_element(subfield_generated L' {},L') I
       (ring_of_integers L') (Q1:C->bool) x`;
    `ring_pow L' (x:C) p`; `ring_pow L' (x:C) n`] lt_g5_sub3) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "ad" MATCH_MP_TAC THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "sb" MATCH_MP_TAC THEN CONJ_TAC THEN
  USE_THEN "q1" MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REWRITE_RULE[lt_g5_roi_ops]
     (ISPEC `ring_of_integers L':C ring` RING_SUB);
                 REWRITE_RULE[lt_g5_roi_ops]
     (ISPEC `ring_of_integers L':C ring` RING_POW)];
    DISJ1_TAC THEN
    REWRITE_TAC[MATCH_MP LT_G5_SUBFIELD_OPS (ASSUME
     `L' = subfield_generated (qb:C ring) (ring_carrier L')`)] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REWRITE_RULE[lt_g5_roi_ops]
     (ISPEC `ring_of_integers L':C ring` RING_SUB);
                 REWRITE_RULE[lt_g5_roi_ops]
     (ISPEC `ring_of_integers L':C ring` RING_POW)];
    DISJ2_TAC THEN
    REWRITE_TAC[MATCH_MP LT_G5_SUBFIELD_OPS (ASSUME
     `L' = subfield_generated (qb:C ring) (ring_carrier L')`)] THEN
    ASM_REWRITE_TAC[]]);;

let LT_G5_RES_FROB_ALL = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) res p v m f.
     qbar_setting qb /\ field qb /\
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     ring_monomorphism(L,qb) j /\
     galois_extension(subfield_generated qb {},qb) I /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     (!f x. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            x IN ring_carrier L
            ==> j(res f x) = f(j x)) /\
     prime p /\
     (!Q. prime_ideal (ring_of_integers L) Q /\ ring_of_num L p IN Q
          ==> ramification_index (integer_ring,ring_of_integers L)
                (ring_of_int L) Q = 1) /\
     (!Q. prime_ideal (ring_of_integers
             (subfield_generated qb (IMAGE j (ring_carrier L)))) Q /\
          ring_of_num (subfield_generated qb (IMAGE j (ring_carrier L))) p
            IN Q
          ==> ramification_index
                (integer_ring,ring_of_integers
                   (subfield_generated qb (IMAGE j (ring_carrier L))))
                (ring_of_int
                   (subfield_generated qb (IMAGE j (ring_carrier L))))
                Q = 1) /\
     valuation_lies_over qb (v,m) p /\
     is_frobenius_at (subfield_generated qb {},qb) I (v,m) p f
     ==> res f =
         frobenius_element(subfield_generated L {},L) I
           (ring_of_integers L)
           {x | x IN ring_carrier(ring_of_integers L) /\ j x IN m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`] LT_G5_IMAGE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `L' = subfield_generated (qb:C ring) (IMAGE (j:B->C) (ring_carrier L))`
     THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `Q = {x | x IN ring_carrier(ring_of_integers L) /\ (j:B->C) x IN m}` THEN
  SUBGOAL_THEN `ring_char(qb:C ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[QBAR_SETTING_ALGEBRAIC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:C ring`; `p:num`; `v:C->bool`; `m:C->bool`; `p:num`;
                 `f:C->C`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:C->C) IN
    group_carrier(galois_group(subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:C->C) IN group_carrier(decomposition_group
        (subfield_generated qb {},qb) I
        (m INTER ring_carrier(ring_of_integers qb)))` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers L,ring_of_integers qb) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
    ASM_SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers L) (Q:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers L:B ring`; `ring_of_integers qb:C ring`;
      `j:B->C`; `m INTER ring_carrier(ring_of_integers (qb:C ring))`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `valuation_lies_over (qb:C ring) (v,m) p` THEN
      REWRITE_TAC[valuation_lies_over] THEN
      MESON_TAC[VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "Q" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (L:B ring) p IN Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (L:B ring)`; `p:num`] RING_OF_NUM) THEN
      REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED];
      SUBGOAL_THEN `(j:B->C)(ring_of_num L p) = ring_of_num qb p`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; ring_monomorphism];
        ALL_TAC] THEN
      UNDISCH_TAC `valuation_lies_over (qb:C ring) (v,m) p` THEN
      SIMP_TAC[valuation_lies_over; RING_OF_INT_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
      (Q:B->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) Q = m INTER ring_carrier(ring_of_integers L')`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (j:B->C) (ring_carrier(ring_of_integers L)) =
      ring_carrier(ring_of_integers L')`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_RING_OF_INTEGERS) THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM; ring_epimorphism];
      EXPAND_TAC "Q" THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:C ring`; `L':C ring`; `p:num`; `v:C->bool`;
                 `m:C->bool`; `f:C->C`] LT_G5_FROB_RESTRICT_ALL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `L':C ring`; `j:B->C`; `Q:B->bool`; `p:num`]
    LT_G5_FROB_TRANSPORT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC LT_G5_RESTRICT_FROB THEN
  MAP_EVERY EXISTS_TAC [`qb:C ring`; `j:B->C`; `p:num`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(j:B->C) x IN ring_carrier L'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(j:B->C) x` o
    check (is_abs o lhand o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let LT_G4_DEG1 = prove
 (`!(L:B ring) H Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     frobenius_element(subfield_generated L {},L) I
       (ring_of_integers L) Q IN H
     ==> prime_ideal
           (ring_of_integers(subfield_generated L (fixed_field L H)))
           {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q} /\
         ~({x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q} =
           {ring_0(subfield_generated L (fixed_field L H))}) /\
         {x | x IN ring_carrier(ring_of_integers
                (subfield_generated L {})) /\
              I x IN {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q}} =
         lt_rat_prime L l /\
         residue_degree
           (ring_of_integers(subfield_generated L {}),
            ring_of_integers(subfield_generated L (fixed_field L H))) I
           {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ x IN Q} = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[lt_rat_prime] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [USE_THEN "P0im" (MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:B ring) {}) = ring_0 L /\
                ring_0(subfield_generated (L:B ring) (fixed_field L H)) =
                ring_0 L`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  ABBREV_TAC `fr = frobenius_element(subfield_generated (L:B ring) {},L)
                     I (ring_of_integers L) Q` THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION]
      THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!f. f IN H
                    ==> f IN group_carrier(galois_group
                          (subfield_generated L {},L) (I:B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `H subgroup_of galois_group(subfield_generated L {},L) (I:B->B)`) THEN
    SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated L (fixed_field L H)) =
    fixed_field (L:B ring) H`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    SUBGOAL_THEN `f IN group_carrier(galois_group(subfield_generated L {},L) (I:B->B))` MP_TAC THENL
     [ASM_SIMP_TAC[]; SIMP_TAC[IN_GALOIS_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated L {}) SUBSET
    ring_carrier(subfield_generated L (fixed_field L H)) /\
    ring_carrier(subfield_generated L (fixed_field L H)) SUBSET
    ring_carrier(L:B ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; fixed_field; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:B ring`; `{}:B->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `f IN group_carrier(galois_group
                      (subfield_generated L {},L) (I:B->B))`
      MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[IN_GALOIS_GROUP; I_THM]] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated L {},
                      subfield_generated L (fixed_field L H)) (I:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_homomorphism; I_THM; IMAGE_I] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers(subfield_generated L (fixed_field L
     H)),
                      ring_of_integers L) (I:B->B) /\
    ring_homomorphism(ring_of_integers(subfield_generated L {}),
       ring_of_integers(subfield_generated L (fixed_field L H))) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  ABBREV_TAC
   `P6 = {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L H))) /\ (x:B) IN Q}`
                    THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated L (fixed_field L H)))
                (P6:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated L (fixed_field L H)):B ring`;
      `ring_of_integers L:B ring`; `I:B->B`; `Q:B->bool`]
     PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (P6:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P6" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; I_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ASSUME
       `ring_homomorphism(ring_of_integers(subfield_generated L {}),
          ring_of_integers(subfield_generated L (fixed_field L H))) (I:B->B)`)
      THEN REWRITE_TAC[ring_homomorphism; IMAGE_I; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      UNDISCH_TAC `(x:B) IN P0` THEN SPEC_TAC(`x:B`,`x:B`) THEN
      REWRITE_TAC[GSYM SUBSET] THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL];
      MP_TAC(ASSUME `IMAGE I P0 SUBSET (Q:B->bool)`) THEN
      REWRITE_TAC[IMAGE_I; SUBSET] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P6 = {ring_0(L:B ring)})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(P0 = {ring_0(L:B ring)})` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(a:B) IN s /\ s SUBSET {a} ==> s = {a}`) THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM(ASSUME `P6 = {ring_0(L:B ring)}`)] THEN
      MP_TAC(ASSUME `IMAGE I P0 SUBSET (P6:B->bool)`) THEN
      REWRITE_TAC[IMAGE_I]] THEN
    MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated L {}):B ring`;
      `P0:B->bool`] IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ABBREV_TAC
     `J = {x | x IN ring_carrier(ring_of_integers
                    (subfield_generated L {})) /\
               I x IN (P6:B->bool)}` THEN
    SUBGOAL_THEN `proper_ideal (ring_of_integers(subfield_generated L {}):B ring) (J:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN
      MP_TAC(ISPECL [`ring_of_integers(subfield_generated L {}):B
          ring`; `ring_of_integers(subfield_generated L (fixed_field L H)):B
          ring`; `I:B->B`; `P6:B->bool`]
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[prime_ideal]];
      ALL_TAC] THEN
    SUBGOAL_THEN `P0 SUBSET (J:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `(x:B) IN P0` THEN SPEC_TAC(`x:B`,`x:B`) THEN
        REWRITE_TAC[GSYM SUBSET] THEN
        ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; PRIME_IMP_RING_IDEAL];
        MP_TAC(ASSUME `IMAGE I P0 SUBSET (P6:B->bool)`) THEN
        REWRITE_TAC[IMAGE_I; SUBSET; I_THM] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(subfield_generated L {}):B ring`;
        `P0:B->bool`]
      DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; NUMBER_FIELD_SUBFIELD_GENERATED;
                 RING_OF_INTEGERS] THEN
    REWRITE_TAC[maximal_ideal] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `J:B->bool`) THEN
    ASM_REWRITE_TAC[PSUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated L {}:B ring`; `subfield_generated
      L (fixed_field L H):B ring`;
                 `I:B->B`; `P0:B->bool`; `P6:B->bool`]
    NUMBER_FIELD_RESIDUE_DEGREE_EQ_1_POW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier(ring_of_integers L) /\
    x IN ring_carrier(subfield_generated L (fixed_field L H))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ASSUME
       `ring_homomorphism(ring_of_integers(subfield_generated L
          (fixed_field L H)),ring_of_integers L) (I:B->B)`) THEN
      REWRITE_TAC[ring_homomorphism; IMAGE_I; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      MP_TAC(CONJUNCT1(ISPEC `subfield_generated L (fixed_field L H):B ring`
          RING_OF_INTEGERS_FRACTION_FIELD)) THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; IMAGE_I; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier L` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_carrier(subfield_generated L (fixed_field L H))
                   SUBSET ring_carrier(L:B ring)`) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub L (fr x) (ring_pow L x (ideal_norm
      (ring_of_integers(subfield_generated L {})) P0)) IN (Q:B->bool)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `fr (x:B) = x` SUBST1_TAC THENL
   [UNDISCH_TAC `(x:B) IN ring_carrier(subfield_generated L (fixed_field L
     H))`
    THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[fixed_field; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN EXPAND_TAC "P6" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(subfield_generated L (fixed_field L H)):B
       ring`;
      `ring_pow(ring_of_integers(subfield_generated L (fixed_field L H)))
         (x:B) (ideal_norm (ring_of_integers(subfield_generated L {}))
             P0)`; `x:B`] RING_SUB) THEN
    ASM_SIMP_TAC[RING_POW] THEN
    REWRITE_TAC[RING_OF_INTEGERS; RING_SUB_SUBFIELD_GENERATED;
                RING_POW_SUBFIELD_GENERATED];
    MP_TAC(ISPECL [`ring_of_integers L:B ring`; `Q:B->bool`;
      `ring_sub L (x:B) (ring_pow L x (ideal_norm
          (ring_of_integers(subfield_generated L {})) P0))`]
          IN_RING_IDEAL_NEG) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS; RING_NEG_SUB;
                 RING_POW]]);;

let LT_G4_SEED = prove
 (`!(L:B ring) H Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1 /\
     frobenius_element(subfield_generated L {},L) I
       (ring_of_integers L) Q IN H
     ==> ?s. s IN H /\
             lt_seed_frob L H
               {x | x IN ring_carrier(ring_of_integers
                      (subfield_generated L (fixed_field L H))) /\ x IN Q} =
             group_conjugation
               (galois_group(subfield_generated L {},L) I) s
               (frobenius_element(subfield_generated L {},L) I
                  (ring_of_integers L) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`L:B ring`; `H:(B->B)->bool`; `Q:B->bool`; `l:num`]
    LT_G4_DEG1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `field(subfield_generated (L:B ring) {}) /\
    field(subfield_generated (L:B ring) (fixed_field L H)) /\
    ring_homomorphism(subfield_generated L {},L) (I:B->B) /\
    ring_homomorphism(subfield_generated L (fixed_field L H),L) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (L:B ring) {}`; `L:B ring`;
                 `I:B->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "galH"))) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) {}`;
                 `L:B ring`; `fixed_field (L:B ring) H`]
    GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(ring_of_integers
           (subfield_generated L (fixed_field L H))) /\ x IN Q} SUBSET
    (Q:B->bool)`
  ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) (fixed_field L H)`;
                 `L:B ring`;
                 `{x | x IN ring_carrier(ring_of_integers
                    (subfield_generated L (fixed_field L H))) /\
                       x IN (Q:B->bool)}`;
                 `Q:B->bool`] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  REWRITE_TAC[lt_seed_frob] THEN
  MP_TAC(ISPECL [`L:B ring`; `subfield_generated (L:B ring) (fixed_field L
    H)`;
                 `{x | x IN ring_carrier(ring_of_integers
                    (subfield_generated L (fixed_field L H))) /\
                       x IN (Q:B->bool)}`] LT_PRIME_OVER) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Q' = lt_prime_over (L:B ring) (subfield_generated L (fixed_field L H))
          {x | x IN ring_carrier(ring_of_integers
                 (subfield_generated L (fixed_field L H))) /\ x IN Q}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP (SET_RULE
      `!a b c:B->bool. a INTER b = c ==> c SUBSET a`) th)) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated (L:B ring) (fixed_field L H)`;
                 `L:B ring`;
                 `{x | x IN ring_carrier(ring_of_integers
                    (subfield_generated L (fixed_field L H))) /\
                       x IN (Q:B->bool)}`;
                 `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_SIMP_TAC[IMAGE_I; MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` MP_TAC) THEN
  USE_THEN "galH" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  EXISTS_TAC `s:B->B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!f. f IN H
                    ==> f IN group_carrier(galois_group
                          (subfield_generated L {},L) (I:B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `H subgroup_of galois_group(subfield_generated L {},L) (I:B->B)`) THEN
    SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:B ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:B->bool)` ASSUME_TAC THENL
   [USE_THEN "P0im" (MP_TAC o SPEC `Q:B->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:B ring) {}) = ring_0 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`;
                 `L:B ring`; `P0:B->bool`; `Q:B->bool`]
    NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    DISCH_THEN(MP_TAC o SPEC `s:B->B` o CONJUNCT2 o CONJUNCT2)] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `frobenius_element(subfield_generated L {},L) I
      (ring_of_integers L) Q' =
    group_conjugation (galois_group(subfield_generated L {},L) I) s
      (frobenius_element(subfield_generated L {},L) I
         (ring_of_integers L) (Q:B->bool))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[group_conjugation; GALOIS_GROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `c = group_conjugation (galois_group(subfield_generated L {},L) I)
          s (frobenius_element(subfield_generated L {},L) I
               (ring_of_integers L) (Q:B->bool))` THEN
  SUBGOAL_THEN `(c:B->B) IN H` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[group_conjugation] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:B->B) IN group_carrier(galois_group(subfield_generated L {},L)
                                I)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated L {},L) (I:B->B)`;
                 `H:(B->B)->bool`; `c:B->B`] LT_REL_DEG) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `1` THEN ASM_SIMP_TAC[GROUP_POW_1; ARITH]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `lt_rel_deg (galois_group(subfield_generated L {},L) I) H
      (c:B->B) = 1`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_SIMP_TAC[GROUP_POW_1; ARITH]
     THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[GROUP_POW_1]]);;

let LT_G4_AGREE = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) H (N:B->bool) a b.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     agrees_away_from_finite (subfield_generated L (fixed_field L H))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L H))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e H))
     ==> ?t. FINITE t /\
             !l Q. prime l /\ ~(l IN t) /\
                   prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q
                     /\
                   ramification_index (integer_ring,ring_of_integers L)
                     (ring_of_int L) Q = 1 /\
                   frobenius_element(subfield_generated L {},L) I
                     (ring_of_integers L) Q IN H
                   ==> a(lt_rat_prime L l) =
                       lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                         (lt_lift_of(e(frobenius_element
                            (subfield_generated L {},L) I
                            (ring_of_integers L) Q)))) /\
                       b(lt_rat_prime L l) =
                       lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
                         (lt_lift_of(e(frobenius_element
                            (subfield_generated L {},L) I
                            (ring_of_integers L) Q))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[formal_base_change; eigensystem_map; lt_lift_trace_seed;
              agrees_away_from_finite] THEN
  BETA_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (\P. ring_char(quotient_ring (ring_of_integers
             (subfield_generated (L:B ring) (fixed_field L H))) P)) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `Q:B->bool`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `H:(B->B)->bool`; `Q:B->bool`; `l:num`]
    LT_G4_DEG1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `H:(B->B)->bool`; `Q:B->bool`; `l:num`]
    LT_G4_SEED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{x | x IN ring_carrier(ring_of_integers
           (subfield_generated L (fixed_field L H))) /\ x IN (Q:B->bool)}`)
             THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((l:num) IN IMAGE (\P. ring_char(quotient_ring (ring_of_integers
             (subfield_generated (L:B ring) (fixed_field L H))) P)) s)` THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `{x | x IN ring_carrier(ring_of_integers
             (subfield_generated L (fixed_field L H))) /\
           x IN (Q:B->bool)}` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`ring_of_integers(subfield_generated (L:B ring) (fixed_field L H))`;
      `{x | x IN ring_carrier(ring_of_integers
              (subfield_generated L (fixed_field L H))) /\
            x IN (Q:B->bool)}`; `l:num`] RING_OF_NUM_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
                    RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[satake_pow] THEN
  SIMP_TAC[RING_POW_1; CONJUNCT1 COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  SUBGOAL_THEN `!f. f IN H
                    ==> f IN group_carrier(galois_group
                          (subfield_generated L {},L) (I:B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `H subgroup_of galois_group(subfield_generated L {},L) (I:B->B)`) THEN
    SIMP_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated L {},L) (I:B->B)`;
                 `zsqrtd_ring(--(&2))`;
                 `lt_lift_of o (e:(B->B)->int^2^2)`; `g:B->B`;
                 `frobenius_element(subfield_generated L {},L) I
                    (ring_of_integers L) (Q:B->bool)`]
    LT_G4_HOM_CONJ_TRACE) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM];
    SIMP_TAC[]]);;

let LT_G4_IOTA_R24 = prove
 (`ring_homomorphism(zsqrtd_ring(--(&2)),
     subring_generated complex_ring
       {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}) lt_iota`,
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))` THEN
  SUBGOAL_THEN `(z:complex) pow 12 = --Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[GSYM CEXP_N; GSYM CEXP_II_PI] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier(subring_generated complex_ring {z}) /\
           y IN ring_carrier(subring_generated complex_ring {z})
           ==> x + y IN ring_carrier(subring_generated complex_ring {z})) /\
    (!x y. x IN ring_carrier(subring_generated complex_ring {z}) /\
           y IN ring_carrier(subring_generated complex_ring {z})
           ==> x * y IN ring_carrier(subring_generated complex_ring {z})) /\
    (!x. x IN ring_carrier(subring_generated complex_ring {z})
         ==> --x IN ring_carrier(subring_generated complex_ring {z})) /\
    (!n. Cx(real_of_int n) IN
         ring_carrier(subring_generated complex_ring {z})) /\
    (!n. z pow n IN ring_carrier(subring_generated complex_ring {z}))`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`subring_generated complex_ring {z:complex}`;
                     `x:complex`; `y:complex`] RING_ADD) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
      MP_TAC(ISPECL [`subring_generated complex_ring {z:complex}`;
                     `x:complex`; `y:complex`] RING_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
      MP_TAC(ISPECL [`subring_generated complex_ring {z:complex}`;
                     `x:complex`] RING_NEG) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
      MP_TAC(ISPECL [`subring_generated complex_ring {z:complex}`; `n:int`]
        RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; COMPLEX_RING_OF_INT];
      MP_TAC(ISPECL [`subring_generated complex_ring {z:complex}`;
                     `z:complex`; `n:num`] RING_POW) THEN
      REWRITE_TAC[RING_POW_SUBRING_GENERATED; COMPLEX_RING_POW] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_SING; NOT_IN_EMPTY; SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(sqrt(&2)) * ii IN ring_carrier(subring_generated complex_ring {z})`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `Cx(sqrt(&2)) pow 2 = Cx(&2)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CX_POW] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC SQRT_POW_2 THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(COMPLEX_RING
     `Cx(sqrt(&2)) pow 2 = Cx(&2) /\ ii pow 2 = --Cx(&1) /\
      (z:complex) pow 12 = --Cx(&1)
      ==> Cx(sqrt(&2)) * ii = z pow 3 + z pow 9 \/
          Cx(sqrt(&2)) * ii = --(z pow 3 + z pow 9)`) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_II_2] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED;
              COMPLEX_RING_CLAUSES; LT_IOTA_HOMOMORPHISM] THEN
  REWRITE_TAC[ZSQRTD_RING; lt_iota; FORALL_PAIR_THM; SUBSET; FORALL_IN_IMAGE;
              IN_UNIV] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG] THEN REPEAT GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let LT_G4_Q8_TRACE = prove
 (`!y:int^2^2.
     y IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
     ring_matrix_det (integer_mod_ring 3) y = (&1:int)
     ==> y = ring_mat2 (&1) (&0) (&0) (&1) \/
         y = ring_mat2 (&2) (&0) (&0) (&2) \/
         ring_matrix_trace (integer_mod_ring 3) y = &0`,
  REWRITE_TAC[LT_P16_EXPLICIT; IMAGE_CLAUSES; RING_MATRIX_MAP_MAT2; lt_red;
              FST; SND] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IMP_CONJ] THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2;
           LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV);;

let LT_G4_Q8_LIFT = prove
 (`!y:int^2^2.
     y IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
     y IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
     ring_matrix_det (integer_mod_ring 3) y = (&1:int)
     ==> (ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of y) = (&2,&0) \/
          ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of y) =
          (--(&2),&0) \/
          ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of y) =
          (&0,&0)) /\
         ring_matrix_det (zsqrtd_ring(--(&2))) (lt_lift_of y) = (&1,&0)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group(integer_mod_ring 3),
                        general_linear_group(zsqrtd_ring(--(&2)))) lt_lift_of
                          /\
    (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
         ==> ring_matrix_map lt_red (lt_lift_of x) = x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[LT_LIFT_OF_HOMOMORPHISM; LT_LIFT_OF]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`lt_lift_of`; `y:int^2^2`] LT_SECTION_TRACE_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `y:int^2^2` LT_G4_Q8_TRACE) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`lt_lift_of`; `y:int^2^2`] LT_SECTION_DET) THEN
    ASM_SIMP_TAC[]]);;

let LT_G4_ROOT24_UV = prove
 (`!u v d t.
     (d = 1 \/ d = 2 \/ d = 3) /\
     satake_pow complex_ring d (u + v) (u * v) = t /\
     ring_pow complex_ring (u * v) d = Cx(&1) /\
     (t = Cx(&2) \/ t = --Cx(&2) \/ t = Cx(&0))
     ==> u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `u:complex`; `v:complex`; `d:num`]
    SATAKE_POW_ADD_POW) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `ring_pow complex_ring (u * v) d = Cx(&1)` THEN
  REWRITE_TAC[COMPLEX_RING_POW; COMPLEX_POW_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:complex) pow d pow 4 = Cx(&1) /\ v pow d pow 4 = Cx(&1)`
  MP_TAC THENL
   [MP_TAC(COMPLEX_RING
     `!x y t:complex. x * y = Cx(&1) /\ t = x + y /\
                      (t = Cx(&2) \/ t = --Cx(&2) \/ t = Cx(&0))
                      ==> x pow 4 = Cx(&1) /\ y pow 4 = Cx(&1)`) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `t:complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_POW] THEN
  SUBGOAL_THEN `!x:complex. x pow (d * 4) = Cx(&1) ==> x pow 24 = Cx(&1)`
   (fun th -> MESON_TAC[th]) THEN
  GEN_TAC THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o
    check (fun th -> is_disj(concl th) && is_eq(lhand(concl th)) &&
                     type_of(lhand(lhand(concl th))) = `:num`)) THEN
  CONV_TAC NUM_REDUCE_CONV THENL
   [SUBST1_TAC(ARITH_RULE `24 = 4 * 6`);
    SUBST1_TAC(ARITH_RULE `24 = 8 * 3`);
    SUBST1_TAC(ARITH_RULE `24 = 12 * 2`)] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN SIMP_TAC[COMPLEX_POW_ONE]);;

let LT_G4_ROOT24 = prove
 (`!a b d t.
     (d = 1 \/ d = 2 \/ d = 3) /\
     satake_pow complex_ring d a b = t /\
     ring_pow complex_ring b d = Cx(&1) /\
     (t = Cx(&2) \/ t = --Cx(&2) \/ t = Cx(&0))
     ==> ?u v. u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1) /\
               a = u + v /\ b = u * v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `?u v. (a:complex) = u + v /\ (b:complex) = u * v`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `s = csqrt((a:complex) pow 2 - Cx(&4) * b)` THEN
    SUBGOAL_THEN `(s:complex) pow 2 = a pow 2 - Cx(&4) * b` MP_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[CSQRT]; ALL_TAC] THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`(a + s) / Cx(&2)`; `(a - s) / Cx(&2)`] THEN
    UNDISCH_TAC `(s:complex) pow 2 = a pow 2 - Cx(&4) * b` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:complex`; `v:complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LT_G4_ROOT24_UV THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `t:complex`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `a:complex = u + v`;
                              ASSUME `b:complex = u * v`]) THEN
  ASM_REWRITE_TAC[]);;

let LT_G4_REL_DEG3_IN = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) f.
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     f IN group_carrier(galois_group(subfield_generated L {},L) I)
     ==> (lt_rel_deg (galois_group(subfield_generated L {},L) I)
            (lt_quat_h L e) f = 1 \/
          lt_rel_deg (galois_group(subfield_generated L {},L) I)
            (lt_quat_h L e) f = 2 \/
          lt_rel_deg (galois_group(subfield_generated L {},L) I)
            (lt_quat_h L e) f = 3) /\
         group_pow (galois_group(subfield_generated L {},L) I) f
           (lt_rel_deg (galois_group(subfield_generated L {},L) I)
              (lt_quat_h L e) f) IN lt_quat_h L e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?k. 0 < k /\ k <= 3 /\
        group_pow (galois_group(subfield_generated L {},L) I) f k IN
        lt_quat_h L (e:(B->B)->int^2^2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(e:(B->B)->int^2^2) f IN
      group_carrier(general_linear_group(integer_mod_ring 3))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_det (integer_mod_ring 3) ((e:(B->B)->int^2^2) f) = &1 \/
      ring_matrix_det (integer_mod_ring 3) ((e:(B->B)->int^2^2) f) = &2`
    MP_TAC THENL
     [UNDISCH_TAC
       `(e:(B->B)->int^2^2) f IN
        group_carrier(general_linear_group(integer_mod_ring 3))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; LT_Z3_UNIT_CASES];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    REWRITE_TAC[lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_POW] THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
    STRIP_TAC THENL
     [EXISTS_TAC `3` THEN CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC(SPEC `(e:(B->B)->int^2^2) f` LT_G7_SL2F3B) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `group_pow (general_linear_group(integer_mod_ring 3))
        ((e:(B->B)->int^2^2) f) 3` LT_G7_Q8) THEN
      ASM_SIMP_TAC[GROUP_POW] THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:(int#int)^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `M:(int#int)^2^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `2` THEN CONV_TAC NUM_REDUCE_CONV THEN
      MP_TAC(SPEC `(e:(B->B)->int^2^2) f` LT_G4_DET2_POW8) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `group_pow (general_linear_group(integer_mod_ring 3))
        ((e:(B->B)->int^2^2) f) 2` LT_G7_Q8) THEN
      ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:(int#int)^2^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `M:(int#int)^2^2` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated L {},L) (I:B->B)`;
    `lt_quat_h L (e:(B->B)->int^2^2)`; `f:B->B`] LT_REL_DEG) THEN
  ANTS_TAC THENL [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`lt_rel_deg (galois_group(subfield_generated L {},L) I)
              (lt_quat_h L (e:(B->B)->int^2^2)) f`,`d:num`) THEN
  GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)] THEN
    MP_TAC(CONJUNCT1 th) THEN
    MP_TAC(SPEC `k:num` (CONJUNCT2(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `k <= 3` THEN ARITH_TAC);;

let LT_G4_AP_ROOTS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
     ==> ?t. FINITE t /\
         !l Q. prime l /\ ~(l IN t) /\
               prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
               ramification_index (integer_ring,ring_of_integers L)
                 (ring_of_int L) Q = 1
               ==> ?u v. u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1) /\
                         a(lt_rat_prime L l) = u + v /\
                         b(lt_rat_prime L l) = u * v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`;
                 `lt_quat_h L (e:(B->B)->int^2^2)`; `N:B->bool`;
                 `a:(B->bool)->complex`; `b:(B->bool)->complex`]
    LT_G4_AGREE_D) THEN
  ASM_SIMP_TAC[LT_G4_QUAT_H_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:num->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `Q:B->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `Q:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:B ring`; `Q:B->bool`; `l:num`] LT_G4_FROB_IN) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`frobenius_element(subfield_generated L {},L) I
              (ring_of_integers L) (Q:B->bool)`,`f:B->B`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:B ring`; `e:(B->B)->int^2^2`; `f:B->B`]
    LT_G4_REL_DEG3_IN) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`lt_rel_deg (galois_group(subfield_generated L {},L) I)
              (lt_quat_h L (e:(B->B)->int^2^2)) f`,`d:num`) THEN
  GEN_TAC THEN
  ABBREV_TAC
   `g = group_pow (galois_group(subfield_generated L {},L) I)
          (f:B->B) d` THEN
  REWRITE_TAC[lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2) g IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `(e:(B->B)->int^2^2) g` LT_G4_Q8_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `M:(int#int)^2^2` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `ring_matrix_det (integer_mod_ring 3)
                     ((e:(B->B)->int^2^2) g) = ring_1(integer_mod_ring 3)`
                       THEN
      REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LT_G4_ROOT24 THEN
  MAP_EVERY EXISTS_TAC
   [`d:num`; `lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                (lt_lift_of((e:(B->B)->int^2^2) g)))`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; int_neg_th; CX_NEG;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

let LT_G4_ROOTS_R24 = prove
 (`!u v. u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1)
         ==> u + v IN ring_carrier(subring_generated complex_ring
                {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}) /\
             u * v IN ring_carrier(subring_generated complex_ring
                {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))` THEN
  SUBGOAL_THEN `ring_order complex_ring z = 24` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[LT_Z24_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain complex_ring` ASSUME_TAC THENL
   [SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:complex. x pow 24 = Cx(&1)
                ==> x IN ring_carrier(subring_generated complex_ring {z})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_IN_SUBRING_GENERATED THEN
    EXISTS_TAC `24` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_POW; COMPLEX_RING_CLAUSES; ARITH_EQ;
      IN_UNIV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`subring_generated complex_ring {z:complex}`;
                   `u:complex`; `v:complex`] RING_ADD);
    MP_TAC(ISPECL [`subring_generated complex_ring {z:complex}`;
                   `u:complex`; `v:complex`] RING_MUL)] THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES]);;

let LT_G4_Q8E_POW4 = prove
 (`!x:int^2^2.
     x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
     ring_matrix_det (integer_mod_ring 3) x = (&1:int) /\
     group_pow (general_linear_group(integer_mod_ring 3)) x 4 =
     ring_matrix_1 (integer_mod_ring 3)
     ==> x IN
     {ring_mat2 (&1:int) (&0) (&0) (&1),
     ring_mat2 (&2:int) (&0) (&0) (&2),
     ring_mat2 (&0:int) (&1) (&2) (&0), ring_mat2 (&0:int) (&2) (&1) (&0),
     ring_mat2 (&1:int) (&1) (&1) (&2), ring_mat2 (&1:int) (&2) (&2) (&2),
     ring_mat2 (&2:int) (&1) (&1) (&1), ring_mat2 (&2:int) (&2) (&2) (&1)}`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[LT_Z3_CARRIER_CASES; IMP_CONJ] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_MOD_RING;
              RING_MATRIX_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; RING_MAT2_EQ; ring_sub; INTEGER_MOD_RING;
              IN_INSERT; NOT_IN_EMPTY] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_G4_Q8E_POW4_ID = prove
 (`!x:int^2^2.
     x IN
     {ring_mat2 (&1:int) (&0) (&0) (&1),
     ring_mat2 (&2:int) (&0) (&0) (&2),
     ring_mat2 (&0:int) (&1) (&2) (&0), ring_mat2 (&0:int) (&2) (&1) (&0),
     ring_mat2 (&1:int) (&1) (&1) (&2), ring_mat2 (&1:int) (&2) (&2) (&2),
     ring_mat2 (&2:int) (&1) (&1) (&1), ring_mat2 (&2:int) (&2) (&2) (&1)}
     ==> group_pow (general_linear_group(integer_mod_ring 3)) x 4 =
         ring_matrix_1 (integer_mod_ring 3)`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC(ONCE_DEPTH_CONV LT_GROUP_POW_CONV) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2; INTEGER_MOD_RING;
              RING_MATRIX_MAT2] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  REWRITE_TAC[RING_MAT2_EQ; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_G4_QUAT_H_NORMAL = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e
     ==> !g h. g IN group_carrier
                  (galois_group(subfield_generated L {},L) I) /\
               h IN lt_quat_h L e
               ==> group_conjugation
                     (galois_group(subfield_generated L {},L) I) g h
                   IN lt_quat_h L e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_DET_KER_NORMAL_SUBGROUP) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LT_QUAT_H_ID) THEN
  ABBREV_TAC `G = galois_group(subfield_generated L {},L) (I:B->B)`
    THEN
  REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_conjugation G g h IN lt_det_ker L (e:(B->B)->int^2^2)`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lt_quat_h L (e:(B->B)->int^2^2) =
    {g | g IN group_carrier G /\
         e g IN
     {ring_mat2 (&1:int) (&0) (&0) (&1),
     ring_mat2 (&2:int) (&0) (&0) (&2),
     ring_mat2 (&0:int) (&1) (&2) (&0), ring_mat2 (&0:int) (&2) (&1) (&0),
     ring_mat2 (&1:int) (&1) (&1) (&2), ring_mat2 (&1:int) (&2) (&2) (&2),
     ring_mat2 (&2:int) (&1) (&1) (&1), ring_mat2 (&2:int) (&2) (&2) (&1)}}`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "G" THEN
    REWRITE_TAC[EXTENSION; lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER;
                IN_ELIM_THM; GSYM LT_G4_Q8_EXPLICIT; IN_IMAGE;
                INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  REWRITE_TAC[lt_det_ker; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LT_G4_Q8E_POW4 THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2) (group_conjugation G g h) =
    group_conjugation (general_linear_group(integer_mod_ring 3)) (e g) (e h)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2) g IN
    group_carrier(general_linear_group(integer_mod_ring 3)) /\
    (e:(B->B)->int^2^2) h IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION] THEN
  MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW (MATCH_MP
    GROUP_HOMOMORPHISM_CONJUGATION (ASSUME `(e:(B->B)->int^2^2) g IN
    group_carrier(general_linear_group(integer_mod_ring 3))`))) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[LT_G4_Q8E_POW4_ID] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION_EQ_ID; GROUP_ID]);;

let LT_G5_CONTRACT_PRIME = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) p v m.
     qbar_setting qb /\ field qb /\ number_field L /\
     ring_monomorphism(L,qb) j /\ prime p /\
     valuation_lies_over qb (v,m) p
     ==> prime_ideal (ring_of_integers L)
           {x | x IN ring_carrier(ring_of_integers L) /\ j x IN m} /\
         ring_of_num L p IN
           {x | x IN ring_carrier(ring_of_integers L) /\ j x IN m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `Q = {x | x IN ring_carrier(ring_of_integers L) /\ (j:B->C) x IN m}` THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers L,ring_of_integers qb) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN
    ASM_SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers L:B ring`; `ring_of_integers qb:C ring`;
      `j:B->C`; `m INTER ring_carrier(ring_of_integers (qb:C ring))`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `valuation_lies_over (qb:C ring) (v,m) p` THEN
      REWRITE_TAC[valuation_lies_over] THEN
      MESON_TAC[VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN EXPAND_TAC "Q" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN ASM_SMT_TAC[]];
    EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (L:B ring)`; `p:num`] RING_OF_NUM) THEN
      REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED];
      SUBGOAL_THEN `(j:B->C)(ring_of_num L p) = ring_of_num qb p`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM; ring_monomorphism];
        ALL_TAC] THEN
      UNDISCH_TAC `valuation_lies_over (qb:C ring) (v,m) p` THEN
      SIMP_TAC[valuation_lies_over; RING_OF_INT_OF_NUM]]]);;

let LT_G4_CLOSE = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) res (e:(B->B)->int^2^2) (N:B->bool) a b
    (r1:(C->C)->int^2^2) (ph:complex->int) S1.
     qbar_setting qb /\ field qb /\
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     ring_monomorphism(L,qb) j /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     (!f x. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            x IN ring_carrier L
            ==> j(res f x) = f(j x)) /\
     (?B. FINITE B /\ B SUBSET ring_carrier L /\
          !f g. f IN group_carrier
                  (galois_group(subfield_generated qb {},qb) I) /\
                g IN group_carrier
                  (galois_group(subfield_generated qb {},qb) I) /\
                (!x. x IN B ==> f(j x) = g(j x))
                ==> res f = res g) /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e))) /\
     ring_homomorphism
       (subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},
        integer_mod_ring 409) ph /\
     residual_galois_rep (subfield_generated qb {},qb) I
       (integer_mod_ring 409) r1 /\
     FINITE S1 /\
     (!p v m f.
        prime p /\ ~(p IN S1) /\ valuation_lies_over qb (v,m) p /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) p f
        ==> ring_matrix_trace (integer_mod_ring 409) (r1 f) =
            ph(a(lt_rat_prime L p)) /\
            ring_matrix_det (integer_mod_ring 409) (r1 f) =
            ph(b(lt_rat_prime L p)))
     ==> !s. s IN group_carrier
                 (galois_group(subfield_generated qb {},qb) I) /\
             res s IN lt_quat_h L e
             ==> ring_matrix_trace (integer_mod_ring 409) (r1 s) =
                 ring_matrix_trace (integer_mod_ring 409)
                   (ring_matrix_map (ph o lt_iota) (lt_lift_of(e(res s))))`,
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  POP_ASSUM(LABEL_TAC "s1") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep])
    THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(zsqrtd_ring(--(&2)),integer_mod_ring 409)
      ((ph:complex->int) o lt_iota)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}` THEN
    ASM_REWRITE_TAC[LT_G4_IOTA_R24];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 409))
     (ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
      (e:(B->B)->int^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `general_linear_group(zsqrtd_ring(--(&2))):((int#int)^2^2)group` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group`
        THEN
      ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qb:C ring`; `j:B->C`; `res:(C->C)->(B->B)`; `B:B->bool`;
    `integer_mod_ring 409`;
    `ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
     (e:(B->B)->int^2^2)`;
    `lt_quat_h L (e:(B->B)->int^2^2)`] LT_G4_RES_REP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[LT_G4_QUAT_H_SUBGROUP; LT_G4_QUAT_H_NORMAL;
                  ring_monomorphism];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`;
                 `lt_quat_h L (e:(B->B)->int^2^2)`; `N:B->bool`;
                 `a:(B->bool)->complex`; `b:(B->bool)->complex`]
    LT_G4_AGREE) THEN
  ASM_SIMP_TAC[LT_G4_QUAT_H_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `tA:num->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "agree"))) THEN
  MP_TAC(ISPEC `L:B ring` LT_G5_UNRAMIFIED_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:num->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1"))) THEN
  MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`] LT_G5_IMAGE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPEC `subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))`
    LT_G5_UNRAMIFIED_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:num->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t2"))) THEN
  MP_TAC(ISPECL
   [`qb:C ring`; `integer_mod_ring 409`; `r1:(C->C)->int^2^2`;
    `(ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
      (e:(B->B)->int^2^2)) o (res:(C->C)->(B->B))`;
    `IMAGE (j:B->C) B`;
    `{f | f IN group_carrier
            (galois_group(subfield_generated qb {},qb) I) /\
          (res:(C->C)->(B->B)) f IN lt_quat_h L (e:(B->B)->int^2^2)}`;
    `(S1 UNION tA UNION t1 UNION t2):num->bool`] LT_G4_QBAR_TRACE_FL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[GROUP_CONJUGATION];
      ALL_TAC] THEN
    REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:C->bool`; `m:C->bool`; `f:C->C`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (zsqrtd_ring(--(&2)))
        (lt_lift_of((e:(B->B)->int^2^2)((res:(C->C)->(B->B)) f)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `lt_lift_of((e:(B->B)->int^2^2)((res:(C->C)->(B->B)) f)) IN
        group_carrier(general_linear_group(zsqrtd_ring(--(&2))))`
      MP_TAC THENL
       [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_homomorphism]
          LT_LIFT_OF_HOMOMORPHISM)) THEN
        FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [group_homomorphism] o check (fun th -> is_comb(concl th) &&
            rator(concl th) = `group_homomorphism
             (galois_group(subfield_generated L {},L) I,
              general_linear_group(integer_mod_ring 3)):
             ((B->B)->int^2^2)->bool`)) THEN
        UNDISCH_TAC `group_homomorphism
          (galois_group(subfield_generated qb {},qb) I,
           galois_group(subfield_generated L {},L) I)
          (res:(C->C)->(B->B))` THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
          [group_homomorphism]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`; `res:(C->C)->(B->B)`;
                   `p:num`; `v:C->bool`; `m:C->bool`; `f:C->C`]
      LT_G5_RES_FROB_ALL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN REPEAT STRIP_TAC THEN
      FIRST [USE_THEN "t1" MATCH_MP_TAC; USE_THEN "t2" MATCH_MP_TAC] THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`; `p:num`; `v:C->bool`;
                   `m:C->bool`] LT_G5_CONTRACT_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "agree" (MP_TAC o SPECL
     [`p:num`;
      `{x | x IN ring_carrier(ring_of_integers L) /\ (j:B->C) x IN m}`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "t1" MATCH_MP_TAC THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        ASM_REWRITE_TAC[]];
      STRIP_TAC] THEN
    REMOVE_THEN "s1" (MP_TAC o SPECL [`p:num`; `v:C->bool`; `m:C->bool`;
                                    `f:C->C`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(res:(C->C)->(B->B)) f`)) THEN
    ASM_SIMP_TAC[o_THM; ISPEC `zsqrtd_ring(--(&2))` RING_MATRIX_TRACE_MAP;
                 ISPEC `zsqrtd_ring(--(&2))` RING_MATRIX_DET_MAP];
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN MESON_TAC[]]);;

let LT_G3_EPS = prove
 (`!M (eps:num->complex).
     ~(M = 0) /\ 3 divides M /\
     (!n. eps n = if coprime(n,M) then Cx(real_of_int(chi_neg_three n))
                  else Cx(&0))
     ==> (!n. eps(n + M) = eps n) /\
         (!n. eps n = Cx(&0) <=> ~coprime(n,M)) /\
         (!m n. eps(m * n) = eps m * eps n) /\
         (!S n. eps n IN ring_carrier(subring_generated complex_ring S)) /\
         (!p. prime p /\ ~(p divides M)
              ==> eps p = Cx(real_of_int(chi_neg_three p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. chi_neg_three(n + M) = chi_neg_three n` ASSUME_TAC THENL
   [UNDISCH_TAC `3 divides M` THEN REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    GEN_TAC THEN REWRITE_TAC[chi_neg_three] THEN
    SUBGOAL_THEN `(n + 3 * k) MOD 3 = n MOD 3` (fun th -> REWRITE_TAC[th])
      THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. coprime(n,M) ==> ~(chi_neg_three n = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(n MOD 3 = 0)` MP_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_MOD] THEN DISCH_TAC THEN
      SUBGOAL_THEN `3 divides 1` MP_TAC THENL
       [ASM_MESON_TAC[NUMBER_RULE
         `coprime(n:num,M) /\ d divides n /\ d divides M ==> d divides 1`];
        REWRITE_TAC[DIVIDES_ONE] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `n MOD 3 < 3` MP_TAC THENL
     [REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[chi_neg_three] THEN SPEC_TAC(`n MOD 3`,`r:num`) THEN
    GEN_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN SUBST1_TAC) o
      REWRITE_RULE[ARITH_RULE `r < 3 <=> r = 0 \/ r = 1 \/ r = 2`]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[NUMBER_RULE `coprime(n + M:num,M) <=> coprime(n,M)`] THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[COPRIME_LMUL] THEN
    MAP_EVERY ASM_CASES_TAC [`coprime(m:num,M)`; `coprime(n:num,M)`] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; CHI_NEG_THREE_MUL;
                    int_mul_th; CX_MUL];
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `S:complex->bool`]
      SUBRING_SUBRING_GENERATED) THEN
    REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[chi_neg_three] THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[int_of_num_th; int_neg_th; CX_NEG];
    ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;

let LT_G5_RES_SURJ = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) res.
     qbar_setting qb /\ field qb /\
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     ring_monomorphism(L,qb) j /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     (!f x. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            x IN ring_carrier L
            ==> j(res f x) = f(j x))
     ==> !s. s IN group_carrier
                (galois_group(subfield_generated L {},L) I)
             ==> ?f. f IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I)
                         /\
                     res f = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) (ring_carrier(subfield_generated L {})) =
    ring_carrier(subfield_generated qb {})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_SUBFIELD_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated qb {}) SUBSET
    IMAGE (j:B->C) (ring_carrier L)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
      [SYM th]) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`] LT_G5_IMAGE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L' = subfield_generated qb (IMAGE (j:B->C) (ring_carrier L))`
    THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated (qb:C ring) {},L') I`
  ASSUME_TAC THENL
   [EXPAND_TAC "L'" THEN
    MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(L',qb) (I:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN EXPAND_TAC "L'" THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (L':C ring) subfield_of qb` ASSUME_TAC THENL
   [EXPAND_TAC "L'" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j':C->B` o GEN_REWRITE_RULE I
    [ring_isomorphism]) THEN
  SUBGOAL_THEN `field(L':C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (L':C ring) {}) =
    ring_carrier(subfield_generated (qb:C ring) {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L':C ring`; `qb:C ring`; `I:C->C`]
      PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `I:C->C`;
                 `subfield_generated (L':C ring) {}`;
                 `subfield_generated (qb:C ring) {}`; `L':C ring`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[number_field];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier L' IN
    finite_galois_subfields(subfield_generated qb {},qb) (I:C->C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I] THEN
    SUBGOAL_THEN `subfield_generated qb (ring_carrier L') = (L':C ring)`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated (qb:C ring) {}`;
                 `qb:C ring`;
                 `ring_carrier L':C->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `subfield_generated qb (ring_carrier L') = (L':C ring)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(\y. if y IN ring_carrier L' then (j:B->C)(s((j':C->B) y)) else y) IN
    group_carrier(galois_group(subfield_generated qb {},L') I)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `galois_group(subfield_generated qb {},L') I =
      galois_group(subfield_generated L {},L') (j:B->C)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`I:B->B`; `j:B->C`; `j:B->C`; `j':C->B`;
                   `subfield_generated (L:B ring) {}`; `L:B ring`;
                   `L':C ring`]
      GALOIS_GROUP_TRANSPORT_ISOMORPHISMS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `s:B->B` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(REWRITE_RULE[SYM th2] th1))) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->C` (CONJUNCTS_THEN2 (LABEL_TAC "tau")
    ASSUME_TAC)) THEN
  EXISTS_TAC `f:C->C` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(res:(C->C)->(B->B)) f IN
    group_carrier(galois_group(subfield_generated L {},L) I)`
  MP_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I)
      (res:(C->C)->(B->B))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:C->C` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(s:B->B) IN
    group_carrier(galois_group(subfield_generated L {},L) I)` THEN
  REWRITE_TAC[IN_GALOIS_GROUP] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier L` THENL
   [ALL_TAC; ASM_SMT_TAC[permutes]] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [ring_monomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE]; ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  REMOVE_THEN "tau" (MP_TAC o C AP_THM `(j:B->C) x`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(j:B->C) x IN ring_carrier L'` (fun th -> REWRITE_TAC[th])
  THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(j':C->B)((j:B->C) x) = x` SUBST1_TAC THENL
   [ASM_SMT_TAC[ring_isomorphisms]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_SMT_TAC[]);;

let LT_G7_EXPL_TR0 = prove
 (`!(k:A ring) (f:int#int->A) (y:int^2^2).
     ring_homomorphism(zsqrtd_ring(--(&2)),k) f /\
     y IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
     y IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
     ring_matrix_det (integer_mod_ring 3) y = (&1:int) /\
     ring_matrix_trace (integer_mod_ring 3) y = (&0:int)
     ==> ring_matrix_trace k (ring_matrix_map f (lt_lift_of y)) = ring_0 k /\
         ring_matrix_det k (ring_matrix_map f (lt_lift_of y)) = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (zsqrtd_ring(--(&2))) (lt_lift_of y:(int#int)^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; ZSQRTD_RING; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lt_red(ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of y)) = &0`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `y:int^2^2` LT_LIFT_OF) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `ring_matrix_trace (integer_mod_ring 3):int^2^2->int` o
      CONJUNCT2) THEN
    REWRITE_TAC[LT_RED_TRACE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ISPEC `zsqrtd_ring(--(&2))` RING_MATRIX_TRACE_MAP;
               ISPEC `zsqrtd_ring(--(&2))` RING_MATRIX_DET_MAP] THEN
  MP_TAC(ISPEC `y:int^2^2` LT_G4_Q8_LIFT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `lt_red(ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of y)) = &0` THEN
  ASM_REWRITE_TAC[LT_RED_VALUES; INT_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; ZSQRTD_RING]);;

let LT_G7_Q8_PAIR = prove
 (`ring_matrix_mul (integer_mod_ring 3)
     (ring_mat2 (&0:int) (&1) (&2) (&0))
     (ring_mat2 (&1:int) (&1) (&1) (&2)) =
   ring_mat2 (&1:int) (&2) (&2) (&2) /\
   !y. y IN {ring_mat2 (&0:int) (&1) (&2) (&0),
             ring_mat2 (&1:int) (&1) (&1) (&2),
             ring_mat2 (&1:int) (&2) (&2) (&2)}
       ==> y IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
           y IN IMAGE (ring_matrix_map lt_red) lt_p16 /\
           ring_matrix_det (integer_mod_ring 3) y = (&1:int) /\
           ring_matrix_trace (integer_mod_ring 3) y = (&0:int)`,
  CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d <=> (b /\ c) /\ a /\ d`] THEN
  REWRITE_TAC[LT_G4_Q8_EXPLICIT] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; RING_MAT2_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MAT2] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2;
           LT_Z3_CARRIER_CASES] THEN
  REWRITE_TAC[LT_Z3_UNIT_CASES; ring_sub; INTEGER_MOD_RING] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let LT_G7_USE = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) res B (e:(B->B)->int^2^2)
    (r1:(C->C)->int^2^2) (ph:complex->int).
     qbar_setting qb /\ field qb /\
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     ring_monomorphism(L,qb) j /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     (!f x. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            x IN ring_carrier L
            ==> j(res f x) = f(j x)) /\
     FINITE B /\ B SUBSET ring_carrier L /\
     (!f g. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            g IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            (!x. x IN B ==> f(j x) = g(j x))
            ==> res f = res g) /\
     ring_homomorphism
       (subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},
        integer_mod_ring 409) ph /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       general_linear_group(integer_mod_ring 409)) r1 /\
     (!s. s IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
          res s IN lt_quat_h L e
          ==> ring_matrix_trace (integer_mod_ring 409) (r1 s) =
              ring_matrix_trace (integer_mod_ring 409)
                (ring_matrix_map (ph o lt_iota) (lt_lift_of(e(res s)))))
     ==> ?eps. (eps = ring_1(integer_mod_ring 409) \/
                eps = ring_neg (integer_mod_ring 409)
                        (ring_1(integer_mod_ring 409))) /\
               !s. s IN group_carrier
                          (galois_group(subfield_generated qb {},qb)
                           I)
                   ==> ring_matrix_trace (integer_mod_ring 409) (r1 s) =
                       ring_mul (integer_mod_ring 409)
                        (if ring_matrix_det (integer_mod_ring 3) (e(res s)) =
                            &1
                         then ring_1(integer_mod_ring 409) else eps)
                        (ring_matrix_trace (integer_mod_ring 409)
                          (ring_matrix_map (ph o lt_iota)
                            (lt_lift_of(e(res s)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 3)) (e:(B->B)->int^2^2) /\
    IMAGE e (group_carrier(galois_group(subfield_generated L {},L) I))
    = group_carrier(general_linear_group(integer_mod_ring 3))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eim")) THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(zsqrtd_ring(--(&2)),integer_mod_ring 409)
      ((ph:complex->int) o lt_iota)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}` THEN
    ASM_REWRITE_TAC[LT_G4_IOTA_R24];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated L {},L) I,
      general_linear_group(integer_mod_ring 409))
     (ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
      (e:(B->B)->int^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `general_linear_group(zsqrtd_ring(--(&2))):((int#int)^2^2)group` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group`
        THEN
      ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qb:C ring`; `j:B->C`; `res:(C->C)->(B->B)`; `B:B->bool`;
    `integer_mod_ring 409`;
    `ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
     (e:(B->B)->int^2^2)`;
    `lt_quat_h L (e:(B->B)->int^2^2)`] LT_G4_RES_REP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[LT_G4_QUAT_H_SUBGROUP; LT_G4_QUAT_H_NORMAL;
                  ring_monomorphism];
    STRIP_TAC THEN POP_ASSUM(LABEL_TAC "conj")] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
          (galois_group(subfield_generated qb {},qb) I)
        ==> (res:(C->C)->(B->B)) g IN
            group_carrier(galois_group(subfield_generated L {},L) I)`
  (LABEL_TAC "resin") THENL
   [UNDISCH_TAC
     `group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I)
      (res:(C->C)->(B->B))` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ?g. g IN group_carrier
                  (galois_group(subfield_generated qb {},qb) I) /\
                (e:(B->B)->int^2^2)((res:(C->C)->(B->B)) g) = y`
  (LABEL_TAC "surj") THENL
   [X_GEN_TAC `y:int^2^2` THEN
    USE_THEN "eim" (fun th -> REWRITE_TAC[SYM th; IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:B->B` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`L:B ring`; `qb:C ring`; `j:B->C`; `res:(C->C)->(B->B)`]
      LT_G5_RES_SURJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:B->B`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN group_carrier
          (galois_group(subfield_generated qb {},qb) I) /\
        ((e:(B->B)->int^2^2) o (res:(C->C)->(B->B))) k IN
        IMAGE (ring_matrix_map lt_red) lt_p16 /\
        ring_matrix_det (integer_mod_ring 3) ((e o res) k) = &1
        ==> k IN {f | f IN group_carrier
                    (galois_group(subfield_generated qb {},qb) I) /\
                  res f IN lt_quat_h L e}`
  (LABEL_TAC "kcrit") THENL
   [X_GEN_TAC `k:C->C` THEN
    REWRITE_TAC[o_THM; IN_ELIM_THM; lt_quat_h; lt_sylow_h; lt_det_ker;
                IN_INTER; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `M:(int#int)^2^2` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `M:(int#int)^2^2` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTEGER_MOD_RING] THEN
      CONV_TAC(NUM_REDUCE_CONV THENC INT_REDUCE_CONV) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC LT_G7_Q8_PAIR THEN REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN
  USE_THEN "surj" (MP_TAC o SPEC `ring_mat2 (&0:int) (&1) (&2) (&0)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:C->C` STRIP_ASSUME_TAC) THEN
  USE_THEN "surj" (MP_TAC o SPEC `ring_mat2 (&1:int) (&1) (&1) (&2)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:C->C` STRIP_ASSUME_TAC) THEN
  USE_THEN "surj" (MP_TAC o SPEC `ring_mat2 (&1:int) (&0) (&0) (&2)`) THEN
  ANTS_TAC THENL [REWRITE_TAC[LT_G7_W_INV]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated qb {},qb) I,
      general_linear_group(integer_mod_ring 3))
     ((e:(B->B)->int^2^2) o (res:(C->C)->(B->B)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated qb {},qb) I)
      (g1:C->C) g2
    IN group_carrier(galois_group(subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2)((res:(C->C)->(B->B))
      (group_mul (galois_group(subfield_generated qb {},qb) I)
        g1 g2)) = ring_mat2 (&1:int) (&2) (&2) (&2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated qb {},qb) I,
        general_linear_group(integer_mod_ring 3))
       ((e:(B->B)->int^2^2) o (res:(C->C)->(B->B)))` THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`g1:C->C`; `g2:C->C`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[o_THM; GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (integer_mod_ring 409)
     (ring_matrix_map ((ph:complex->int) o lt_iota)
       (lt_lift_of(ring_mat2 (&0:int) (&1) (&2) (&0))))
     (ring_matrix_map (ph o lt_iota)
       (lt_lift_of(ring_mat2 (&1:int) (&1) (&1) (&2)))) =
    ring_matrix_map (ph o lt_iota)
     (lt_lift_of(ring_mat2 (&1:int) (&2) (&2) (&2)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated qb {},qb) I,
        general_linear_group(integer_mod_ring 409))
       ((ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
         (e:(B->B)->int^2^2)) o (res:(C->C)->(B->B)))` THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`g1:C->C`; `g2:C->C`] o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[o_THM; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g1 IN {f | f IN group_carrier
               (galois_group(subfield_generated qb {},qb) I) /\
             (res:(C->C)->(B->B)) f IN lt_quat_h L (e:(B->B)->int^2^2)} /\
    g2 IN {f | f IN group_carrier
               (galois_group(subfield_generated qb {},qb) I) /\
             res f IN lt_quat_h L e}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "kcrit" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 409`;
    `galois_group(subfield_generated qb {},qb) I:(C->C)group`;
    `{f | f IN group_carrier
            (galois_group(subfield_generated qb {},qb) I) /\
          (res:(C->C)->(B->B)) f IN lt_quat_h L (e:(B->B)->int^2^2)}`;
    `(ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
      (e:(B->B)->int^2^2)) o (res:(C->C)->(B->B))`;
    `r1:(C->C)->int^2^2`;
    `(e:(B->B)->int^2^2) o (res:(C->C)->(B->B))`; `w0:C->C`]
    LT_G7_TWIST) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
      CONV_TAC(DEPTH_CONV PRIME_CONV);
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`g:C->C`; `h:C->C`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        REMOVE_THEN "conj" (MP_TAC o SPECL [`g:C->C`; `h:C->C`]) THEN
        ASM_REWRITE_TAC[group_conjugation]];
      MP_TAC(ISPECL
       [`integer_mod_ring 409`;
        `subgroup_generated
          (galois_group(subfield_generated qb {},qb) I)
          {f | f IN group_carrier
                 (galois_group(subfield_generated qb {},qb) I) /\
               (res:(C->C)->(B->B)) f IN lt_quat_h L (e:(B->B)->int^2^2)}`;
        `(ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
          (e:(B->B)->int^2^2)) o (res:(C->C)->(B->B))`;
        `g1:C->C`; `g2:C->C`] LT_G6_QUAT) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED; o_THM] THEN
      ASM_SIMP_TAC[LT_G7_EXPL_TR0] THEN
      REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_OF_NUM;
                  INTEGER_MOD_RING] THEN
      CONV_TAC(DEPTH_CONV PRIME_CONV THENC INT_REDUCE_CONV) THEN
      REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; o_THM] THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      USE_THEN "kcrit" ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[o_THM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `eps:int` THEN CONJ_TAC THENL
   [MATCH_MP_TAC LT_G7_SIGN THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING] THEN
    CONV_TAC(DEPTH_CONV PRIME_CONV);
    X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:C->C`) THEN ASM_REWRITE_TAC[o_THM]]);;

let LT_G8_TRACE_SQ = prove
 (`!(r:A ring) (x:A^2^2).
     ring_matrix r x
     ==> ring_matrix_trace r (ring_matrix_mul r x x) =
         ring_sub r (ring_pow r (ring_matrix_trace r x) 2)
                    (ring_mul r (ring_of_num r 2) (ring_matrix_det r x))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_TRACE_MAT2;
               RING_MATRIX_DET_MAT2; RING_MUL; RING_ADD] THEN
  RING_TAC);;

let LT_G8_DET_EQ = prove
 (`!(a:A ring) (G:H group) (r1:H->A^2^2) (r2:H->A^2^2) (c:H->A).
     field a /\ ~(ring_of_num a 2 = ring_0 a) /\
     group_homomorphism(G,general_linear_group a) r1 /\
     group_homomorphism(G,general_linear_group a) r2 /\
     (!g. g IN group_carrier G
          ==> c g IN ring_carrier a /\ ring_mul a (c g) (c g) = ring_1 a /\
              c(group_mul G g g) = ring_1 a /\
              ring_matrix_trace a (r1 g) =
              ring_mul a (c g) (ring_matrix_trace a (r2 g)))
     ==> !g. g IN group_carrier G
             ==> ring_matrix_det a (r1 g) = ring_matrix_det a (r2 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "cfac") THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m:A^2^2. ring_matrix_trace a m IN ring_carrier a`
  ASSUME_TAC THENL [REWRITE_TAC[ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:A^2^2. m IN group_carrier(general_linear_group a) ==> ring_matrix a m`
  ASSUME_TAC THENL [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (g:H) g IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:H->A^2^2.
      group_homomorphism(G,general_linear_group a) r
      ==> ring_matrix_trace a (r(group_mul G g g)) =
          ring_sub a (ring_pow a (ring_matrix_trace a (r g)) 2)
                     (ring_mul a (ring_of_num a 2) (ring_matrix_det a (r g)))`
  (LABEL_TAC "sq") THENL
   [GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC LT_G8_TRACE_SQ THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "sq" (MP_TAC o C MATCH_MP (ASSUME
    `group_homomorphism(G,general_linear_group a) (r1:H->A^2^2)`)) THEN
  USE_THEN "sq" (MP_TAC o C MATCH_MP (ASSUME
    `group_homomorphism(G,general_linear_group a) (r2:H->A^2^2)`)) THEN
  USE_THEN "cfac" (MP_TAC o C MATCH_MP (ASSUME `(g:H) IN group_carrier G`))
    THEN
  USE_THEN "cfac" (MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    C MATCH_MP (ASSUME `group_mul G (g:H) g IN group_carrier G`)) THEN
  USE_THEN "cfac" (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2
    (MATCH_MP th (ASSUME `(g:H) IN group_carrier G`))))]) THEN
  MP_TAC(ISPECL [`a:A ring`; `(r1:H->A^2^2) g`] RING_MATRIX_DET) THEN
  MP_TAC(ISPECL [`a:A ring`; `(r2:H->A^2^2) g`] RING_MATRIX_DET) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  UNDISCH_TAC `~(ring_of_num a 2 = ring_0 (a:A ring))` THEN
  SUBGOAL_THEN
   `ring_matrix_trace a ((r1:H->A^2^2) g) IN ring_carrier a /\
    ring_matrix_trace a ((r2:H->A^2^2) g) IN ring_carrier a /\
    ring_matrix_trace a ((r1:H->A^2^2) (group_mul G g g)) IN ring_carrier a /\
    ring_matrix_trace a ((r2:H->A^2^2) (group_mul G g g)) IN ring_carrier a`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`ring_matrix_trace a ((r1:H->A^2^2) g)`,`t1:A`) THEN
  SPEC_TAC(`ring_matrix_trace a ((r2:H->A^2^2) g)`,`t2:A`) THEN
  SPEC_TAC(`ring_matrix_trace a ((r1:H->A^2^2) (group_mul G g g))`,`u1:A`)
    THEN
  SPEC_TAC(`ring_matrix_trace a ((r2:H->A^2^2) (group_mul G g g))`,`u2:A`)
    THEN
  SPEC_TAC(`ring_matrix_det a ((r1:H->A^2^2) g)`,`d1:A`) THEN
  SPEC_TAC(`ring_matrix_det a ((r2:H->A^2^2) g)`,`d2:A`) THEN
  SPEC_TAC(`(c:H->A) g`,`x:A`) THEN
  W(fun (_,w) -> ACCEPT_TAC(INTEGRAL_DOMAIN_RULE w)));;

let LT_G8_CSQ = prove
 (`!(G:H group) (f:H->int^2^2) (eps:int).
     group_homomorphism(G,general_linear_group(integer_mod_ring 3)) f /\
     (eps = ring_1(integer_mod_ring 409) \/
      eps = ring_neg (integer_mod_ring 409) (ring_1(integer_mod_ring 409)))
     ==> !g. g IN group_carrier G
             ==> (if ring_matrix_det (integer_mod_ring 3) (f g) = &1
                  then ring_1(integer_mod_ring 409) else eps)
                 IN ring_carrier(integer_mod_ring 409) /\
                 ring_mul (integer_mod_ring 409)
                  (if ring_matrix_det (integer_mod_ring 3) (f g) = &1
                   then ring_1(integer_mod_ring 409) else eps)
                  (if ring_matrix_det (integer_mod_ring 3) (f g) = &1
                   then ring_1(integer_mod_ring 409) else eps) =
                 ring_1(integer_mod_ring 409) /\
                 (if ring_matrix_det (integer_mod_ring 3)
                       (f(group_mul G g g)) = &1
                  then ring_1(integer_mod_ring 409) else eps) =
                 ring_1(integer_mod_ring 409)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) ((f:H->int^2^2)(group_mul G g g)) =
    &1`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(f:H->int^2^2)(group_mul G g g) =
      group_mul (general_linear_group(integer_mod_ring 3)) (f g) (f g)`
    SUBST1_TAC THENL [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:H->int^2^2) g IN
      group_carrier(general_linear_group(integer_mod_ring 3))`
    MP_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; LT_Z3_UNIT_CASES] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MUL] THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_MUL_LID] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[RING_1; RING_MUL_LID; RING_NEG;
   RING_RULE
    `ring_mul (r:int ring) (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)) =
     ring_1 r`]);;

let LT_G8_RAT_PRIME_EQ = prove
 (`!(L:B ring) Q l q.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1 /\
     prime q /\ ring_of_num L q IN lt_rat_prime L l
     ==> q = l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`;
    `group_carrier(galois_group(subfield_generated L {},L) I):
     (B->B)->bool`;
    `Q:B->bool`; `l:num`] LT_G4_DEG1) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ANTS_TAC THENL
   [MATCH_MP_TAC LT_G5_FROB_IN_GALOIS THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM th])) THEN
  REWRITE_TAC[IN_ELIM_THM; I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_of_num (ring_of_integers (L:B ring)) n = ring_of_num L n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_of_num; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers L:B ring`; `Q:B->bool`; `l:num`]
    RING_OF_NUM_IN_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`ring_of_integers L:B ring`; `Q:B->bool`; `q:num`]
    RING_OF_NUM_IN_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let LT_G8_CHI3 = prove
 (`!(L:B ring) Q l (d:int).
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     prime l /\ ~(l = 3) /\
     prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1 /\
     d = ring_of_num (integer_mod_ring 3) l
     ==> lt_iota(lt_chi3_weight L (lt_rat_prime L l)) =
         (if d = &1 then Cx(&1) else --Cx(&1)) /\
         (d = &1 \/ d = &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `lt_rat_prime L l:B->bool`; `l:num`]
    LT_CHI3_WEIGHT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LT_RAT_PRIME] THEN ASM_MESON_TAC[LT_G8_RAT_PRIME_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `l MOD 3 = 1 \/ l MOD 3 = 2` MP_TAC THENL
   [MP_TAC(SPECL [`3`; `l:num`] DIVIDES_PRIME_PRIME) THEN
    CONV_TAC(DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC[DIVIDES_MOD] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_OF_NUM_REM; INT_OF_NUM_EQ;
    lt_iota; chi_neg_three; FST; SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG; COMPLEX_MUL_LZERO;
    COMPLEX_ADD_RID]);;

let LT_G8_PRIME_ALG =
  let LT_G8_LIFT_ROOTS = prove
   (`!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
         ==> ?w1 w2. w1 pow 24 = Cx(&1) /\ w2 pow 24 = Cx(&1) /\
                     lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
                              (lt_lift_of x)) = w1 + w2 /\
                     lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
                              (lt_lift_of x)) = w1 * w2`,
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!a b. (?d. (d = 1 \/ d = 2 \/ d = 3) /\
                 ring_pow complex_ring b d = Cx(&1) /\
                 (satake_pow complex_ring d a b = Cx(&2) \/
                  satake_pow complex_ring d a b = --Cx(&2) \/
                  satake_pow complex_ring d a b = Cx(&0)))
            ==> ?u v. u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1) /\
                      a = u + v /\ b = u * v`
    MATCH_MP_TAC THENL [SMT_TAC[LT_G4_ROOT24]; ALL_TAC] THEN
    SUBGOAL_THEN
     `((x:int^2^2) = ring_mat2 (&1) (&0) (&0) (&1) \/
       (x:int^2^2) = ring_mat2 (&2) (&0) (&0) (&2))
      ==> ring_matrix_det (integer_mod_ring 3) (x:int^2^2) = &1`
    ASSUME_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; LT_Z3_CARRIER_CASES]
       THEN
      REWRITE_TAC[ring_sub; INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`lt_lift_of`; `x:int^2^2`] LT_SECTION_TRACE_EXPLICIT) THEN
    MP_TAC(ISPECL [`lt_lift_of`; `x:int^2^2`] LT_SECTION_DET) THEN
    ASM_SIMP_TAC[LT_LIFT_OF_HOMOMORPHISM; LT_LIFT_OF] THEN
    SUBGOAL_THEN
     `ring_matrix_det (integer_mod_ring 3) (x:int^2^2) = &1 \/
      ring_matrix_det (integer_mod_ring 3) (x:int^2^2) = &2`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:int^2^2) IN
        group_carrier(general_linear_group(integer_mod_ring 3))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; LT_Z3_UNIT_CASES];
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
      SUBGOAL_THEN
       `~((x:int^2^2) = ring_mat2 (&1) (&0) (&0) (&1)) /\
        ~((x:int^2^2) = ring_mat2 (&2) (&0) (&0) (&2))`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[INT_ARITH `~(&1:int = &2)`]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT COND_CASES_TAC THEN
    FIRST (map (fun n -> EXISTS_TAC n THEN
      REWRITE_TAC[ARITH_EQ; LT_G8_SATAKE_23; satake_pow; lt_iota; FST; SND;
        int_of_num_th; int_neg_th; CX_NEG; COMPLEX_RING_CLAUSES;
        COMPLEX_RING_OF_NUM; COMPLEX_RING_SUB; COMPLEX_RING_POW] THEN
      MP_TAC(prove(`Cx(sqrt(&2)) pow 2 = Cx(&2) /\ ii pow 2 = --Cx(&1)`,
        REWRITE_TAC[GSYM CX_POW; COMPLEX_POW_II_2] THEN
        SIMP_TAC[SQRT_POW_2; REAL_POS])) THEN
      CONV_TAC COMPLEX_RING) [`1`; `2`; `3`])) in
  let LT_G8_MATCH = prove
   (`!(ph:complex->int) u v w1 w2 cc.
       ring_homomorphism
        (subring_generated complex_ring
           {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},
         integer_mod_ring 409) ph /\
       ph(cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))) = &7 /\
       u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1) /\
       w1 pow 24 = Cx(&1) /\ w2 pow 24 = Cx(&1) /\
       (cc = Cx(&1) \/ cc = --Cx(&1)) /\
       ph(u + v) = ring_mul (integer_mod_ring 409) (ph cc) (ph(w1 + w2)) /\
       ph(u * v) = ph(w1 * w2)
       ==> cc * (u + v) = w1 + w2 /\ u * v = w1 * w2`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(u + v) IN ring_carrier(subring_generated complex_ring
           {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}) /\
      (w1 + w2) IN ring_carrier(subring_generated complex_ring
           {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))})`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LT_G4_ROOTS_R24]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ph:complex->int)(w1 + w2) IN ring_carrier(integer_mod_ring 409) /\
      ph(Cx(&1)) = ring_1(integer_mod_ring 409) /\
      ph(--(u + v)) = ring_neg (integer_mod_ring 409) (ph(u + v)) /\
      ph(--Cx(&1)) =
      ring_neg (integer_mod_ring 409) (ring_1(integer_mod_ring 409))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(REWRITE_RULE
        [SUBRING_GENERATED; COMPLEX_RING_CLAUSES] (MATCH_MP
          RING_HOMOMORPHISM_1
         th))]) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_1;
        RING_HOMOMORPHISM_IN_CARRIER; SUBRING_GENERATED; COMPLEX_RING_CLAUSES;
        RING_1];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC LT_G2_INJ THEN EXISTS_TAC `ph:complex->int` THEN
      ASM_REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_MUL_LID]] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC[COMPLEX_MUL_LID] THEN MATCH_MP_TAC LT_G2_ROOTS THEN
      EXISTS_TAC `ph:complex->int` THEN ASM_SIMP_TAC[RING_MUL_LID];
      REWRITE_TAC[COMPLEX_RING `--Cx(&1) * (u + v) = (--u) + (--v)`] THEN
      MATCH_MP_TAC LT_G2_ROOTS THEN EXISTS_TAC `ph:complex->int` THEN
      ASM_REWRITE_TAC[COMPLEX_POW_NEG; ARITH_EVEN; ARITH_RULE `EVEN 24`] THEN
      REWRITE_TAC[COMPLEX_RING `(--(u:complex)) + (--v) = --(u + v)`;
                  COMPLEX_RING `(--(u:complex)) * (--v) = u * v`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_RULE
       `ring_neg (r:int ring) (ring_mul r (ring_neg r (ring_1 r)) x) =
        ring_mul r (ring_1 r) x`]]) in
  prove
   (`!(ph:complex->int) x u v cc.
       ring_homomorphism
        (subring_generated complex_ring
           {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},
         integer_mod_ring 409) ph /\
       ph(cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))) = &7 /\
       x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
       u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1) /\
       (cc = Cx(&1) \/ cc = --Cx(&1)) /\
       ph(u + v) =
       ring_mul (integer_mod_ring 409) (ph cc)
        (ph(lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of x))))
          /\
       ph(u * v) =
       ph(lt_iota(ring_matrix_det (zsqrtd_ring(--(&2))) (lt_lift_of x)))
       ==> cc * (u + v) =
           lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of x)) /\
           u * v =
           lt_iota(ring_matrix_det (zsqrtd_ring(--(&2))) (lt_lift_of x))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LT_G8_LIFT_ROOTS) THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:complex` (X_CHOOSE_THEN `w2:complex`
      STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LT_G8_MATCH THEN
    EXISTS_TAC `ph:complex->int` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
     `lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2))) (lt_lift_of x)) =
      w1 + w2`; ASSUME
     `lt_iota(ring_matrix_det (zsqrtd_ring(--(&2))) (lt_lift_of x)) =
      w1 * w2`]) THEN
    ASM_REWRITE_TAC[]);;

let LT_G9_T0 = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
     ==> ?t0. FINITE t0 /\
              !p. prime p /\ ~(p IN t0)
                  ==> a(lt_rat_prime L p) IN
                      ring_carrier(subring_generated complex_ring
                        {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_G5_UNRAMIFIED_COFINITE o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:num->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_G4_AP_ROOTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:num->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t1 UNION t2:num->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
    CONJUNCT2) THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
      (Q:B->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `Q:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[LT_G4_ROOTS_R24]);;

let LT_G9_PRIME = prove
 (`!(L:B ring) (qb:C ring) (j:B->C) res (e:(B->B)->int^2^2) a b
    (r1:(C->C)->int^2^2) (ph:complex->int) eps l Q v m g w1 w2.
     number_field L /\ galois_extension(subfield_generated L {},L) I
       /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     ring_monomorphism(L,qb) j /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     (!f x. f IN group_carrier
              (galois_group(subfield_generated qb {},qb) I) /\
            x IN ring_carrier L
            ==> j(res f x) = f(j x)) /\
     ring_homomorphism
       (subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},
        integer_mod_ring 409) ph /\
     ph(cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))) = &7 /\
     (eps = ring_1(integer_mod_ring 409) \/
      eps = ring_neg (integer_mod_ring 409) (ring_1(integer_mod_ring 409))) /\
     (!s. s IN group_carrier
            (galois_group(subfield_generated qb {},qb) I)
          ==> ring_matrix_trace (integer_mod_ring 409) (r1 s) =
              ring_mul (integer_mod_ring 409)
               (if ring_matrix_det (integer_mod_ring 3) (e(res s)) = &1
                then ring_1(integer_mod_ring 409) else eps)
               (ring_matrix_trace (integer_mod_ring 409)
                 (ring_matrix_map (ph o lt_iota) (lt_lift_of(e(res s))))) /\
              ring_matrix_det (integer_mod_ring 409) (r1 s) =
              ring_matrix_det (integer_mod_ring 409)
                (ring_matrix_map (ph o lt_iota) (lt_lift_of(e(res s))))) /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1 /\
     is_frobenius_at (subfield_generated qb {},qb) I (v,m) l g /\
     (!x. x IN ring_carrier L
          ==> g(j x) =
              j(frobenius_element(subfield_generated L {},L) I
                  (ring_of_integers L) Q x)) /\
     w1 pow 24 = Cx(&1) /\ w2 pow 24 = Cx(&1) /\
     a(lt_rat_prime L l) = w1 + w2 /\ b(lt_rat_prime L l) = w1 * w2 /\
     ring_matrix_trace (integer_mod_ring 409) (r1 g) =
     ph(a(lt_rat_prime L l)) /\
     ring_matrix_det (integer_mod_ring 409) (r1 g) = ph(b(lt_rat_prime L l))
     ==> lt_lift_of(e(frobenius_element(subfield_generated L {},L) I
                        (ring_of_integers L) Q)) IN lt_lift_closure /\
         ring_matrix_map lt_red
           (lt_lift_of(e(frobenius_element(subfield_generated L {},L)
                           I (ring_of_integers L) Q))) =
         e(frobenius_element(subfield_generated L {},L) I
             (ring_of_integers L) Q) /\
         (if ring_matrix_det (integer_mod_ring 3)
               (e(frobenius_element(subfield_generated L {},L) I
                    (ring_of_integers L) Q)) = &1
          then Cx(&1)
          else if eps = ring_1(integer_mod_ring 409) then Cx(&1)
          else --Cx(&1)) * a(lt_rat_prime L l) =
         lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2)))
           (lt_lift_of(e(frobenius_element(subfield_generated L {},L)
                           I (ring_of_integers L) Q)))) /\
         b(lt_rat_prime L l) =
         lt_iota(ring_matrix_det (zsqrtd_ring(--(&2)))
           (lt_lift_of(e(frobenius_element(subfield_generated L {},L)
                           I (ring_of_integers L) Q))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `frobenius_element(subfield_generated (L:B ring) {},L) I
      (ring_of_integers L) Q IN
    group_carrier(galois_group(subfield_generated L {},L) I)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LT_G5_FROB_IN_GALOIS THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->C) IN
    group_carrier(galois_group(subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated qb {},qb) I (v,m) l
        (g:C->C)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `res (g:C->C) =
    frobenius_element(subfield_generated (L:B ring) {},L) I
      (ring_of_integers L) Q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LT_G5_RESTRICT_FROB THEN
    MAP_EVERY EXISTS_TAC [`qb:C ring`; `j:B->C`; `l:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2)(frobenius_element(subfield_generated (L:B ring)
     {},L)
      I (ring_of_integers L) Q) IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated (L:B ring) {},L) I,
        general_linear_group(integer_mod_ring 3)) (e:(B->B)->int^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_LIFT_OF) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(zsqrtd_ring(--(&2)),integer_mod_ring 409)
      ((ph:complex->int) o lt_iota)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}` THEN
    ASM_REWRITE_TAC[LT_G4_IOTA_R24];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. ring_matrix (zsqrtd_ring(--(&2))) (lt_lift_of y:(int#int)^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; ZSQRTD_RING; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ph:complex->int)(Cx(&1)) = ring_1(integer_mod_ring 409) /\
    ph(--Cx(&1)) =
    ring_neg (integer_mod_ring 409) (ring_1(integer_mod_ring 409))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(REWRITE_RULE
      [SUBRING_GENERATED; COMPLEX_RING_CLAUSES] (MATCH_MP RING_HOMOMORPHISM_1
       th))]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_1;
      RING_HOMOMORPHISM_IN_CARRIER; SUBRING_GENERATED; COMPLEX_RING_CLAUSES;
      RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:C->C`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ISPEC `zsqrtd_ring(--(&2))` RING_MATRIX_TRACE_MAP;
               ISPEC `zsqrtd_ring(--(&2))` RING_MATRIX_DET_MAP; o_THM] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC LT_G8_PRIME_ALG THEN EXISTS_TAC `ph:complex->int` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `ring_matrix_det (integer_mod_ring 3)
     ((e:(B->B)->int^2^2)(frobenius_element(subfield_generated (L:B ring)
       {},L)
        I (ring_of_integers L) Q)) = &1` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `eps = ring_1(integer_mod_ring 409)` THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let LT_G9_DET = prove
 (`!(L:B ring) (qb:C ring) res (e:(B->B)->int^2^2) (r1:(C->C)->int^2^2)
    (ph:complex->int) eps.
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       galois_group(subfield_generated L {},L) I) res /\
     ring_homomorphism
       (subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},
        integer_mod_ring 409) ph /\
     group_homomorphism
      (galois_group(subfield_generated qb {},qb) I,
       general_linear_group(integer_mod_ring 409)) r1 /\
     (eps = ring_1(integer_mod_ring 409) \/
      eps = ring_neg (integer_mod_ring 409) (ring_1(integer_mod_ring 409))) /\
     (!s. s IN group_carrier
            (galois_group(subfield_generated qb {},qb) I)
          ==> ring_matrix_trace (integer_mod_ring 409) (r1 s) =
              ring_mul (integer_mod_ring 409)
               (if ring_matrix_det (integer_mod_ring 3) (e(res s)) = &1
                then ring_1(integer_mod_ring 409) else eps)
               (ring_matrix_trace (integer_mod_ring 409)
                 (ring_matrix_map (ph o lt_iota) (lt_lift_of(e(res s))))))
     ==> !s. s IN group_carrier
               (galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_det (integer_mod_ring 409) (r1 s) =
                 ring_matrix_det (integer_mod_ring 409)
                   (ring_matrix_map (ph o lt_iota) (lt_lift_of(e(res s))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(zsqrtd_ring(--(&2)),integer_mod_ring 409)
      ((ph:complex->int) o lt_iota)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}` THEN
    ASM_REWRITE_TAC[LT_G4_IOTA_R24];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (qb:C ring) {},qb) I,
      general_linear_group(integer_mod_ring 409))
     ((ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
      (e:(B->B)->int^2^2)) o (res:(C->C)->(B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `galois_group(subfield_generated (L:B ring) {},L) I`
      THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `general_linear_group(zsqrtd_ring(--(&2))):((int#int)^2^2)group` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group`
        THEN
      ASM_REWRITE_TAC[LT_LIFT_OF_HOMOMORPHISM];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring 409`;
    `galois_group(subfield_generated (qb:C ring) {},qb) I`;
    `r1:(C->C)->int^2^2`;
    `(ring_matrix_map ((ph:complex->int) o lt_iota) o lt_lift_of o
      (e:(B->B)->int^2^2)) o (res:(C->C)->(B->B))`;
    `\s:C->C. if ring_matrix_det (integer_mod_ring 3)
                   ((e:(B->B)->int^2^2)(res s)) = &1
              then ring_1(integer_mod_ring 409) else eps`]
   LT_G8_DET_EQ) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field(integer_mod_ring 409) /\
    ~(ring_of_num (integer_mod_ring 409) 2 = ring_0(integer_mod_ring 409))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_OF_NUM;
                INTEGER_MOD_RING] THEN
    CONV_TAC(DEPTH_CONV PRIME_CONV THENC INT_REDUCE_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated (qb:C ring) {},qb) I`;
    `(e:(B->B)->int^2^2) o (res:(C->C)->(B->B))`; `eps:int`] LT_G8_CSQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `galois_group(subfield_generated (L:B ring) {},L) I`
      THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `s:C->C`) THEN ASM_SIMP_TAC[o_THM]);;
