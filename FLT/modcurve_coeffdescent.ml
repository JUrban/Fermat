(* -------------------------------------------------------------------------- *)
(* Descent of Laurent series coefficients along a base change of the         *)
(* rational Laurent series field: a rational Laurent series whose            *)
(* coefficient image lies in the base change of a subfield f0 lies in f0.    *)
(* Main statement:                                                           *)
(* MEM_OF_COEFF_EMB_MEM_LAURENT_BASE_CHANGE.                                 *)
(* General lemmas: RING_INDEPENDENT_EXTEND_FINITE (extend an independent      *)
(* family by a finite set to an independent family spanning it),              *)
(* LAURENT_SPAN_REP_OVER_INDEPENDENT (span elements over a given independent  *)
(* family), LAURENT_BASE_CHANGE_SPAN_COEFF_DESCENT (coefficients of a span    *)
(* element over an independent family lie in f0).                             *)
(* -------------------------------------------------------------------------- *)

needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/permutations.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Library/frag.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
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
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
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
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "FLT/modcurve_basechangefix.ml";;
needs "FLT/modcurve_basechangediv.ml";;

let modcurve_coeffdescent_saved_interface = !the_interface;;
prioritize_num();;

let RING_INDEPENDENT_EXTEND_FINITE = prove
 (`!(h:A->B) k l b s.
     field k /\ ring_homomorphism(k,l) h /\ ring_independent (k,l) h b /\
     FINITE s /\ s SUBSET ring_carrier l
     ==> ?c. b SUBSET c /\ c SUBSET b UNION s /\
             ring_independent (k,l) h c /\ s SUBSET ring_span (k,l) h c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `b:B->bool` THEN
    ASM_REWRITE_TAC[SUBSET_REFL; EMPTY_SUBSET; UNION_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
  ASM_CASES_TAC `(a:B) IN ring_span (k,l) (h:A->B) c` THENL
   [EXISTS_TAC `c:B->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(a:B) INSERT c` THEN
  SUBGOAL_THEN `~((a:B) IN c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_SPAN_SUPERSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INDEPENDENT_INSERT] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM SET_TAC[];
    MATCH_MP_TAC(SET_RULE `(a:B) IN u ==> a IN u`) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `(a:B) INSERT c`]
      RING_SPAN_SUPERSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN SET_TAC[];
    TRANS_TAC SUBSET_TRANS `ring_span (k,l) (h:A->B) c` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_MONO THEN SET_TAC[]]);;

let LAURENT_SPAN_REP_OVER_INDEPENDENT = prove
 (`!(l:B ring) (h:real->B) (f0:(((1->num)->real) # ((1->num)->real)->bool)
     ring) b t (c:(((1->num)->real) # ((1->num)->real)->bool)->B).
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     FINITE b /\ ring_independent (rational_field,l) h b /\
     FINITE t /\ t SUBSET ring_carrier f0 /\
     (!y. y IN t ==> c y IN ring_carrier l) /\
     IMAGE c t SUBSET ring_span (rational_field,l) h b
     ==> ?w. (!x. x IN b ==> w x IN ring_carrier f0) /\
             ring_sum (laurent_field l) t
              (\y. ring_mul (laurent_field l) (laurent_const l (c y))
                     (laurent_coeffmap (rational_field,l) h y)) =
             ring_sum (laurent_field l) b
              (\x. ring_mul (laurent_field l) (laurent_const l x)
                     (laurent_coeffmap (rational_field,l) h (w x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
SUBGOAL_THEN
   `!y. ?r. y IN t ==>
        (!x. x IN b ==> r x IN ring_carrier rational_field) /\
        (c:(((1->num)->real) # ((1->num)->real)->bool)->B) y = ring_sum l b
            (\x. ring_mul l ((h:real->B)(r x)) x)`
  MP_TAC THENL
   [X_GEN_TAC `y:(((1->num)->real) # ((1->num)->real)->bool)` THEN
       REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(c:(((1->num)->real) # ((1->num)->real)->bool)->B) y IN
        ring_span (rational_field,l) h b` MP_TAC
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SPAN_FINITE] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `r:(((1->num)->real) # ((1->num)->real)->bool)->B->real` THEN
      DISCH_TAC THEN
EXISTS_TAC
    `\x. ring_sum (laurent_field rational_field) t
           (\y. ring_mul (laurent_field rational_field)
                  (laurent_const rational_field ((r:(((1->num)->real) #
                      ((1->num)->real)->bool)->B->real) y x)) y)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LAURENT_SUBFIELD_RATIONAL_COMBINATION THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN `ring_homomorphism(laurent_field rational_field,laurent_field l)
     (laurent_coeffmap (rational_field,l) (h:real->B))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,laurent_field l) (laurent_const (l:B ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN t ==> (y:(((1->num)->real) # ((1->num)->real)->bool))
      IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y x. y IN t /\ x IN b ==>
     laurent_const rational_field ((r:(((1->num)->real) #
         ((1->num)->real)->bool)->B->real) y x) IN
     ring_carrier(laurent_field rational_field) /\
     (h:real->B)(r y x) IN ring_carrier l /\ x IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:(((1->num)->real) # ((1->num)->real)->bool)->B->real) y x
        IN ring_carrier rational_field`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD] THEN
    CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> can (term_match [] `ring_homomorphism(rational_field,l:B
          ring) h`) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN `!y. y IN t ==>
     laurent_coeffmap (rational_field,l) (h:real->B) y IN
     ring_carrier(laurent_field l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC]  THEN
TRANS_TAC EQ_TRANS
   `ring_sum (laurent_field l) t
     (\y. ring_sum (laurent_field l) b
       (\x. ring_mul (laurent_field l) (laurent_const l x)
          (ring_mul (laurent_field l) (laurent_const l ((h:real->B)
             ((r:(((1->num)->real)#((1->num)->real)->bool)->B->real) y x)))
             (laurent_coeffmap (rational_field,l) h y))))` THEN
CONJ_TAC THENL
 [(MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:(((1->num)->real) #
     ((1->num)->real)->bool)` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
SUBGOAL_THEN
     `laurent_const l ((c:(((1->num)->real)#((1->num)->real)->bool)->B) y) =
      ring_sum (laurent_field l) b
       (\x. ring_mul (laurent_field l) (laurent_const l x)
              (laurent_const l ((h:real->B) ((r:(((1->num)->real) #
                  ((1->num)->real)->bool)->B->real) y x))))` SUBST1_TAC THENL
 [(FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
        (ASSUME `(y:(((1->num)->real)#((1->num)->real)->bool)) IN t`))]) THEN
FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
ASM_SIMP_TAC[RING_MUL] THEN
TRY(ANTS_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC]) THEN
DISCH_THEN SUBST1_TAC THEN
MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_MUL th) o lhand o snd)) THEN
SUBGOAL_THEN `(h:real->B) ((r:(((1->num)->real) #
    ((1->num)->real)->bool)->B->real) y x) IN ring_carrier l /\ (x:B) IN
        ring_carrier l` (fun th -> REWRITE_TAC[th] THEN STRIP_ASSUME_TAC th)
            THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);
 (W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET])]);
 (W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL
       THEN CONJ_TAC) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_SUM th) o rand o rand o snd)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:(((1->num)->real) #
      ((1->num)->real)->bool)` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
     (MATCH_MP RING_HOMOMORPHISM_MUL th) o rand o snd)) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN ASM_SMT_TAC[])]);;

let LAURENT_BASE_CHANGE_SPAN_COEFF_DESCENT = prove
 (`!(l:B ring) (h:real->B) (f0:(((1->num)->real) # ((1->num)->real)->bool)
     ring) b (u:B->(((1->num)->real) # ((1->num)->real)->bool)).
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     FINITE b /\ ring_independent (rational_field,l) h b /\
     (!x. x IN b ==> u x IN ring_carrier(laurent_field rational_field)) /\
     ring_sum (laurent_field l) b
      (\x. ring_mul (laurent_field l) (laurent_const l x)
             (laurent_coeffmap (rational_field,l) h (u x))) IN
     ring_span (l,laurent_field l) (laurent_const l)
      (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))
     ==> !x. x IN b ==> u x IN ring_carrier f0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(laurent_field rational_field,laurent_field l)
     (laurent_coeffmap (rational_field,l) (h:real->B))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (f0:(((1->num)->real) # ((1->num)->real)->bool)
     ring) SUBSET ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real) # ((1->num)->real)->bool) ring`;
    `ring_sum (laurent_field l) b
      (\x. ring_mul (laurent_field l) (laurent_const l x)
        (laurent_coeffmap (rational_field,l) (h:real->B)
          ((u:B->(((1->num)->real) # ((1->num)->real)->bool)) x)))`]
    LAURENT_BASE_CHANGE_SPAN_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`t:(((1->num)->real) # ((1->num)->real)->bool)->bool`;
    `c:(((1->num)->real) # ((1->num)->real)->bool)->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `l:B ring`; `b:B->bool`;
    `IMAGE (c:(((1->num)->real) # ((1->num)->real)->bool)->B) t`]
    RING_INDEPENDENT_EXTEND_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FINITE_IMAGE] THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `FINITE(d:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `b UNION IMAGE (c:(((1->num)->real) # ((1->num)->real)->bool)->B) t` THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real) # ((1->num)->real)->bool) ring`; `d:B->bool`;
    `t:(((1->num)->real) # ((1->num)->real)->bool)->bool`;
    `c:(((1->num)->real) # ((1->num)->real)->bool)->B`]
    LAURENT_SPAN_REP_OVER_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->(((1->num)->real) # ((1->num)->real)->bool)`
    STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `v = \x:B. if x IN b then
     (u:B->(((1->num)->real) # ((1->num)->real)->bool)) x
     else ring_0 (laurent_field rational_field)` THEN
  SUBGOAL_THEN
   `(!x:B. x IN b ==>
           v x = (u:B->(((1->num)->real) # ((1->num)->real)->bool)) x) /\
    (!x:B. ~(x IN b) ==> v x = ring_0 (laurent_field rational_field)) /\
    (!x:B. v x IN ring_carrier (laurent_field rational_field))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN d ==> laurent_const l (x:B) IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_CONST; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (rational_field,l) (h:real->B) z IN
            ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `d:B->bool`;
    `\x:B. ring_sub (laurent_field rational_field) (v x)
             ((w:B->(((1->num)->real) # ((1->num)->real)->bool)) x)`]
    LAURENT_CONST_COEFFMAP_INDEPENDENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUB THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (laurent_field l) d
       (\x:B. ring_sub (laurent_field l)
         (ring_mul (laurent_field l) (laurent_const l x)
           (laurent_coeffmap (rational_field,l) (h:real->B) (v x)))
         (ring_mul (laurent_field l) (laurent_const l x)
           (laurent_coeffmap (rational_field,l) h
             ((w:B->(((1->num)->real) # ((1->num)->real)->bool)) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(w:B->(((1->num)->real) # ((1->num)->real)->bool)) x IN
        ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUB th) o rand o lhand o snd)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUB_LDISTRIB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SMT_TAC[SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_sum (laurent_field l) d
       (\x:B. ring_mul (laurent_field l) (laurent_const l x)
          (laurent_coeffmap (rational_field,l) (h:real->B) (v x))) =
      ring_sum (laurent_field l) d
       (\x:B. ring_mul (laurent_field l) (laurent_const l x)
          (laurent_coeffmap (rational_field,l) (h:real->B)
            ((w:B->(((1->num)->real) # ((1->num)->real)->bool)) x)))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum (laurent_field l) b
         (\x:B. ring_mul (laurent_field l) (laurent_const l x)
            (laurent_coeffmap (rational_field,l) (h:real->B) (v x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
         `ring_homomorphism(laurent_field rational_field,laurent_field l)
            (laurent_coeffmap (rational_field,l) (h:real->B))`)) THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum (laurent_field l) b
         (\x:B. ring_mul (laurent_field l) (laurent_const l x)
            (laurent_coeffmap (rational_field,l) (h:real->B)
              ((u:B->(((1->num)->real) # ((1->num)->real)->bool)) x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
  SUBGOAL_THEN `(x:B) IN d` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:B->(((1->num)->real) # ((1->num)->real)->bool)) x IN
    ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN ASM_MESON_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* Coefficient descent: for a field l, a ring homomorphism h from the         *)
(* rationals to l and a subfield f0 of the rational Laurent series field, a   *)
(* rational Laurent series x whose coefficient image lies in the base change  *)
(* of f0 along h lies in f0. Proof: write the image as a quotient a / s of    *)
(* span elements (LAURENT_BASE_CHANGE_SPAN_DIV), s over an independent basis, *)
(* and descend the coefficients (LAURENT_BASE_CHANGE_SPAN_COEFF_DESCENT).     *)
(* -------------------------------------------------------------------------- *)
let MEM_OF_COEFF_EMB_MEM_LAURENT_BASE_CHANGE = prove
 (`!(l:B ring) (h:real->B) (f0:(((1->num)->real) # ((1->num)->real)->bool)
     ring) x.
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     x IN ring_carrier(laurent_field rational_field) /\
     laurent_coeffmap (rational_field,l) h x IN
     ring_carrier(laurent_base_change (rational_field,l) h f0)
     ==> x IN ring_carrier f0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(laurent_field rational_field,laurent_field l)
     (laurent_coeffmap (rational_field,l) (h:real->B))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (f0:(((1->num)->real) # ((1->num)->real)->bool)
     ring) SUBSET ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real) # ((1->num)->real)->bool) ring`;
    `laurent_coeffmap (rational_field,l) (h:real->B)
      (x:(((1->num)->real) # ((1->num)->real)->bool))`]
    LAURENT_BASE_CHANGE_SPAN_DIV) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:(((1->num)->B) # ((1->num)->B)->bool)`;
                       `s:(((1->num)->B) # ((1->num)->B)->bool)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real) # ((1->num)->real)->bool) ring`;
    `s:(((1->num)->B) # ((1->num)->B)->bool)`]
    LAURENT_BASE_CHANGE_SPAN_BASIS_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B->bool`; `w:B->(((1->num)->real) # ((1->num)->real)->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN b ==> laurent_const l (e:B) IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LAURENT_CONST; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (rational_field,l) (h:real->B) z IN
            ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!e:B. e IN b ==> w e IN
    ring_carrier(laurent_field rational_field)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`;
    `f0:(((1->num)->real) # ((1->num)->real)->bool) ring`; `b:B->bool`;
    `\e:B. ring_mul (laurent_field rational_field)
       (x:(((1->num)->real) # ((1->num)->real)->bool))
       ((w:B->(((1->num)->real) # ((1->num)->real)->bool)) e)`]
    LAURENT_BASE_CHANGE_SPAN_COEFF_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum (laurent_field l) b
       (\e:B. ring_mul (laurent_field l) (laurent_const l e)
         (laurent_coeffmap (rational_field,l) (h:real->B)
           (ring_mul (laurent_field rational_field)
             (x:(((1->num)->real) # ((1->num)->real)->bool))
             ((w:B->(((1->num)->real) # ((1->num)->real)->bool)) e)))) =
      ring_mul (laurent_field l) (laurent_coeffmap (rational_field,l) h x)
        (s:(((1->num)->B) # ((1->num)->B)->bool))`
    (fun th -> REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]) THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      lhs(concl th) = `s:(((1->num)->B) # ((1->num)->B)->bool)`)) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_MUL th) o rand o lhand o snd)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!(L:C ring) a b c.
        ring_mul L a (ring_mul L b c) = ring_mul L b (ring_mul L a c)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?e:B. e IN b /\
    ~((w:B->(((1->num)->real) # ((1->num)->real)->bool)) e =
      ring_0(laurent_field rational_field))` STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`] THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(s:(((1->num)->B) # ((1->num)->B)->bool) =
                   ring_0(laurent_field l))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `e:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
     `ring_homomorphism(laurent_field rational_field,laurent_field l)
        (laurent_coeffmap (rational_field,l) (h:real->B))`)) THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_RZERO THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MATCH_MP LAURENT_FIELD FIELD_RATIONAL_FIELD)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `x = ring_mul (laurent_field rational_field)
          (ring_mul (laurent_field rational_field) x
            ((w:B->(((1->num)->real) # ((1->num)->real)->bool)) e))
          (ring_inv (laurent_field rational_field) (w e))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; FIELD_UNIT;
                 RING_MUL_RID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subfield_of] o
    check (can (term_match [] `(s:Z->bool) subfield_of (r:Z ring)`) o
      concl)) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBFIELD_INV]);;

the_interface := modcurve_coeffdescent_saved_interface;;
