(* ========================================================================= *)
(* Galois descent for the base change of a subfield of Laurent series        *)
(* over Q.  Let F0 be a subfield of Q((q)), G a finite group acting on F0    *)
(* by Q-automorphisms d g, F1 the subfield of F0 fixed by G, and dl a lift   *)
(* of the action to the base change laurent_base_change (rational_field,l)   *)
(* h F0 over a field l of characteristic zero, compatible with the           *)
(* coefficient map.  Then an element of the base change of F0 is fixed by    *)
(* every dl g iff it lies in the base change of F1.                          *)
(*                                                                           *)
(* The main statement:                                                       *)
(*   FORALL_ALG_EQUIV_LAURENT_BASE_CHANGE_APPLY_EQ_IFF_MEM_OF_FIXED_FIELD.   *)
(*                                                                           *)
(* The action d and its lift dl are group_homomorphisms into                 *)
(* galois_group(rational_field, subring_generated (laurent_field             *)
(* rational_field) (ring_carrier f0)) (laurent_const rational_field) and     *)
(* galois_group(l, laurent_base_change (rational_field,l) h f0)              *)
(* (laurent_const l); the coefficient map is laurent_coeffmap                *)
(* (rational_field,l) h; the fields F0, F1 are f0 (ring_carrier f0           *)
(* subfield_of laurent_field rational_field) and f1 (ring_carrier f1 SUBSET  *)
(* ring_carrier f0).                                                         *)
(* Proof: <= lifts fixedness through the span of the coefficient image;      *)
(* for => write x * b = a with a, b in that span, take the norm N of b       *)
(* over G, so that N and x * N are fixed span elements, and descend them     *)
(* through a Q-independent family of l.                                      *)
(* The other theorems are general lemmas; copies of lemmas of other files:   *)
(*   LAURENT_COEFF_SUM_FINITE (LAURENT_COEFF_RING_SUM of                     *)
(*   FLT/ectatemodeval.ml), LAURENT_COEFF_CONST_MUL_BOUNDED (a local         *)
(*   lemma of FLT/modcurve_jq.ml), RING_SUM_MUL_REGROUP_IMAGE,               *)
(*   LAURENT_BASE_CHANGE_SPAN_REP, LAURENT_CONST_RATIONAL_FIXED,             *)
(*   RING_SUM_MUL_SCALAR_CROSS, LAURENT_COEFFMAP_SPAN_RING_SUM_IN and        *)
(*   LAURENT_BASE_CHANGE_SPAN_MUL (local lemmas of                           *)
(*   FLT/modcurve_basechangeauto.ml).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 21 theorems of this file are kept.  *)

needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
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
needs "FLT/modcurve_basechangeauto.ml";;
needs "FLT/curvebcplaces.ml";;
type_invention_error := true;;

let modcurve_basechangefix_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* LAURENT_COEFF_SUM_FINITE: coefficients of a finite sum of Laurent         *)
(* series (copy of LAURENT_COEFF_RING_SUM of FLT/ectatemodeval.ml).          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_SUM_FINITE = prove
 (`!(k:A ring) i (f:B->((1->num)->A)#((1->num)->A)->bool) (s:B->bool).
     field k /\ FINITE s /\
     (!x. x IN s ==> f x IN ring_carrier(laurent_field k))
     ==> laurent_coeff k i (ring_sum (laurent_field k) s f) =
         ring_sum k s (\x. laurent_coeff k i (f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; LRF_COEFF_0; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN
  MP_TAC(ISPECL [`k:A ring`; `(f:B->((1->num)->A)#((1->num)->A)->bool) x`;
    `ring_sum (laurent_field k) s (f:B->((1->num)->A)#((1->num)->A)->bool)`;
    `i:int`] LAURENT_COEFF_ADD) THEN
  ASM_SIMP_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_COEFF_CONST_MUL_BOUNDED: coefficients of a constant multiple      *)
(* of a Laurent series bounded below (copy of a local lemma of               *)
(* FLT/modcurve_jq.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_CONST_MUL_BOUNDED = prove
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
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_COEFF_CONST_MUL_FIELD: coefficients of a constant multiple of a   *)
(* Laurent series.                                                           *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_CONST_MUL_FIELD = prove
 (`!(k:A ring) c (z:((1->num)->A)#((1->num)->A)->bool) i.
     field k /\ c IN ring_carrier k /\ z IN ring_carrier(laurent_field k)
     ==> laurent_coeff k i (ring_mul (laurent_field k) (laurent_const k c) z) =
         ring_mul k c (laurent_coeff k i z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MATCH_MP_TAC LAURENT_COEFF_CONST_MUL_BOUNDED THEN EXISTS_TAC `num_of_int(abs
      b)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  POP_ASSUM MP_TAC THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_CONST_COEFFMAP_INDEPENDENT: for a Q-independent family b of       *)
(* l, a sum of const x * coeffmap(u x) over b is 0 only if every u x = 0.    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_CONST_COEFFMAP_INDEPENDENT = prove
 (`!(l:B ring) (h:real->B) b (u:B->(((1->num)->real)#((1->num)->real)->bool)).
     field l /\ ring_homomorphism(rational_field,l) h /\ FINITE b /\
     ring_independent (rational_field,l) h b /\
     (!x. x IN b ==> u x IN ring_carrier(laurent_field rational_field)) /\
     ring_sum (laurent_field l) b
       (\x. ring_mul (laurent_field l) (laurent_const l x)
              (laurent_coeffmap (rational_field,l) h (u x))) =
     ring_0(laurent_field l)
     ==> !x. x IN b ==> u x = ring_0(laurent_field rational_field)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!x. x IN b ==> laurent_const (l:B ring) x IN ring_carrier(laurent_field l)
       /\
        laurent_coeffmap (rational_field,l) (h:real->B) ((u:B ->
            (((1->num)->real) # ((1->num)->real)->bool)) x) IN
        ring_carrier(laurent_field l) /\
        !i. laurent_coeff l i (laurent_coeffmap (rational_field,l) h (u x)) =
            h(laurent_coeff rational_field i (u x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN MATCH_MP_TAC LAURENT_COEFFMAP THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN b ==> laurent_coeff rational_field i ((u:B -> (((1->num)->real)
       # ((1->num)->real)->bool)) x) =
                     ring_0 rational_field`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`h:real->B`; `rational_field`; `l:B ring`; `b:B->bool`]
      RING_INDEPENDENT_FINITE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o
      SPEC `\x. laurent_coeff rational_field i ((u:B -> (((1->num)->real) #
          ((1->num)->real)->bool)) x)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (l:B ring) i`) THEN
    MP_TAC(ISPECL [`l:B ring`; `i:int`;
      `\x. ring_mul (laurent_field l) (laurent_const (l:B ring) x)
             (laurent_coeffmap (rational_field,l) (h:real->B) ((u:B ->
                 (((1->num)->real) # ((1->num)->real)->bool)) x))`;
      `b:B->bool`] LAURENT_COEFF_SUM_FINITE) THEN
    ASM_SIMP_TAC[RING_MUL; LRF_COEFF_0] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_CONST_MUL_FIELD] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
          THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC(ISPEC `rational_field`
      LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; RING_0; LRF_COEFF_0]);;

(* ------------------------------------------------------------------------- *)
(* RING_SUM_MUL_REGROUP_IMAGE: regrouping a sum over an image (copy of       *)
(* a local lemma of FLT/modcurve_basechangeauto.ml).                         *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_MUL_REGROUP_IMAGE = prove
 (`!(K:D ring) (l:B ring) (C:B->D) (ix:Z->bool) (y:Z->X) (c:Z->B) (g:X->D).
     ring_homomorphism(l,K) C /\ FINITE ix /\
     (!i. i IN ix ==> c i IN ring_carrier l /\ g(y i) IN ring_carrier K)
     ==> ring_sum K ix (\i. ring_mul K (C(c i)) (g(y i))) =
         ring_sum K (IMAGE y ix)
          (\z. ring_mul K (C(ring_sum l {i | i IN ix /\ y i = z} c)) (g z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i:Z. i IN ix ==> (C:B->D)(c i) IN ring_carrier K` ASSUME_TAC
      THENL
   [UNDISCH_TAC `ring_homomorphism(l:B ring,K:D ring) C` THEN
    REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum K (IMAGE (\i:Z. ((y:Z->X) i,i)) ix)
      (\(z,i). ring_mul K ((C:B->D)(c i)) ((g:X->D) z))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    REWRITE_TAC[PAIR_EQ] THEN ANTS_TAC THENL [MESON_TAC[]; DISCH_THEN
        SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM]
        THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REFL_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum K (IMAGE (y:Z->X) ix)
      (\z. ring_sum K {i | i IN ix /\ y i = z}
             (\i. ring_mul K ((C:B->D)(c i)) ((g:X->D) z)))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUM_PRODUCT o rand o snd)
       THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT] THEN
         REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
        IN_ELIM_THM;
                PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `i0:Z` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE {i | i IN ix /\ (y:Z->X) i = y i0}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`c:Z->B`; `{i | i IN ix /\ (y:Z->X) i = y i0}`]
      o
    MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_RMUL THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_BASE_CHANGE_SPAN_REP: elements of the span of the                 *)
(* coefficient image as finite sums (copy of a local lemma of                *)
(* FLT/modcurve_basechangeauto.ml).                                          *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_SPAN_REP = prove
 (`!(l:B ring) (h:real->B) (f0:(((1->num)->real)#((1->num)->real)->bool) ring)
     x.
     field l /\ ring_homomorphism(rational_field,l) h /\ ring_carrier f0
         subfield_of (laurent_field rational_field) /\
     x IN (ring_span (l,laurent_field l) (laurent_const l) (IMAGE
         (laurent_coeffmap (rational_field,l) h)
             (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                 ring))))
     ==> ?t c. FINITE t /\ t SUBSET ring_carrier f0 /\ (!y. y IN t ==> c y IN
         ring_carrier l) /\
               x = ring_sum (laurent_field (l:B ring)) t (\y. ring_mul
                   (laurent_field (l:B ring)) ((laurent_const (l:B ring))(c
                      y)) ((laurent_coeffmap (rational_field,l) (h:real->B))
                          y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN
      ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring) ==>
          (laurent_coeffmap (rational_field,l) (h:real->B)) z IN ring_carrier
              (laurent_field (l:B ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `l:B ring`; `h:real->B`]
       RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    UNDISCH_TAC `ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
        ring) subfield_of (laurent_field rational_field)` THEN
    REWRITE_TAC[subfield_of; subring_of] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,(laurent_field (l:B ring))) (laurent_const
      (l:B ring))` ASSUME_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(MATCH_MP (ISPEC `l:B ring` LAURENT_CONST) (ASSUME
       `field(l:B ring)`)));
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_SPAN_FINITARY) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(((1->num)->B)#((1->num)->B)->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?p. !z. z IN u ==> p z IN
      ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring) /\
          (laurent_coeffmap (rational_field,l) (h:real->B))(p z) = z`
              STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `u SUBSET IMAGE (laurent_coeffmap (rational_field,l)
       (h:real->B)) (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
           ring))` THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
        MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN u ==> z IN ring_carrier (laurent_field (l:B ring))`
      ASSUME_TAC THENL
   [X_GEN_TAC `z:(((1->num)->B)#((1->num)->B)->bool)` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = (laurent_coeffmap (rational_field,l)
        (h:real->B))((p:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->
            real)#((1->num)->real)->bool)) z)` SUBST1_TAC THENL
                [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
      ring_carrier (laurent_field (l:B ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `x IN ring_span (l,(laurent_field (l:B ring))) (laurent_const
      (l:B ring)) (u:(((1->num)->B)#((1->num)->B)->bool)->bool)` THEN
  ASM_SIMP_TAC[RING_SPAN_FINITE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(((1->num)->B)#((1->num)->B)->bool)->B`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `IMAGE
      (p:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->real)#((1->num)->
          real)->bool)) u` THEN
  EXISTS_TAC `\w:(((1->num)->real)#((1->num)->real)->bool). ring_sum l {z | z
      IN u /\ (p:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->real)#((1->
          num)->real)->bool)) z = w}
              (c:(((1->num)->B)#((1->num)->B)->bool)->B)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC
        `z:(((1->num)->B)#((1->num)->B)->bool)` THEN DISCH_TAC THEN
            ASM_SIMP_TAC[];
    X_GEN_TAC `w:(((1->num)->real)#((1->num)->real)->bool)` THEN DISCH_TAC
        THEN BETA_TAC THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum (laurent_field (l:B ring)) u (\z. ring_mul
      (laurent_field (l:B ring)) ((laurent_const (l:B
          ring))((c:(((1->num)->B)#((1->num)->B)->bool)->B) z))
              ((laurent_coeffmap (rational_field,l)
                  (h:real->B))((p:(((1->num)->B)#((1->num)->B)->bool)->(((1->
                      num)->real)#((1->num)->real)->bool)) z)))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC RING_SUM_MUL_REGROUP_IMAGE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_CONST_RATIONAL_FIXED: constants fixed in the needed sense         *)
(* (copy of a local lemma of FLT/modcurve_basechangeauto.ml).                *)
(* ------------------------------------------------------------------------- *)

let LAURENT_CONST_RATIONAL_FIXED = prove
 (`!(f0:(((1->num)->real)#((1->num)->real)->bool) ring)
     (s:(((1->num)->real)#((1->num)->real)->bool)->(((1->num)->real)#((1->
         num)->real)->bool)) x.
     ring_carrier f0 subfield_of laurent_field rational_field /\
     ring_homomorphism(subring_generated (laurent_field rational_field)
         (ring_carrier f0),
                      subring_generated (laurent_field rational_field)
                          (ring_carrier f0)) s /\
     rational x
     ==> laurent_const rational_field x IN ring_carrier f0 /\
         s(laurent_const rational_field x) = laurent_const rational_field x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` LAURENT_FIELD) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (laurent_field rational_field)
      (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring))) =
          ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring) /\
              field(subring_generated (laurent_field rational_field)
                  (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                      ring))) /\
                ring_carrier f0 SUBSET ring_carrier (laurent_field
                    rational_field)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
       ring) subfield_of (laurent_field rational_field)` THEN
    SIMP_TAC[subfield_of; CARRIER_SUBRING_GENERATED_SUBRING; subring_of];
    ALL_TAC] THEN
  UNDISCH_TAC `rational x` THEN REWRITE_TAC[RATIONAL_INT_FRAC;
      LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit rational_field (ring_of_int rational_field q)`
      ASSUME_TAC THENL
   [SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    UNDISCH_TAC `~(q:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = ring_mul rational_field (ring_of_int rational_field p)
                     (ring_inv rational_field (ring_of_int rational_field q))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv rational_field (ring_of_int rational_field q) =
        inv(real_of_int q)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM]
          THEN
      SIMP_TAC[RATIONAL_CLOSED; INTEGER_REAL_OF_INT] THEN MATCH_MP_TAC
          REAL_MUL_RINV THEN
      UNDISCH_TAC `~(q:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th];
      REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES; real_div]];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(MATCH_MP (ISPEC `rational_field` LAURENT_CONST)
      FIELD_RATIONAL_FIELD)) THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP
        RING_HOMOMORPHISM_INV th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT;
                     RING_INV] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th) THEN MP_TAC(MATCH_MP
        RING_HOMOMORPHISM_1 th) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_INV th) THEN MP_TAC(MATCH_MP
        RING_HOMOMORPHISM_RING_OF_INT th)) THEN
  ASM_SIMP_TAC[RING_OF_INT; RING_INV] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul (laurent_field rational_field) (ring_of_int
      (laurent_field rational_field) q) (ring_inv (laurent_field
          rational_field) (ring_of_int (laurent_field rational_field) q)) =
              ring_1 (laurent_field rational_field)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_X_ASSUM(fun th -> ASM_SIMP_TAC[GSYM th; RING_OF_INT; RING_INV;
        RING_MUL_RINV]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1(MATCH_MP (ISPEC `rational_field` LAURENT_CONST)
        FIELD_RATIONAL_FIELD)) THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN `ring_1 rational_field =
                    ring_mul rational_field (ring_of_int rational_field q)
                     (ring_inv rational_field (ring_of_int rational_field q))`
                         SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_RINV]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP
          RING_HOMOMORPHISM_INV th;
                   RING_OF_INT; RING_INV]);
    ALL_TAC] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    (ASSUME `ring_homomorphism(subring_generated (laurent_field
        rational_field)
            (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                ring)),subring_generated (laurent_field rational_field)
                    (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                      ring))) (s:(((1->num)->real)#((1->num)->real)->bool)->
                          (((1->num)->real)#((1->num)->real)->bool))`)) THEN
  REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. ring_of_int (laurent_field rational_field) n IN
      ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring)`
          ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`subring_generated (laurent_field
       rational_field)
           (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring))`;
               `n:int`] RING_OF_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `b = ring_of_int (laurent_field rational_field) q` THEN
  SUBGOAL_THEN `b IN ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
      ring) /\ b IN ring_carrier(laurent_field rational_field)`
          STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (subring_generated (laurent_field rational_field)
      (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring))) b`
          ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN REWRITE_TAC(tl(CONJUNCTS SUBRING_GENERATED))
       THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `ring_mul (laurent_field rational_field) b (ring_inv
        (laurent_field rational_field) b) = ring_1 (laurent_field
            rational_field)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_0] THEN
    MP_TAC(ISPEC `laurent_field rational_field` FIELD_NONTRIVIAL) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv (laurent_field rational_field) b = ring_inv
      (subring_generated (laurent_field rational_field)
          (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring)))
              b` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
         ring) SUBSET ring_carrier(laurent_field rational_field)` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`subring_generated (laurent_field rational_field)
          (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring))`;
              `b:(((1->num)->real)#((1->num)->real)->bool)`] RING_INV) THEN
                  ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`subring_generated (laurent_field rational_field)
          (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring))`;
              `b:(((1->num)->real)#((1->num)->real)->bool)`] RING_MUL_RINV)
                  THEN
      ASM_REWRITE_TAC(tl(CONJUNCTS SUBRING_GENERATED))];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (laurent_field rational_field) = ring_mul
      (subring_generated (laurent_field rational_field)
          (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring)))`
              SUBST1_TAC THENL
   [REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int (laurent_field rational_field) p IN
      ring_carrier(subring_generated (laurent_field rational_field)
          (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring)))
              /\
                ring_inv (subring_generated (laurent_field rational_field)
                    (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                      ring))) b IN ring_carrier(subring_generated
                      (laurent_field rational_field)
                      (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->
                          bool) ring)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; MATCH_MP_TAC RING_INV THEN
    UNDISCH_TAC `ring_unit (subring_generated (laurent_field rational_field)
        (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring))) b`
            THEN SIMP_TAC[ring_unit]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul (subring_generated (laurent_field rational_field)
      (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool) ring)))
          (ring_of_int (laurent_field rational_field) p) (ring_inv
              (subring_generated (laurent_field rational_field)
                  (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                      ring))) b) IN ring_carrier(subring_generated
                      (laurent_field rational_field)
                      (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->
                          bool) ring)))`
  MP_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism(subring_generated (laurent_field
        rational_field)
            (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                ring)),subring_generated (laurent_field rational_field)
                    (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                      ring))) (s:(((1->num)->real)#((1->num)->real)->bool)->
                          (((1->num)->real)#((1->num)->real)->bool))`);
    MATCH_MP RING_HOMOMORPHISM_INV (ASSUME
        `ring_homomorphism(subring_generated (laurent_field rational_field)
            (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                ring)),subring_generated (laurent_field rational_field)
                    (ring_carrier(f0:(((1->num)->real)#((1->num)->real)->bool)
                      ring))) (s:(((1->num)->real)#((1->num)->real)->bool)->
                          (((1->num)->real)#((1->num)->real)->bool))`)] THEN
  EXPAND_TAC "b" THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_SUBFIELD_RATIONAL_COMBINATION: rational combinations stay         *)
(* in a subfield of the Laurent series over Q.                               *)
(* ------------------------------------------------------------------------- *)

let LAURENT_SUBFIELD_RATIONAL_COMBINATION = prove
 (`!(f0:(((1->num)->real) # ((1->num)->real)->bool) ring) t
     (a:(((1->num)->real) # ((1->num)->real)->bool)->real).
     ring_carrier f0 subfield_of laurent_field rational_field /\
     FINITE t /\ t SUBSET ring_carrier f0 /\
     (!y. y IN t ==> a y IN ring_carrier rational_field)
     ==> ring_sum (laurent_field rational_field) t
           (\y. ring_mul (laurent_field rational_field)
                  (laurent_const rational_field (a y)) y) IN ring_carrier f0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier (f0:(((1->num)->real) # ((1->num)->real)->bool) ring)
       subring_of laurent_field rational_field`
  ASSUME_TAC THENL [ASM_MESON_TAC[subfield_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier f0 /\ (a:(((1->num)->real) #
       ((1->num)->real)->bool)->real) y IN ring_carrier rational_field
        ==> ring_mul (laurent_field rational_field)
              (laurent_const rational_field (a y)) y IN ring_carrier f0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f0:(((1->num)->real) # ((1->num)->real)->bool) ring`;
        `I:(((1->num)->real) # ((1->num)->real)->bool) -> (((1->num)->real) #
            ((1->num)->real)->bool)`; `(a:(((1->num)->real) #
                ((1->num)->real)->bool)->real) y`]
      LAURENT_CONST_RATIONAL_FIXED) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; GSYM IN_RATIONAL_FIELD] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [subring_of]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `t SUBSET ring_carrier (f0:(((1->num)->real) #
      ((1->num)->real)->bool) ring)` THEN
  UNDISCH_TAC `!y. y IN t ==> (a:(((1->num)->real) #
      ((1->num)->real)->bool)->real) y IN ring_carrier rational_field` THEN
  UNDISCH_TAC `FINITE(t:(((1->num)->real)#((1->num)->real)->bool)->bool)` THEN
  SPEC_TAC(`t:(((1->num)->real) # ((1->num)->real)->bool)->bool`,
      `t:(((1->num)->real) # ((1->num)->real)->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; INSERT_SUBSET; RING_MUL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[subring_of];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
        GEN_REWRITE_RULE I [subring_of]) THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_BASE_CHANGE_SPAN_BASIS_REP: a span element is a sum over a        *)
(* Q-independent family b of const x * coeffmap(w x) with w x in f0.         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_SPAN_BASIS_REP = prove
 (`!(l:B ring) (h:real->B) (f0:(((1->num)->real) # ((1->num)->real)->bool)
     ring) (z:(((1->num)->B) # ((1->num)->B)->bool)).
     field l /\ ring_homomorphism(rational_field,l) h /\
     ring_carrier f0 subfield_of laurent_field rational_field /\
     z IN ring_span (l,laurent_field l) (laurent_const l)
            (IMAGE (laurent_coeffmap (rational_field,l) h) (ring_carrier f0))
     ==> ?b w. FINITE b /\ ring_independent (rational_field,l) h b /\
               (!x. x IN b ==> w x IN ring_carrier f0) /\
               z = ring_sum (laurent_field l) b
                     (\x. ring_mul (laurent_field l) (laurent_const l x)
                            (laurent_coeffmap (rational_field,l) h (w x)))`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `h:real->B`; `f0:(((1->num)->real) #
      ((1->num)->real)->bool) ring`; `z:(((1->num)->B) # ((1->num)->B)->bool)`]
    LAURENT_BASE_CHANGE_SPAN_REP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t:(((1->num)->real) # ((1->num)->real)->bool)->bool`;
      `c:(((1->num)->real) # ((1->num)->real)->bool)->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->B`; `rational_field`; `l:B ring`;
                 `IMAGE (c:(((1->num)->real) # ((1->num)->real)->bool)->B) t`]
                     RING_SPAN_INDEPENDENT_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_IMAGE]; ALL_TAC] THEN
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
MAP_EVERY EXISTS_TAC
   [`b:B->bool`;
    `\x. ring_sum (laurent_field rational_field) t
           (\y. ring_mul (laurent_field rational_field)
                  (laurent_const rational_field ((r:(((1->num)->real) #
                      ((1->num)->real)->bool)->B->real) y x)) y)`] THEN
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

(* ------------------------------------------------------------------------- *)
(* RING_PRODUCT_SUBFIELD_GENERATED_EQ: products in a generated               *)
(* subfield agree with products in the ambient ring.                         *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_SUBFIELD_GENERATED_EQ = prove
 (`!(r:A ring) s k (f:K->A).
     (!i. i IN k ==> f i IN ring_carrier(subfield_generated r s))
     ==> ring_product (subfield_generated r s) k f = ring_product r k f`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
   [GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  SIMP_TAC[RING_PRODUCT_SUBRING_GENERATED; SUBRING_SUBFIELD_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_BASE_CHANGE_GROUP_FIXED_MEM: an element of the base change        *)
(* of f0 fixed by every dl g lies in the base change of f1 (the norm         *)
(* argument).                                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_basechangefix_saved_interface;;
