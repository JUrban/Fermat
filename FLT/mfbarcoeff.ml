(* ========================================================================= *)
(* Laurent coefficients of the modular function field over an algebraic      *)
(* extension of the rationals. One theorem and two general lemmas. F n =     *)
(* modular_function_field_bar k h n (FLT/jzerohecke.ml) for a field k with   *)
(* a ring homomorphism h from the rationals; here k is any field algebraic   *)
(* over the image of h. A field finite over the rationals is a subfield e of *)
(* k containing the image of h with finite_extension over the rationals (as  *)
(* in ANT/unramified_outside.ml). The file needs FLT/jzerohecke.ml; its      *)
(* needs block is that of FLT/jzerocuspdiv.ml (the library needs first).     *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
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
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "FLT/jzerohecke.ml";;
needs "FLT/modcurve_heckediv.ml";;

let mfbarcoeff_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemma: a field k with a ring homomorphism from the rationals has  *)
(* characteristic 0 (the first clause of RATIONAL_FIELD_HOMOMORPHISM_IMAGE   *)
(* of Elliptic/ecgalq.ml, outside the needs closure).                        *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_FIELD_HOMOMORPHISM_RING_CHAR = prove
 (`!(k:A ring) (h:real->A).
        field k /\ ring_homomorphism(rational_field,k) h ==> ring_char k = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
              REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* General lemma: finitely many algebraic elements generate a finite         *)
(* extension (the subfield form of                                           *)
(* FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION).                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_EXTENSION_SUBFIELD_GENERATED_ALGEBRAIC = prove
 (`!(h:A->B) k l b.
        field_extension(k,l) h /\ FINITE b /\
        (!x. x IN b ==> algebraic_over(k,l) h x)
        ==> finite_extension
             (k,subfield_generated l (IMAGE h (ring_carrier k) UNION b)) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
    FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUBRING_EQ_SUBFIELD_GENERATED THEN
  MATCH_MP_TAC FIELD_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Every element f of modular_function_field_bar k h n has all its           *)
(* Laurent coefficients in a subfield e of k that is a finite                *)
(* extension of the rationals. The four local lemmas are copies of           *)
(* RATIONAL_FIELD_HOMOMORPHISM_INTO_PRIME_SUBFIELD,                          *)
(* LAURENT_COEFF_SUBFIELD_SUBFIELD,                                          *)
(* SUBFIELD_GENERATED_LAURENT_FINITE_COEFF_FIELD and                         *)
(* LAURENT_BASE_CHANGE_RATIONAL_FINITE_COEFF_FIELD of                        *)
(* FLT/mf_constredgauss.ml (outside the needs closure).                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_EXISTS_FINITE_COEFF_SUBFIELD =
  let rational_field_homomorphism_into_prime_subfield = prove
   (`!(k:A ring) h x.
          field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
          rational x
          ==> h x IN ring_carrier(subfield_generated k {})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[PRIME_SUBFIELD_CHAR_0; IN_ELIM_THM] THEN
    UNDISCH_TAC `rational x` THEN REWRITE_TAC[RATIONAL_INT_FRAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit rational_field (ring_of_int rational_field b)`
    ASSUME_TAC THENL
     [SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
      REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
      ASM_MESON_TAC[REAL_OF_INT_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_of_int a / real_of_int b =
      ring_mul rational_field (ring_of_int rational_field a)
        (ring_inv rational_field (ring_of_int rational_field b))`
    SUBST1_TAC THENL
     [SIMP_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT;
               RATIONAL_FIELD_CLAUSES; real_div];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
        lhand o snd)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC RING_INV THEN
      ASM_REWRITE_TAC[RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th])) in

  (* The Laurent series over a field k with all coefficients in a *)
  (* subfield l *)
  (* of k form a subfield of the Laurent field of k. *)
  let laurent_coeff_subfield_subfield = prove
   (`!(k:A ring) l.
          field k /\ l subfield_of k
          ==> {z | z IN ring_carrier(laurent_field k) /\
                   !i. laurent_coeff k i z IN l} subfield_of laurent_field k`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `kl = subfield_generated k (l:A->bool)` THEN
    SUBGOAL_THEN
     `field(kl:A ring) /\ ring_carrier kl = l /\ ring_0 kl = ring_0 k /\
      ring_homomorphism(kl,k) (I:A->A)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "kl" THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED);
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`laurent_coeffmap (kl:A ring,k) I`;
                   `laurent_field (kl:A ring)`; `laurent_field (k:A ring)`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LAURENT_FIELD; RING_HOMOMORPHISM_LAURENT_COEFFMAP];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `z:((1->num)->A)#((1->num)->A)->bool` THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:((1->num)->A)#((1->num)->A)->bool`
        STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`kl:A ring`; `k:A ring`; `I:A->A`;
                     `w:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFFMAP) THEN
      ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:int` THEN
      MP_TAC(ISPECL [`kl:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`;
                     `i:int`] LAURENT_COEFF_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
        LAURENT_COEFF_BOUNDED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
      MP_TAC(ISPECL [`kl:A ring`;
                     `\i. laurent_coeff k i
                            (z:((1->num)->A)#((1->num)->A)->bool)`;
                     `b:int`] LAURENT_OF) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXISTS_TAC
       `laurent_of (kl:A ring)
          (\i. laurent_coeff k i (z:((1->num)->A)#((1->num)->A)->bool))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
      EXISTS_TAC `k:A ring` THEN
      MP_TAC(ISPECL [`kl:A ring`; `k:A ring`; `I:A->A`;
                     `laurent_of (kl:A ring)
                       (\i. laurent_coeff k i
                          (z:((1->num)->A)#((1->num)->A)->bool))`]
        LAURENT_COEFFMAP) THEN
      ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]) in

  (* If every generator of a subfield of the Laurent field of k has its *)
  (* coefficients in the subfield of k generated by a finite set, so *)
  (* has every *)
  (* element of it. *)
  let subfield_generated_laurent_finite_coeff_field = prove
   (`!(k:A ring) X z.
          field k /\ X SUBSET ring_carrier(laurent_field k) /\
          (!x. x IN X
               ==> ?t. FINITE t /\ t SUBSET ring_carrier k /\
                       !i. laurent_coeff k i x IN
                           ring_carrier(subfield_generated k t)) /\
          z IN ring_carrier(subfield_generated (laurent_field k) X)
          ==> ?t. FINITE t /\ t SUBSET ring_carrier k /\
                  !i. laurent_coeff k i z IN
                      ring_carrier(subfield_generated k t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP IN_SUBFIELD_GENERATED_FINITARY) THEN
    DISCH_THEN(X_CHOOSE_THEN
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC
      `tf:(((1->num)->A)#((1->num)->A)->bool)->A->bool`) THEN
    ABBREV_TAC
     `tt = UNIONS (IMAGE
        (tf:(((1->num)->A)#((1->num)->A)->bool)->A->bool) y)` THEN
    SUBGOAL_THEN
     `!x. x IN y
          ==> (tf:(((1->num)->A)#((1->num)->A)->bool)->A->bool) x SUBSET tt`
    ASSUME_TAC THENL
     [EXPAND_TAC "tt" THEN REWRITE_TAC[SUBSET; IN_UNIONS; IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `tt:A->bool` THEN CONJ_TAC THENL
     [EXPAND_TAC "tt" THEN ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "tt" THEN REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `ring_carrier(subfield_generated k (tt:A->bool))`]
      laurent_coeff_subfield_subfield) THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`laurent_field (k:A ring)`;
      `{z | z IN ring_carrier(laurent_field k) /\
            !i. laurent_coeff k i z IN
                ring_carrier(subfield_generated k (tt:A->bool))}`;
      `y:(((1->num)->A)#((1->num)->A)->bool)->bool`]
     SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `i:int` THEN
      MP_TAC(ISPECL [`k:A ring`;
                     `(tf:(((1->num)->A)#((1->num)->A)->bool)->A->bool) x`;
                     `tt:A->bool`] SUBFIELD_GENERATED_MONO) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[SUBSET]] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `z:((1->num)->A)#((1->num)->A)->bool`) THEN
      ASM_SIMP_TAC[]]) in

  (* Every element of the base change to k (characteristic 0) of a *)
  (* subfield of *)
  (* the rational Laurent field has its coefficients in the subfield of k *)
  (* generated by a finite set. *)
  let laurent_base_change_rational_finite_coeff_field = prove
   (`!(k:A ring) h f0 z.
          field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
          ring_carrier f0 SUBSET ring_carrier(laurent_field rational_field) /\
          z IN ring_carrier(laurent_base_change (rational_field,k) h f0)
          ==> ?t. FINITE t /\ t SUBSET ring_carrier k /\
                  !i. laurent_coeff k i z IN
                      ring_carrier(subfield_generated k t)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(z:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(laurent_base_change (rational_field,k:A ring) h f0)` THEN
    REWRITE_TAC[laurent_base_change] THEN DISCH_TAC THEN
    MATCH_MP_TAC subfield_generated_laurent_finite_coeff_field THEN
    EXISTS_TAC
     `IMAGE (laurent_const k) (ring_carrier k) UNION
      IMAGE (laurent_coeffmap (rational_field,k:A ring) h) (ring_carrier f0)`
    THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!f. f IN ring_carrier f0
          ==> laurent_coeffmap (rational_field,k:A ring) h f IN
              ring_carrier(laurent_field k) /\
              !i. laurent_coeff k i (laurent_coeffmap (rational_field,k) h f) =
                  h(laurent_coeff rational_field i f)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `{c:A}` THEN
      ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; EMPTY_SUBSET] THEN X_GEN_TAC `i:int` THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
        ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SING; NOT_IN_EMPTY];
        MP_TAC(ISPEC `subfield_generated k {c:A}` RING_0) THEN
        REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)]];
      X_GEN_TAC `f:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
      EXISTS_TAC `{}:A->bool` THEN
      REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
      X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC rational_field_homomorphism_into_prime_subfield THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rational_field`;
                     `f:((1->num)->real)#((1->num)->real)->bool`;
                     `i:int`] LAURENT_COEFF_IN_CARRIER) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET]]) in
  prove
   (`!(k:B ring) (h:real->B) n f.
        field k /\ ring_homomorphism(rational_field,k) h /\
        (!c. c IN ring_carrier k ==> algebraic_over(rational_field,k) h c) /\
        f IN ring_carrier(modular_function_field_bar k h n)
        ==> ?e. e subfield_of k /\
                IMAGE h (ring_carrier rational_field) SUBSET e /\
                finite_extension(rational_field,subfield_generated k e) h /\
                !i. laurent_coeff k i f IN e`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[RATIONAL_FIELD_HOMOMORPHISM_RING_CHAR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (h:real->B) (ring_carrier rational_field) SUBSET ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                   `x0_function_field_full rational_field n`;
                   `f:((1->num)->B)#((1->num)->B)->bool`]
      laurent_base_change_rational_finite_coeff_field) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN
      REWRITE_TAC[x0_function_field_full;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
      DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC
     `ring_carrier(subfield_generated k
        (IMAGE (h:real->B) (ring_carrier rational_field) UNION t))` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `IMAGE (h:real->B) (ring_carrier rational_field) UNION t` THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[UNION_SUBSET];
      REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC FINITE_EXTENSION_SUBFIELD_GENERATED_ALGEBRAIC THEN
      ASM_REWRITE_TAC[field_extension; FIELD_RATIONAL_FIELD] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
        ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING];
        ASM_MESON_TAC[SUBSET]];
      X_GEN_TAC `i:int` THEN
      MATCH_MP_TAC(SET_RULE `!s t (x:B). s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC `ring_carrier(subfield_generated k (t:B->bool))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
      SET_TAC[]]);;

the_interface := mfbarcoeff_saved_interface;;
