(* ========================================================================= *)
(* Descent of q-expansions of X_0(N) to the prime field. Let k be a field of *)
(* prime characteristic q and g an element of the function field             *)
(* x0_function_field k N (N nonzero) whose Laurent coefficients are all      *)
(* fixed by the q-th power map. Then g is the coefficient image, along       *)
(* ring_of_int k from integer_mod_ring q, of an element of x0_function_field *)
(* (integer_mod_ring q) N. General lemmas first: a Frobenius-fixed element   *)
(* of a field of prime characteristic comes from integer_mod_ring (library   *)
(* FROBENIUS_FIXED), coefficientwise preimages of Laurent series along a     *)
(* monomorphism, and descent of membership in the function field along any   *)
(* field homomorphism (by LAURENT_COEFFMAP_BASE_CHANGE_DESCENT of            *)
(* FLT/modcurve_adjoindescent.ml). No new definitions.                       *)
(* ========================================================================= *)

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
needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_adjoindescent.ml";;
type_invention_error := true;;

let modcurve_zmoddescent_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* FROBENIUS_FIXED_INTEGER_MOD_RING: in a field k of prime characteristic    *)
(* an element c with c^(ring_char k) = c is ring_of_int k a for some a in    *)
(* integer_mod_ring(ring_char k) (general; from FROBENIUS_FIXED and          *)
(* RING_OF_INT_REM).                                                         *)
(* ------------------------------------------------------------------------- *)
let FROBENIUS_FIXED_INTEGER_MOD_RING = prove
 (`!(k:A ring) c.
        field k /\ prime(ring_char k) /\ c IN ring_carrier k /\
        ring_pow k c (ring_char k) = c
        ==> ?a. a IN ring_carrier(integer_mod_ring(ring_char k)) /\
                ring_of_int k a = c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` FROBENIUS_FIXED) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
  EXISTS_TAC `n rem &(ring_char(k:A ring))` THEN
  REWRITE_TAC[RING_OF_INT_REM; RING_CARRIER_INTEGER_MOD_RING] THEN
  REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* LAURENT_COEFFMAP_EXISTS_PREIMAGE: along a monomorphism h of fields, a     *)
(* Laurent series z over l all of whose coefficients lie in the image of h   *)
(* is laurent_coeffmap h of a Laurent series over k (general).               *)
(* ------------------------------------------------------------------------- *)
let LAURENT_COEFFMAP_EXISTS_PREIMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) z.
        field k /\ field l /\ ring_monomorphism(k,l) h /\
        z IN ring_carrier(laurent_field l) /\
        (!i. ?a. a IN ring_carrier k /\ h a = laurent_coeff l i z)
        ==> ?x. x IN ring_carrier(laurent_field k) /\
                laurent_coeffmap (k,l) h x = z`,
  REWRITE_TAC[ring_monomorphism] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `c:int->A` o
    GEN_REWRITE_RULE I [SKOLEM_THM]) THEN
  MP_TAC(ISPECL [`l:B ring`; `z:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFF_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:int->A`; `b:int`] LAURENT_OF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    ASM_SMT_TAC[RING_0; RING_HOMOMORPHISM_0];
    STRIP_TAC] THEN
  EXISTS_TAC `laurent_of k (c:int->A)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `l:B ring` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `laurent_of k (c:int->A)`] LAURENT_COEFFMAP) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* X0_FUNCTION_FIELD_COEFFMAP_DESCENT: along any homomorphism h of fields    *)
(* k to l, a Laurent series over k whose coefficient image lies in           *)
(* x0_function_field l n (n nonzero) lies in x0_function_field k n           *)
(* (general; the base change of x0_function_field k n is                     *)
(* x0_function_field l n, as in X0_FUNCTION_FIELD_BASE_CHANGE of             *)
(* FLT/modcurve_heckefinite.ml, proved here as a local step).                *)
(* ------------------------------------------------------------------------- *)
let X0_FUNCTION_FIELD_COEFFMAP_DESCENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) n x.
        field k /\ field l /\ ring_homomorphism(k,l) h /\ ~(n = 0) /\
        x IN ring_carrier(laurent_field k) /\
        laurent_coeffmap (k,l) h x IN ring_carrier(x0_function_field l n)
        ==> x IN ring_carrier(x0_function_field k n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))} SUBSET
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_INSERT; FORALL_IN_IMAGE;
                NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[LAURENT_CONST; LAURENT_QEXPAND; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_base_change (k,l) (h:A->B) (x0_function_field k n) =
    x0_function_field l n`
  ASSUME_TAC THENL
   [REWRITE_TAC[x0_function_field] THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_SUBFIELD_GENERATED] THEN
    AP_TERM_TAC THEN REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND] THEN
    MATCH_MP_TAC(SET_RULE
     `(c:D->bool) SUBSET a ==> a UNION (c UNION e) = a UNION e`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(h:A->B) c` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `x0_function_field (k:A ring) n`;
                 `x:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFFMAP_BASE_CHANGE_DESCENT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[x0_function_field] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (laurent_const k) (ring_carrier k) UNION
    {modular_jq k, laurent_qexpand k n (modular_jq (k:A ring))}` THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: a function field element with Frobenius-fixed         *)
(* coefficients descends to x0_function_field (integer_mod_ring q) N.        *)
(* ------------------------------------------------------------------------- *)
let EXISTS_MEM_ZMOD_COEFFMAP_EQ_OF_COEFF_POW_CHAR_EQ = prove
 (`!q N (k:A ring) g.
        prime q /\ ~(N = 0) /\ field k /\ ring_char k = q /\
        g IN ring_carrier(x0_function_field k N) /\
        (!n. ring_pow k (laurent_coeff k n g) q = laurent_coeff k n g)
        ==> ?h0. h0 IN ring_carrier
                         (x0_function_field (integer_mod_ring q) N) /\
                 laurent_coeffmap (integer_mod_ring q,k) (ring_of_int k) h0 =
                 g`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `field(integer_mod_ring(ring_char(k:A ring))) /\
    ring_monomorphism(integer_mod_ring(ring_char k),k) (ring_of_int k) /\
    ring_homomorphism(integer_mod_ring(ring_char k),k) (ring_of_int k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING;
                    RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:((1->num)->A)#((1->num)->A)->bool) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:((1->num)->A)#((1->num)->A)->bool) IN
      ring_carrier(x0_function_field k N)` THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring(ring_char(k:A ring))`; `k:A ring`;
                 `ring_of_int(k:A ring)`;
                 `g:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_COEFFMAP_EXISTS_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:int` THEN
    MATCH_MP_TAC FROBENIUS_FIXED_INTEGER_MOD_RING THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->int)#((1->num)->int)->bool`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `x:((1->num)->int)#((1->num)->int)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`integer_mod_ring(ring_char(k:A ring))`;
                       `k:A ring`; `ring_of_int(k:A ring)`; `N:num`;
                       `x:((1->num)->int)#((1->num)->int)->bool`]
    X0_FUNCTION_FIELD_COEFFMAP_DESCENT) THEN
  ASM_REWRITE_TAC[]);;

the_interface := modcurve_zmoddescent_saved_interface;;
