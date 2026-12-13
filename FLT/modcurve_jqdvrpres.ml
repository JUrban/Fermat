(* ========================================================================== *)
(* Presentations of j and j(q^p) over a DVR: over a DVR a with fraction      *)
(* field l of characteristic 0 and residue characteristic p, j and j(q^p)    *)
(* are quotients x/y of power series over a whose reductions give j and j^p  *)
(* over the residue field                                                    *)
(* (EXISTS_POWSER_COEFFEMB_JQ_MUL_EQ_AND_DIV_EQ_JQ_MOD_C_AND_QEXPAND). The   *)
(* file needs FLT/modcurve_jq.ml, FLT/modcurve_laurentintfrob.ml and         *)
(* ANT/dedekind_struct.ml. No new constants.                                 *)
(* ========================================================================== *)

let modcurve_jqdvrpres_saved_interface = !the_interface;;

needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "Library/floor.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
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
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "ANT/dedekind_struct.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_laurentintfrob.ml";;

prioritize_real();;

(* -------------------------------------------------------------------------- *)
(* RING_CHAR_QUOTIENT_RING_MAXIMAL_IDEAL_NUM: general: if p is prime and      *)
(* ring_of_num r p lies in a maximal ideal m of r, then the residue field     *)
(* quotient_ring r m has characteristic p (FIELD_QUOTIENT_RING,               *)
(* RING_CHAR_QUOTIENT_RING_DIVIDES, RING_CHAR_DIVIDES_PRIME).                 *)
(* -------------------------------------------------------------------------- *)
let RING_CHAR_QUOTIENT_RING_MAXIMAL_IDEAL_NUM = prove
 (`!(r:A ring) m p.
     prime p /\ maximal_ideal r m /\ ring_of_num r p IN m
     ==> ring_char(quotient_ring r m) = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring r (m:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_CHAR_DIVIDES_PRIME;
      RING_CHAR_QUOTIENT_RING_DIVIDES]);;

(* -------------------------------------------------------------------------- *)
(* MODULAR_JQ_MUL_LAURENT_T: general: over a field k, the q-expansion of j   *)
(* times q is the power series modular_jnum over k, by the definition of     *)
(* modular_jq as a quotient by laurent_t k.                                  *)
(* -------------------------------------------------------------------------- *)
let MODULAR_JQ_MUL_LAURENT_T = prove
 (`!k:A ring.
     field k
     ==> ring_mul (laurent_field k) (modular_jq k) (laurent_t k) =
         laurent_embed k (\m:1->num. ring_of_int k (modular_jnum m))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:A ring)`)) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_embed (k:A ring) (\m:1->num. ring_of_int k (modular_jnum m)) IN
    ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP LRF_EMBED (ASSUME `field (k:A ring)`)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT]; ALL_TAC] THEN
  REWRITE_TAC[modular_jq; ring_div] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_UNIT] THEN
  ASM_SIMP_TAC[RING_MUL_LINV; FIELD_UNIT; RING_MUL_RID]);;

(* -------------------------------------------------------------------------- *)
(* LAURENT_EMBED_MONOMIAL_EQ_T_POW: general: over a field k the power series  *)
(* q^n (the monomial with coefficient 1 at n) embeds as laurent_t k to the   *)
(* power n.                                                                  *)
(* -------------------------------------------------------------------------- *)
let LAURENT_EMBED_MONOMIAL_EQ_T_POW = prove
 (`!(k:A ring) n.
     field k
     ==> laurent_embed k
           (\m:1->num. if m one = n then ring_1 k else ring_0 k) =
         ring_pow (laurent_field k) (laurent_t k) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:A ring)`)) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\m:1->num. if m one = n then ring_1 k else ring_0 (k:A ring)) IN
    ring_carrier(powser_ring k (:1))` ASSUME_TAC THENL
   [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
   [MP_TAC(MATCH_MP LRF_EMBED (ASSUME `field (k:A ring)`)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED; LAURENT_COEFF_T_POW; COEFF] THEN
  ASM_CASES_TAC `&0 <= i:int` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
      REWRITE_RULE[GSYM INT_OF_NUM_EXISTS]) THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; INT_OF_NUM_EQ];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[INT_POS]]);;

(* -------------------------------------------------------------------------- *)
(* EXISTS_POWSER_COEFFEMB_JQ_MUL_EQ_AND_DIV_EQ_JQ_MOD_C_AND_QEXPAND: let p   *)
(* be prime, l a field of characteristic 0 with the embedding g of Q (the    *)
(* coefficient map is laurent_coeffmap (rational_field,l) g), a a DVR with   *)
(* fraction field l (field_of_fractions (a,l) h) and maximal ideal m         *)
(* containing p; the residue field is quotient_ring a m with residue map     *)
(* ring_coset a m, power series over a are maps (1->num)->B with             *)
(* coefficients in a, the embedding of power series is laurent_embed and the *)
(* map on coefficients is composition. Then j and j(q^p) have presentations  *)
(* x/y by power series over a whose reductions give j and j^p over the       *)
(* residue field: x = modular_jnum, y = q, and x = modular_jnum(q^p), y =    *)
(* q^p (MODULAR_JQ_MUL_LAURENT_T, LAURENT_EMBED_MONOMIAL_EQ_T_POW,           *)
(* MODULAR_JQ_COEFFEMB, MODULAR_JQ_COEFFMAP_QEXPAND,                         *)
(* MODULAR_JQ_QEXPAND_CHAR). The local lemma laurent_qexpand_embed_powser is *)
(* a local copy of LAURENT_QEXPAND_EMBED_POWSER (FLT/modcurve_tateindep.ml,  *)
(* outside this closure).                                                    *)
(* -------------------------------------------------------------------------- *)
let EXISTS_POWSER_COEFFEMB_JQ_MUL_EQ_AND_DIV_EQ_JQ_MOD_C_AND_QEXPAND =
  let laurent_qexpand_embed_powser = prove
   (`!(k:A ring) n (a:(1->num)->A).
       field k /\ ~(n = 0) /\ a IN ring_carrier(powser_ring k (:1))
       ==> laurent_qexpand k n (laurent_embed k a) =
           laurent_embed k (\m. if n divides m one then a (\v:1. m one DIV n)
                                else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:A ring)`)) THEN STRIP_TAC
        THEN
    SUBGOAL_THEN `!s. s IN ring_carrier (powser_ring k (:1))
                      ==> laurent_embed (k:A ring) s IN ring_carrier
                        (laurent_field k)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(powser_ring k (:1),laurent_field k)
       (laurent_embed (k:A ring))` THEN
      SIMP_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
        THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\m. if n divides m one then (a:(1->num)->A) (\v:1. m one DIV n)
           else ring_0 k) IN ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(a:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
      REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                  INFINITE; FINITE_MONOMIAL_VARS_1] THEN
      DISCH_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
    X_GEN_TAC `i:int` THEN ASM_SIMP_TAC[LAURENT_COEFF_EMBED; COEFF] THEN
    ASM_CASES_TAC `&0 <= i:int` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o REWRITE_RULE[GSYM
       INT_OF_NUM_EXISTS]) THEN
      REWRITE_TAC[GSYM num_divides; INT_OF_NUM_DIV; NUM_OF_INT_OF_NUM;
          INT_POS]
        THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o GEN_REWRITE_RULE I
        [int_divides]) THEN
      ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[INT_LE_MUL;
        INT_POS]])
  in
  let powser_hom_maps = prove
   (`!(a:B ring) (k:C ring) (f:B->C) p.
       ring_homomorphism(a,k) f
       ==> f o (\m:1->num. ring_of_int a (modular_jnum m)) =
           (\m. ring_of_int k (modular_jnum m)) /\
           f o poly_var a one = poly_var k one /\
           f o (\m:1->num. if p divides m one
                           then ring_of_int a (modular_jnum (\v:1. m one DIV
                               p))
                           else ring_0 a) =
           (\m. if p divides m one
                then ring_of_int k (modular_jnum (\v:1. m one DIV p))
                else ring_0 k) /\
           f o (\m:1->num. if m one = p then ring_1 a else ring_0 a) =
           (\m. if m one = p then ring_1 k else ring_0 k)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; poly_var] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_1])
  in
  let powser_jq_carriers = prove
   (`!(k:D ring) n.
        (\m:1->num. ring_of_int k (modular_jnum m)) IN
        ring_carrier(powser_ring k (:1)) /\
        poly_var k one IN ring_carrier(powser_ring k (:1)) /\
        (\m:1->num. if n divides m one
                    then ring_of_int k (modular_jnum (\v:1. m one DIV n))
                    else ring_0 k) IN ring_carrier(powser_ring k (:1)) /\
        (\m:1->num. if m one = n then ring_1 k else ring_0 k) IN
        ring_carrier(powser_ring k (:1))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; poly_var] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[RING_OF_INT; RING_0; RING_1])
  in
  let laurent_embed_qexpand_jq = prove
   (`!(k:D ring) p.
        field k /\ ~(p = 0)
        ==> laurent_embed k
              (\m:1->num. if p divides m one
                          then ring_of_int k (modular_jnum (\v:1. m one DIV
                              p))
                          else ring_0 k) =
            ring_mul (laurent_field k)
              (laurent_qexpand k p (modular_jq k))
              (ring_pow (laurent_field k) (laurent_t k) p)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`k:D ring`; `p:num`;
       `\m:1->num. ring_of_int (k:D ring) (modular_jnum m)`]
      laurent_qexpand_embed_powser)) THEN
    ASM_REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF; RING_OF_INT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM MODULAR_JQ_MUL_LAURENT_T] THEN
    MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:D ring)`)) THEN STRIP_TAC
        THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_MUL; MODULAR_JQ; LAURENT_QEXPAND_T])
  in
  prove
  (`!p (a:B ring) (l:C ring) (h:B->C) (g:real->C) m.
       prime p /\ field l /\ ring_char l = 0 /\
       ring_homomorphism(rational_field,l) g /\
       DVR a /\ field_of_fractions (a,l) h /\
       maximal_ideal a m /\ ring_of_num a p IN m
       ==> (?x y. x IN ring_carrier(powser_ring a (:1)) /\
                  y IN ring_carrier(powser_ring a (:1)) /\
                  ~(ring_coset a m o y =
                    ring_0(powser_ring (quotient_ring a m) (:1))) /\
                  ring_mul (laurent_field l)
                    (laurent_coeffmap (rational_field,l) g
                       (modular_jq rational_field))
                    (laurent_embed l (h o y)) =
                  laurent_embed l (h o x) /\
                  ring_div (laurent_field (quotient_ring a m))
                    (laurent_embed (quotient_ring a m) (ring_coset a m o x))
                    (laurent_embed (quotient_ring a m) (ring_coset a m o y)) =
                  modular_jq (quotient_ring a m)) /\
           (?x y. x IN ring_carrier(powser_ring a (:1)) /\
                  y IN ring_carrier(powser_ring a (:1)) /\
                  ~(ring_coset a m o y =
                    ring_0(powser_ring (quotient_ring a m) (:1))) /\
                  ring_mul (laurent_field l)
                    (laurent_coeffmap (rational_field,l) g
                       (laurent_qexpand rational_field p
                          (modular_jq rational_field)))
                    (laurent_embed l (h o y)) =
                  laurent_embed l (h o x) /\
                  ring_div (laurent_field (quotient_ring a m))
                    (laurent_embed (quotient_ring a m) (ring_coset a m o x))
                    (laurent_embed (quotient_ring a m) (ring_coset a m o y)) =
                  ring_pow (laurent_field (quotient_ring a m))
                    (modular_jq (quotient_ring a m)) p)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal a (m:B->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `field(quotient_ring a (m:B->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_char(quotient_ring a (m:B->bool)) = p` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CHAR_QUOTIENT_RING_MAXIMAL_IDEAL_NUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(a,quotient_ring a m) (ring_coset a (m:B->bool))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(a,l) (h:B->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((p:num) = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`a:B ring`; `l:C ring`; `h:B->C`; `p:num`]
      powser_hom_maps) THEN
    MP_TAC(ISPECL [`a:B ring`; `quotient_ring a (m:B->bool)`;
                   `ring_coset a (m:B->bool)`; `p:num`] powser_hom_maps) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (l:C ring)`)) THEN
    MP_TAC(MATCH_MP LRF_BASICS
      (ASSUME `field (quotient_ring a (m:B->bool))`)) THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`a:B ring`; `p:num`] powser_jq_carriers) THEN
    STRIP_TAC THEN
    CONJ_TAC THENL
     [EXISTS_TAC `\m:1->num. ring_of_int a (modular_jnum m):B` THEN
      EXISTS_TAC `poly_var (a:B ring) one` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)] THEN
      ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB; GSYM laurent_t;
                   MODULAR_JQ_MUL_LAURENT_T] THEN
      REWRITE_TAC[modular_jq];
      ALL_TAC] THEN
    EXISTS_TAC
     `\m:1->num. if p divides m one
                 then ring_of_int a (modular_jnum (\v:1. m one DIV p))
                 else ring_0 (a:B ring)` THEN
    EXISTS_TAC `\m:1->num. if m one = p then ring_1 a else ring_0 (a:B ring)`
        THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 POWSER_RING_CLAUSES)] THEN
    ASM_SIMP_TAC[LAURENT_EMBED_MONOMIAL_EQ_T_POW; laurent_embed_qexpand_jq]
        THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD;
                 MODULAR_JQ_QEXPAND_CHAR] THEN
    CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o C AP_THM `(\v:1. (p:num))`) THEN
      REWRITE_TAC[poly_0; poly_const; COND_ID] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    SUBGOAL_THEN
     `ring_unit (laurent_field (quotient_ring a (m:B->bool)))
        (ring_pow (laurent_field (quotient_ring a m))
                  (laurent_t (quotient_ring a m)) p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_POW THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RINV; RING_INV; RING_POW;
                 MODULAR_JQ; RING_MUL_RID]);;

the_interface := modcurve_jqdvrpres_saved_interface;;
