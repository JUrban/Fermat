(* ========================================================================= *)
(* Adelic Poisson summation for Schwartz-Bruhat functions on a number field  *)
(* k.                                                                        *)
(* For a Haar measure m on the adeles of k, a nontrivial adelic additive     *)
(* character psi (trivial on k) and f in the Schwartz-Bruhat space (the      *)
(* span of the adelic pure tensors): the translates of f are summable over   *)
(* k; the Fourier transform w |-> integral of psi(-(v * w)) * f v is again   *)
(* Schwartz-Bruhat; and the sum over k of f(x + a) equals the inverse of     *)
(* m(adelic box of a Z-basis w) times the sum over k of the Fourier          *)
(* transform at a times psi(a * x) (also the forms with the box measure 1,   *)
(* for pure tensors, and with the zero term split off). Proof: reduce psi    *)
(* to a character that is standard at infinity (multiplication by a nonzero  *)
(* element of k), rescale the Haar measure, and induct over the span, from   *)
(* the pure-tensor Poisson summation of FLT/adelicpoissonsum.ml. Copies of   *)
(* theorems or local lets of other files carry their sources in comments.    *)
(* ========================================================================= *)
(* Pruned for this repository: 70 of the 73 theorems of this file are kept.  *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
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
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/modules.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/rational_field.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/fourier.ml";;
needs "FLT/adelicpoissonsum.ml";;
needs "FLT/adelicinversion.ml";;
needs "Multivariate/realanalysis_lemmas.ml";;

let adelicpoissonsb_saved_interface = !the_interface;;
prioritize_real();;

let SCHWARTZ_BRUHAT_ZERO = prove
 (`!top:A topology. schwartz_bruhat top (\x. Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN ASM_CASES_TAC `Cx(&0) IN s` THEN
    ASM_REWRITE_TAC[SET_RULE `{x:A | x IN t} = t`; EMPTY_GSPEC;
                    OPEN_IN_TOPSPACE; OPEN_IN_EMPTY];
    REWRITE_TAC[EMPTY_GSPEC; CLOSURE_OF_EMPTY; COMPACT_IN_EMPTY]]);;

let MIXED_SCHWARTZ_ZERO = prove
 (`!k:A ring. mixed_schwartz k (\x. Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
  EXISTS_TAC `\(l:(((A->real)->real)#((A->real)->complex))list)
                (x:((A->real)->real)#((A->real)->complex)). Cx(&0)` THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST; NORM_0;
              REAL_MUL_RZERO] THEN
  REPEAT GEN_TAC THEN EXISTS_TAC `&0:real` THEN REWRITE_TAC[REAL_LE_REFL]);;

let ADELIC_SCHWARTZ_BRUHAT_EQ_ON =
  let asbe_zero = prove
   (`!(k:A ring) f.
       (!x. x IN ring_carrier(adele_ring k) ==> f x = Cx(&0))
       ==> f IN adelic_schwartz_bruhat k`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL
      ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    REWRITE_TAC[adelic_pure_tensor] THEN
    EXISTS_TAC `\x:((A->real)->real)#((A->real)->complex). Cx(&0)` THEN
    EXISTS_TAC `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. Cx(&0)` THEN
    ASM_SIMP_TAC[MIXED_SCHWARTZ_ZERO; SCHWARTZ_BRUHAT_ZERO; COMPLEX_MUL_LZERO])
      in
  prove
   (`!(k:A ring) f f'.
       f IN adelic_schwartz_bruhat k /\
       (!x. x IN ring_carrier(adele_ring k) ==> f' x = f x)
       ==> f' IN adelic_schwartz_bruhat k`,
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[adelic_pure_tensor] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
      REWRITE_TAC[adelic_pure_tensor] THEN ASM_MESON_TAC[];
      MESON_TAC[asbe_zero];
      MAP_EVERY X_GEN_TAC [`p:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)->complex`;
                           `q:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)->complex`] THEN
      STRIP_TAC THEN X_GEN_TAC `r:((A->real^2)->real^2)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)->complex` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `r = (\x. p x + (r x - p x)):((A->real^2)->real^2)#((A->
        bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[] THEN NO_TAC);
        FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN REPEAT STRIP_TAC THEN
          ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING THEN NO_TAC)];
      MAP_EVERY X_GEN_TAC [`c:complex`;
                           `p:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                             (num->A->bool)->bool)->complex`] THEN
      DISCH_TAC THEN X_GEN_TAC `r:((A->real^2)->real^2)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)->complex` THEN
      DISCH_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
       [MATCH_MP_TAC asbe_zero THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC]
         THEN
      SUBGOAL_THEN `r = (\x. c * (inv c * r x)):((A->real^2)->real^2)#((A->
        bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[COMPLEX_MUL_ASSOC;
         COMPLEX_MUL_RINV; COMPLEX_MUL_LID];
        ALL_TAC] THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_ASSOC;
        COMPLEX_MUL_LINV; COMPLEX_MUL_LID]]);;

let ADELIC_SCHWARTZ_BRUHAT_TRANSLATE = prove
 (`!(k:A ring) y f.
     number_field k /\ y IN ring_carrier(adele_ring k) /\
     f IN adelic_schwartz_bruhat k
     ==> (\x. f(ring_add (adele_ring k) x y)) IN adelic_schwartz_bruhat k`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    ASM_SIMP_TAC[ADELIC_PURE_TENSOR_TRANSLATE];
    REWRITE_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    ASM_REWRITE_TAC[]]);;

(* Copy of USUMMABLE_ADD (FLT/mf_wpqexp.ml; outside this closure). *)
let APSB_USUMMABLE_ADD = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
            ==> family_summable s (\x. f x + g x)`,
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`)
   (X_CHOOSE_TAC `C:real`)) THEN
  EXISTS_TAC `B + C:real` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum t (\x. norm((f:A->real^N) x)) +
              sum t (\x. norm((g:A->real^N) x))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[NORM_TRIANGLE];
    ASM_SIMP_TAC[REAL_LE_ADD2]]);;

(* Copy of USUMMABLE_NORM_LE (FLT/mf_eischar.ml; outside this *)
(* closure). *)
let APSB_USUMMABLE_NORM_LE = prove
 (`!s f:A->real^N g:A->real^N c.
        family_summable s g /\ (!x. x IN s ==> norm(f x) <= c * norm(g x))
        ==> family_summable s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) ASSUME_TAC) THEN
  EXISTS_TAC `abs(c:real) * B` THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\x. abs c * norm((g:A->real^N) x))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `c * norm((g:A->real^N) x)` THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS]]);;

(* Copy of USUMMABLE_COMPLEX_LMUL (FLT/mf_eischar.ml; outside this *)
(* closure). *)
let APSB_USUMMABLE_CMUL = prove
 (`!s f:A->complex c. family_summable s f ==> family_summable s (\x. c * f x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC APSB_USUMMABLE_NORM_LE THEN
  MAP_EVERY EXISTS_TAC [`f:A->complex`; `norm(c:complex)`] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_LE_REFL]);;

(* Sum of two summable families (no top-level twin found). *)
let APSB_USUM_ADD = prove
 (`!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_sum s (\x. f x + g x) = family_sum s f + family_sum s g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_SIMP_TAC[USUMS_USUM]);;

(* Copy of USUM_COMPLEX_LMUL (FLT/mf_poincare.ml; outside this *)
(* closure). *)
let APSB_USUM_CMUL = prove
 (`!s f:A->complex c. family_summable s f ==> family_sum s (\x. c * f x) = c *
  family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]);;

(* Copy of USUMMABLE_EQ_ON (FLT/mf_tatetransfer.ml; outside this *)
(* closure). *)
let APSB_USUMMABLE_EQ_ON = prove
 (`!s f g:A->complex.
        family_summable s f /\ (!x. x IN s ==> f x = g x)
            ==> family_summable s g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B:real`) ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum t (\x. norm((f:A->complex) x))` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_MESON_TAC[SUBSET]);;

let NUMBER_FIELD_CARRIER_COUNTABLE = prove
 (`!k:A ring. number_field k ==> COUNTABLE(ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    COUNTABLE_FIELD_OF_FRACTIONS) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; COUNTABLE_RING_OF_INTEGERS]);;

let APSB_ADELE_MAP_CARRIER = prove
 (`!(k:A ring) a. number_field k /\ a IN ring_carrier k
                  ==> adele_map k a IN ring_carrier(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Copy of ADH_L198_BOXCPT, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_BOXCPT = prove
 (`!(k:A ring) r.
     compact_in (mixed_space_topology k)
      {y | y IN topspace(mixed_space_topology k) /\
           (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
           (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{y | y IN topspace(mixed_space_topology (k:A ring)) /\
         (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
         (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)} =
    cartesian_product (real_infinite_places k) (\v. real_interval[--r,r])
      CROSS
    cartesian_product (complex_infinite_places k) (\w. cball(vec
      0:complex,r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                mixed_space_topology; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
                TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                IN_REAL_INTERVAL; IN_CBALL_0; REAL_ABS_BOUNDS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mixed_space_topology; COMPACT_IN_CROSS;
              COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
              REAL_COMPACT_INTERVAL; COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]);;

(* Copy of ADH_L198_MIXSC, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_MIXSC =
  let SCR = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  prove
   (`!k:A ring. number_field k ==> second_countable (mixed_space_topology k)`,
    X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[mixed_space_topology] THEN MATCH_MP_TAC
      SECOND_COUNTABLE_PROD_TOPOLOGY THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; SCR; SECOND_COUNTABLE_EUCLIDEAN]);;

(* Copy of ADH_L198_MIXTOP, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_MIXTOP =
  let TRR = prove
   (`topological_ring real_ring euclideanreal`,
    REWRITE_TAC[topological_ring; TOPSPACE_EUCLIDEANREAL;
                REAL_RING_CLAUSES] THEN
    MP_TAC(ISPECL [`euclideanreal`; `\x:real. x`] CONTINUOUS_MAP_REAL_NEG)
      THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
    (MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
     MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]) in
  prove
   (`!k:A ring. topological_ring (mixed_space_ring k) (mixed_space_topology
     k)`,
    GEN_TAC THEN REWRITE_TAC[mixed_space_ring; mixed_space_topology] THEN
    MATCH_MP_TAC TOPOLOGICAL_RING_PROD_RING THEN CONJ_TAC THEN
    MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN
    REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; TRR]);;

(* Copy of ADH_L198_RMUL, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_RMUL = prove
 (`!(r:A ring) top a.
     topological_ring r top /\ ring_unit r a
     ==> group_automorphism (ring_additive_group r) (ring_mul r a) /\
         homeomorphic_map (top,top) (ring_mul r a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ring_inv r a IN ring_carrier r /\
                ring_mul r (ring_inv r a) a = ring_1 r /\
                ring_mul r a (ring_inv r a) = ring_1 r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
     ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_automorphism; group_isomorphism] THEN
    EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; RING_ADDITIVE_GROUP]
      THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO;
                 RING_MUL_RNEG; RING_ADD_LDISTRIB; RING_MUL_ASSOC;
                   RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = ring_carrier (r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
  SUBGOAL_THEN `!b:A. b IN ring_carrier r ==> continuous_map (top,top)
    (ring_mul r b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x.
      (b,x))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID; ETA_AX]
       THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
      ASM_MESON_TAC[topological_ring]];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]);;

(* Copy of ADH_L198_SCALE, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_SCALE = prove
 (`!(k:A ring) m r s.
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
       (mixed_space_topology k) m /\
     &0 < r /\ s IN measure_sets m
     ==> IMAGE (ring_mul (mixed_space_ring k)
                 (RESTRICTION (real_infinite_places k) (\v. r),
                  RESTRICTION (complex_infinite_places k) (\v. Cx r))) s IN
                    measure_sets m /\
         measure_value m (IMAGE (ring_mul (mixed_space_ring k)
                 (RESTRICTION (real_infinite_places k) (\v. r),
                  RESTRICTION (complex_infinite_places k) (\v. Cx r))) s) =
         r pow (CARD(real_infinite_places k) + 2 *
           CARD(complex_infinite_places k)) *
         measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `w:((A->real)->real)#((A->real)->complex) =
    (RESTRICTION (real_infinite_places (k:A ring)) (\v. r),
     RESTRICTION (complex_infinite_places k) (\v. Cx r))` THEN
  SUBGOAL_THEN `ring_unit (mixed_space_ring (k:A ring)) w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[mixed_space_ring; RING_UNIT_PROD_RING;
      RING_UNIT_PRODUCT_RING] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION] THEN
    REWRITE_TAC[ring_unit; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV]
      THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [EXISTS_TAC `inv r:real` THEN ASM_SIMP_TAC[REAL_MUL_RINV;
       REAL_LT_IMP_NZ];
      EXISTS_TAC `Cx(inv r)` THEN
      ASM_SIMP_TAC[GSYM CX_MUL; REAL_MUL_RINV; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mixed_space_ring (k:A ring)`; `mixed_space_topology (k:A
    ring)`;
                 `w:((A->real)->real)#((A->real)->complex)`] APSB_ADH_L198_RMUL)
                   THEN
  ASM_REWRITE_TAC[APSB_ADH_L198_MIXTOP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group(mixed_space_ring (k:A ring))`;
                 `mixed_space_topology (k:A ring)`;
                 `m:(((A->real)->real)#((A->real)->complex))measure_space`;
                 `ring_mul (mixed_space_ring (k:A ring)) w`] HAAR_MODULUS)
                   THEN
  ASM_SIMP_TAC[APSB_ADH_L198_MIXSC; HAAR_MODULUS_MIXED_SPACE_MUL] THEN
  DISCH_THEN(MP_TAC o SPEC
    `s:(((A->real)->real)#((A->real)->complex))->bool` o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[FST; SND]
    THEN
  SUBGOAL_THEN
   `product (real_infinite_places (k:A ring))
      (\v. abs(RESTRICTION (real_infinite_places k) (\v. r) v)) =
    product (real_infinite_places k) (\v. r) /\
    product (complex_infinite_places k)
      (\v. norm(RESTRICTION (complex_infinite_places k) (\v. Cx r) v) pow 2) =
    product (complex_infinite_places k) (\v. r pow 2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_REFL; REAL_LT_IMP_LE;
                 REAL_POW2_ABS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CONST] THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_POW]);;

(* Copy of ADH_L198_BOXMEAS, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_BOXMEAS = prove
 (`!(k:A ring) m r.
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
       (mixed_space_topology k) m /\
     &0 < r
     ==> {y | y IN topspace(mixed_space_topology k) /\
              (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
              (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)}
         IN measure_finite m /\
         measure_value m
          {y | y IN topspace(mixed_space_topology k) /\
               (!v. v IN real_infinite_places k ==> abs(FST y v) <= r) /\
               (!w. w IN complex_infinite_places k ==> norm(SND y w) <= r)} =
         r pow (CARD(real_infinite_places k) + 2 *
           CARD(complex_infinite_places k)) *
         measure_value m
          {y | y IN topspace(mixed_space_topology k) /\
               (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
               (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(r:real) = r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `radon_measure (mixed_space_topology (k:A ring)) m`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {y | y IN topspace(mixed_space_topology (k:A ring)) /\
             (!v. v IN real_infinite_places k ==> abs(FST y v) <= t) /\
             (!w. w IN complex_infinite_places k ==> norm(SND y w) <= t)}
        IN measure_finite m` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(prove
     (`!top (m:C measure_space) s.
         radon_measure top m /\ compact_in top s ==> s IN measure_finite m`,
      SIMP_TAC[radon_measure])) THEN
    EXISTS_TAC `mixed_space_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[APSB_ADH_L198_BOXCPT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:(((A->real)->real)#((A->real)->complex))measure_space`;
     `r:real`; `{y | y IN topspace(mixed_space_topology (k:A ring)) /\
               (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
               (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}`]
     APSB_ADH_L198_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mul (mixed_space_ring (k:A ring))
      (RESTRICTION (real_infinite_places k) (\v. r),
       RESTRICTION (complex_infinite_places k) (\v. Cx r)) =
    (\y. RESTRICTION (real_infinite_places k) (\v. r * FST y v),
         RESTRICTION (complex_infinite_places k) (\v. Cx r * SND y v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; mixed_space_ring; PROD_RING;
                PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                  PAIR_EQ] THEN
    SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
    EXISTS_PAIR_THM;
              PAIR_EQ; mixed_space_topology; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                o_THM;
              TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`x:(A->real)->real`; `y:(A->real)->complex`] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION (real_infinite_places (k:A ring)) (\v. inv(r:real) * x v)`;
      `RESTRICTION (complex_infinite_places (k:A ring)) (\v. Cx(inv r) * y
        v)`] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RESTRICTION; FUN_EQ_THM; REAL_ABS_MUL; COMPLEX_NORM_MUL;
                 COMPLEX_NORM_CX; REAL_ABS_INV; COMPLEX_MUL_ASSOC; GSYM
                   CX_MUL;
                 REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID;
                 COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `z:A->real` THEN COND_CASES_TAC THEN
       ASM_SIMP_TAC[];
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]];
    STRIP_TAC THEN ASM_REWRITE_TAC[REWRITE_RULE[IN]
      RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; REAL_ABS_MUL; COMPLEX_NORM_MUL;
      COMPLEX_NORM_CX] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* Copy of ADH_L198_GEO, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_GEO = prove
 (`!X C M n j.
     &0 <= X /\ &0 <= M /\ (&1 + M) pow n * X <= C /\ &2 pow j <= &2 * (&1 +
       M)
     ==> X <= abs C * &2 pow n * inv(&2 pow n) pow j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_POW_INV; REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[GSYM REAL_POW_POW; REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `&0 < ((&2:real) pow j) pow n` ASSUME_TAC THENL
  [SIMP_TAC[REAL_POW_LT; REAL_LT_POW2]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(X:real) * (&2 * (&1 + M)) pow
    n` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
   REWRITE_TAC[REAL_POW_MUL] THEN
   SUBGOAL_THEN `(X:real) * &2 pow n * (&1 + M) pow n = &2 pow n * ((&1 + M)
     pow n * X) /\
                 abs(C:real) * &2 pow n = &2 pow n * abs C` (CONJUNCTS_THEN
                   SUBST1_TAC) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [SIMP_TAC[REAL_POW_LE; REAL_POS]; ASM_REAL_ARITH_TAC]]);;

(* Copy of ADH_L198_MEAS, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_MEAS = prove
 (`!(top:A topology) m (q:A->real^N).
     radon_measure top m /\ continuous_map (top,euclidean) q
     ==> measure_measurable m q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
  STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
    OPEN_IN]);;

(* Copy of ADH_L198_POW2, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_POW2 = prove
 (`!x:real. &0 <= x ==> ?j. x <= &2 pow j /\ &2 pow j <= &2 * (&1 + x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `&1 + (x:real)` REAL_ARCH_POW2) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `j:num` THEN
  DISJ_CASES_TAC(SPEC `j:num` num_CASES) THENL
  [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real_pow])
    THEN
   ASM_REAL_ARITH_TAC;
   FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN REWRITE_TAC[LT; real_pow] THEN
   ASM_REAL_ARITH_TAC]);;

(* Copy of ADH_L198_PLACES, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_PLACES = prove
 (`!k:A ring. number_field k
     ==> ~(real_infinite_places k UNION complex_infinite_places k = {})`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[complex_infinite_places] THEN
  SIMP_TAC[SET_RULE `(s:B->bool) SUBSET t ==> s UNION (t DIFF s) = t`;
           REAL_COMPLEX_INFINITE_PLACES_SUBSET] THEN
  REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY]);;

(* Copy of ADH_L198_SUPF, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_SUPF = prove
 (`!(k:A ring) (y:((A->real)->real)#((A->real)->complex)).
     number_field k
     ==> &0 <= sup({abs(FST y v) | v IN real_infinite_places k} UNION
                   {norm(SND y w) | w IN complex_infinite_places k}) /\
         (!v. v IN real_infinite_places k
              ==> abs(FST y v) <= sup({abs(FST y v) | v IN
                real_infinite_places k} UNION
                                      {norm(SND y w) | w IN
                                        complex_infinite_places k})) /\
         (!w. w IN complex_infinite_places k
              ==> norm(SND y w) <= sup({abs(FST y v) | v IN
                real_infinite_places k} UNION
                                       {norm(SND y w) | w IN
                                         complex_infinite_places k}))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(real_infinite_places (k:A ring)) /\
    FINITE(complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[complex_infinite_places] THEN
   ASM_MESON_TAC[FINITE_INFINITE_PLACES; FINITE_SUBSET; FINITE_DIFF;
                 REAL_COMPLEX_INFINITE_PLACES_SUBSET];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE({abs(FST (y:((A->real)->real)#((A->real)->complex)) v) | v IN
     real_infinite_places (k:A ring)} UNION
           {norm(SND y w) | w IN complex_infinite_places k}) /\
    ~({abs(FST y v) | v IN real_infinite_places k} UNION
      {norm(SND y w) | w IN complex_infinite_places k} = {})`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
    MP_TAC(ISPEC `k:A ring` APSB_ADH_L198_PLACES) THEN ASM_REWRITE_TAC[] THEN
      SET_TAC[]];
   ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_SUP_FINITE] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  MP_TAC(ISPEC `k:A ring` APSB_ADH_L198_PLACES) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_UNION] THEN
  MESON_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE]);;

(* Copy of ADH_L198_TERM, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_TERM = prove
 (`!(f:num->real) j. (!i. &0 <= f i) /\ real_summable (from 0) f
     ==> f j <= real_infsum (from 0) f`,
  (* Multivariate/realanalysis.ml *)
  ACCEPT_TAC REAL_TERM_LE_INFSUM);;

(* Copy of ADH_L198_MIXINT, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_ADH_L198_MIXINT = prove
 (`!(k:A ring) m (G:((A->real)->real)#((A->real)->complex)->complex) n C.
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
       (mixed_space_topology k) m /\
     continuous_map (mixed_space_topology k,euclidean) G /\
     CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
     (!y. y IN topspace(mixed_space_topology k)
          ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                        {norm(SND y w) | w IN complex_infinite_places k}))
              pow n * norm(G y) <= C)
     ==> measure_integrable m G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dec")))))
     THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
    THEN
  MP_TAC(GEN `j:num` (ISPECL [`k:A ring`;
    `m:(((A->real)->real)#((A->real)->complex))measure_space`;
                              `(&2:real) pow j`] APSB_ADH_L198_BOXMEAS)) THEN
  ASM_REWRITE_TAC[REAL_LT_POW2] THEN
  ABBREV_TAC `d = CARD(real_infinite_places (k:A ring)) + 2 *
    CARD(complex_infinite_places k)` THEN
  ABBREV_TAC `b = measure_value
    (m:(((A->real)->real)#((A->real)->complex))measure_space)
     {y | y IN topspace(mixed_space_topology (k:A ring)) /\
          (!v. v IN real_infinite_places k ==> abs(FST y v) <= &1) /\
          (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &1)}` THEN
  REPEAT DISCH_TAC THEN
(*STEP*)
  SUBGOAL_THEN `!j. &0 <= abs C * &2 pow n * inv(&2 pow n) pow j` ASSUME_TAC
    THENL
  [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
   MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
   REWRITE_TAC[REAL_LE_INV_EQ] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
     REAL_ARITH_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (&2:real) pow n` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`0`; `n:num`; `&2:real`] REAL_POW_MONO_LT) THEN
   ANTS_TAC THENL [CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
     REWRITE_TAC[real_pow]];
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN
   `!j. measure_real_integrable m
         (\y:((A->real)->real)#((A->real)->complex).
            (abs C * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
              <= &2 pow j) /\
                (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0)) /\
        measure_real_integral m
         (\y. (abs C * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN real_infinite_places k ==> abs(FST y v) <= &2 pow
              j) /\
                (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0)) =
        (abs C * &2 pow n * b) * (&2 pow d * inv(&2 pow n)) pow j`
  ASSUME_TAC THENL
  [GEN_TAC THEN
   MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
     `\y:((A->real)->real)#((A->real)->complex).
        (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v) <= &2 pow
          j) /\
        (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2 pow j)`;
     `abs(C:real) * &2 pow n * inv(&2 pow n) pow j`]
       MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   SUBGOAL_THEN `((&2:real) pow j) pow d = (&2 pow d) pow j` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN
   `!y:((A->real)->real)#((A->real)->complex).
      real_summable (from 0)
       (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
              <= &2 pow j) /\
                (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0))`
  ASSUME_TAC THENL
  [GEN_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
   EXISTS_TAC `\j. abs(C:real) * &2 pow n * inv(&2 pow n) pow j` THEN
     CONJ_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
    MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
    REWRITE_TAC[REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ABS_0] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x <= x`]];
   ALL_TAC] THEN
(*STEP*)
  MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
    `\j:num (y:((A->real)->real)#((A->real)->complex)).
        (abs C * &2 pow n * inv(&2 pow n) pow j) *
        (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v) <= &2
          pow j) /\
            (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2 pow j)
         then &1 else &0)`] MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
    SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_LT_POW2; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_POW_MONO_LT THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
   DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
(*STEP*)
  SUBGOAL_THEN `measure_measurable m
    (G:((A->real)->real)#((A->real)->complex)->complex)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC APSB_ADH_L198_MEAS THEN EXISTS_TAC `mixed_space_topology (k:A
    ring)` THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN
   `!y. y IN topspace(mixed_space_topology (k:A ring))
        ==> norm((G:((A->real)->real)#((A->real)->complex)->complex) y) <=
            real_infsum (from 0)
             (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
                  (if (!v. v IN real_infinite_places k ==> abs(FST y v) <=
                    &2 pow j) /\
                      (!w. w IN complex_infinite_places k ==> norm(SND y w)
                        <= &2 pow j)
                   then &1 else &0))`
  ASSUME_TAC THENL
  [X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
   USE_THEN "dec" (MP_TAC o SPEC `y:((A->real)->real)#((A->real)->complex)`)
     THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `y:((A->real)->real)#((A->real)->complex)`]
     APSB_ADH_L198_SUPF) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ABBREV_TAC `M = sup({abs(FST (y:((A->real)->real)#((A->real)->complex))
     v) |
                        v IN real_infinite_places (k:A ring)} UNION
                       {norm(SND y w) | w IN complex_infinite_places k})` THEN
   STRIP_TAC THEN DISCH_TAC THEN
   MP_TAC(SPEC `M:real` APSB_ADH_L198_POW2) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `(abs C * &2 pow n * inv(&2 pow n) pow j) *
               (if (!v. v IN real_infinite_places (k:A ring) ==>
                        abs(FST (y:((A->real)->real)#((A->real)->complex))
                          v) <= &2 pow j) /\
                   (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                     &2 pow j)
                then &1 else &0)` THEN
   CONJ_TAC THENL
   [SUBGOAL_THEN `(!v. v IN real_infinite_places (k:A ring) ==>
                       abs(FST (y:((A->real)->real)#((A->real)->complex)) v)
                         <= &2 pow j) /\
                  (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                    &2 pow j)`
    (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THENL
    [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
    MATCH_MP_TAC APSB_ADH_L198_GEO THEN EXISTS_TAC `M:real` THEN
      ASM_REWRITE_TAC[NORM_POS_LE];
    MP_TAC(ISPECL [`\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
               (if (!v. v IN real_infinite_places (k:A ring) ==>
                        abs(FST (y:((A->real)->real)#((A->real)->complex))
                          v) <= &2 pow j) /\
                   (!w. w IN complex_infinite_places k ==> norm(SND y w) <=
                     &2 pow j)
                then &1 else &0)`; `j:num`] APSB_ADH_L198_TERM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC];
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN `measure_real_integrable m
                 (\y.
                   norm((G:((A->real)->real)#((A->real)->complex)->complex)
                     y))`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
     `\y. norm((G:((A->real)->real)#((A->real)->complex)->complex) y)`;
     `\y:((A->real)->real)#((A->real)->complex). real_infsum (from 0)
       (\j. (abs C * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN real_infinite_places (k:A ring) ==> abs(FST y v)
              <= &2 pow j) /\
                (!w. w IN complex_infinite_places k ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0))`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
   ASM_SIMP_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `lift o (\y.
     norm((G:((A->real)->real)#((A->real)->complex)->complex) y)) =
                  (lift o (norm:complex->real)) o G` SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
    SIMP_TAC[]];
   ALL_TAC] THEN
(*STEP*)
  REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:(((A->real)->real)#((A->real)->complex))measure_space`;
                 `G:((A->real)->real)#((A->real)->complex)->complex`; `i:num`]
         MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `lift o (\x.
    (G:((A->real)->real)#((A->real)->complex)->complex) x$i) =
                (\v:complex. lift(v$i)) o G` SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
    THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
    REWRITE_TAC[LINEAR_LIFT_COMPONENT]);;

(* Copy of AP_LINE_BOUND, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_LINE_BOUND = prove
 (`!(f:real^1->real^2) f' b.
     (!t. (f has_vector_derivative f' t) (at t)) /\ (!t. norm(f' t) <= b)
     ==> !s t. norm(f t - f s) <= b * norm(t - s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->real^2`; `\t h. drop h % (f':real^1->real^2) t`;
                 `(:real^1)`; `b:real`] DIFFERENTIABLE_BOUND) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM has_vector_derivative];
      X_GEN_TAC `t:real^1` THEN
      MP_TAC(ISPEC `\h:real^1. drop h % (f':real^1->real^2) t` ONORM) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN BETA_TAC THEN
        REWRITE_TAC[NORM_MUL; NORM_REAL; GSYM drop] THEN
        GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]];
    DISCH_THEN(fun th -> REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC th)]);;

(* Copy of AP_MIXED_LINE, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_MIXED_LINE = prove
 (`!(k:A ring) (d:(((A->real)->real)#((A->real)->complex))list->
                  ((A->real)->real)#((A->real)->complex)->complex) e x b.
     (!l e x. e IN ring_carrier(mixed_space_ring k) /\
              x IN ring_carrier(mixed_space_ring k)
              ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION (complex_infinite_places k)
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     e IN ring_carrier(mixed_space_ring k) /\
     x IN ring_carrier(mixed_space_ring k) /\
     (!z. z IN ring_carrier(mixed_space_ring k) ==> norm(d [e] z) <= b)
     ==> !t. norm(d [] (RESTRICTION (real_infinite_places k)
                          (\v. FST x v + t * FST e v),
                        RESTRICTION (complex_infinite_places k)
                          (\v. SND x v + Cx t * SND e v)) - d [] x)
             <= b * abs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = \t. (RESTRICTION (real_infinite_places k)
               (\v. FST (x:((A->real)->real)#((A->real)->complex)) v +
                    t * FST (e:((A->real)->real)#((A->real)->complex)) v),
             RESTRICTION (complex_infinite_places k)
               (\v. SND x v + Cx t * SND e v))` THEN
  SUBGOAL_THEN `!t. (P:real->((A->real)->real)#((A->real)->complex)) t IN
                    ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:real->((A->real)->real)#((A->real)->complex)) (&0) = x`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID; ETA_AX] THEN
    UNDISCH_TAC `(x:((A->real)->real)#((A->real)->complex)) IN
                 ring_carrier(mixed_space_ring k)` THEN
    SPEC_TAC(`x:((A->real)->real)#((A->real)->complex)`,
             `x:((A->real)->real)#((A->real)->complex)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV] THEN
    SIMP_TAC[RESTRICTION_FIXPOINT; IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t0. ((\t. (d:(((A->real)->real)#((A->real)->complex))list->
                 ((A->real)->real)#((A->real)->complex)->complex) []
                   ((P:real->((A->real)->real)#((A->real)->complex))
                      (drop t))) has_vector_derivative
          d [e] (P(drop t0))) (at t0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t0:real^1` THEN
    MP_TAC(ISPECL
     [`\t:real^1. t - t0`;
      `\s:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                 ((A->real)->real)#((A->real)->complex)->complex) []
                   ((P:real->((A->real)->real)#((A->real)->complex))
                         (drop t0 + drop s)):complex`;
      `vec 1:real^1`;
      `(d:(((A->real)->real)#((A->real)->complex))list->
                 ((A->real)->real)#((A->real)->complex)->complex) [e]
      ((P:real->((A->real)->real)#((A->real)->complex)) (drop t0)):complex`;
      `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
                REAL_SUB_ADD2] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                     `vec 0:real^1`; `at(t0:real^1)`]
             HAS_VECTOR_DERIVATIVE_SUB) THEN
      BETA_TAC THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                  VECTOR_SUB_RZERO];
      FIRST_ASSUM(MP_TAC o SPECL
       [`[]:(((A->real)->real)#((A->real)->complex))list`;
        `e:((A->real)->real)#((A->real)->complex)`;
        `(P:real->((A->real)->real)#((A->real)->complex))(drop t0)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
        THEN
      ABS_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[FST; SND; PAIR_EQ; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; CX_ADD] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN
  MP_TAC(ISPECL
   [`\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                 ((A->real)->real)#((A->real)->complex)->complex) []
                   ((P:real->((A->real)->real)#((A->real)->complex))
                       (drop t)):complex`;
    `\t:real^1. (d:(((A->real)->real)#((A->real)->complex))list->
                 ((A->real)->real)#((A->real)->complex)->complex) [e]
                   ((P:real->((A->real)->real)#((A->real)->complex))
                        (drop t)):complex`; `b:real`] APSB_AP_LINE_BOUND) THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `lift t`]) THEN
  ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_SUB_RZERO; NORM_LIFT] THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[]);;

(* Copy of AP_MIXED_STEP, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_MIXED_STEP = prove
 (`!(k:A ring)
   (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
     real)->complex)->complex)) B w0 w1 v.
     (!l e x. e IN ring_carrier(mixed_space_ring k) /\
              x IN ring_carrier(mixed_space_ring k)
              ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION (complex_infinite_places k)
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l v x. x IN ring_carrier(mixed_space_ring k) /\
              (v IN real_infinite_places k \/ v IN complex_infinite_places k)
              ==> norm(d l x) <= B l v) /\
     w0 IN ring_carrier(mixed_space_ring k) /\ w1 IN
       ring_carrier(mixed_space_ring k) /\
     (v IN real_infinite_places k \/ v IN complex_infinite_places k) /\
     (!u. ~(u = v) ==> FST w1 u = FST w0 u /\ SND w1 u = SND w0 u)
     ==> norm(d [] w1 - d [] w0) <=
         B [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else
           &0),
            RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v * abs(FST
              w1 v - FST w0 v) +
         B [(RESTRICTION (real_infinite_places k) (\u. &0),
            RESTRICTION (complex_infinite_places k) (\u. if u = v then Cx(&1)
              else Cx(&0)))] v * abs(Re(SND w1 v - SND w0 v)) +
         B [(RESTRICTION (real_infinite_places k) (\u. &0),
            RESTRICTION (complex_infinite_places k) (\u. if u = v then ii else
              Cx(&0)))] v * abs(Im(SND w1 v - SND w0 v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `e1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
    (real_infinite_places k) (\u. if u = v then &1 else &0),
            RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))` THEN
  ABBREV_TAC `e2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
    (real_infinite_places k) (\u. &0),
            RESTRICTION (complex_infinite_places k) (\u. if u = v then Cx(&1)
              else Cx(&0)))` THEN
  ABBREV_TAC `e3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
    (real_infinite_places k) (\u. &0),
            RESTRICTION (complex_infinite_places k) (\u. if u = v then ii else
              Cx(&0)))` THEN
  ABBREV_TAC `u1:((A->real)->real)#((A->real)->complex) = (RESTRICTION
    (real_infinite_places k) (\u. FST
      (w0:((A->real)->real)#((A->real)->complex)) u + (FST
        (w1:((A->real)->real)#((A->real)->complex)) v - FST
          (w0:((A->real)->real)#((A->real)->complex)) v) * FST
            (e1:((A->real)->real)#((A->real)->complex)) u),
  RESTRICTION (complex_infinite_places k) (\u. SND
    (w0:((A->real)->real)#((A->real)->complex)) u + Cx(FST
      (w1:((A->real)->real)#((A->real)->complex)) v - FST
        (w0:((A->real)->real)#((A->real)->complex)) v) * SND
          (e1:((A->real)->real)#((A->real)->complex)) u))` THEN
  ABBREV_TAC `u2:((A->real)->real)#((A->real)->complex) = (RESTRICTION
    (real_infinite_places k) (\u. FST
      (u1:((A->real)->real)#((A->real)->complex)) u + (Re(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
            (e2:((A->real)->real)#((A->real)->complex)) u),
  RESTRICTION (complex_infinite_places k) (\u. SND
    (u1:((A->real)->real)#((A->real)->complex)) u + Cx(Re(SND
      (w1:((A->real)->real)#((A->real)->complex)) v - SND
        (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
          (e2:((A->real)->real)#((A->real)->complex)) u))` THEN
  ABBREV_TAC `u3:((A->real)->real)#((A->real)->complex) = (RESTRICTION
    (real_infinite_places k) (\u. FST
      (u2:((A->real)->real)#((A->real)->complex)) u + (Im(SND
        (w1:((A->real)->real)#((A->real)->complex)) v - SND
          (w0:((A->real)->real)#((A->real)->complex)) v)) * FST
            (e3:((A->real)->real)#((A->real)->complex)) u),
  RESTRICTION (complex_infinite_places k) (\u. SND
    (u2:((A->real)->real)#((A->real)->complex)) u + Cx(Im(SND
      (w1:((A->real)->real)#((A->real)->complex)) v - SND
        (w0:((A->real)->real)#((A->real)->complex)) v)) * SND
          (e3:((A->real)->real)#((A->real)->complex)) u))` THEN
  SUBGOAL_THEN `(e1:((A->real)->real)#((A->real)->complex)) IN
    ring_carrier(mixed_space_ring k) /\
      (e2:((A->real)->real)#((A->real)->complex)) IN
        ring_carrier(mixed_space_ring k) /\
                (e3:((A->real)->real)#((A->real)->complex)) IN
                  ring_carrier(mixed_space_ring k) /\
                    (u1:((A->real)->real)#((A->real)->complex)) IN
                      ring_carrier(mixed_space_ring k) /\
                (u2:((A->real)->real)#((A->real)->complex)) IN
                  ring_carrier(mixed_space_ring k) /\
                    (u3:((A->real)->real)#((A->real)->complex)) IN
                      ring_carrier(mixed_space_ring k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e1";"e2";"e3";"u1";"u2";"u3"] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u3:((A->real)->real)#((A->real)->complex)) = w1`
    SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(w1:((A->real)->real)#((A->real)->complex)) IN
     ring_carrier(mixed_space_ring k)` THEN
    UNDISCH_TAC `!u. ~(u = v) ==> FST
      (w1:((A->real)->real)#((A->real)->complex)) u = FST
        (w0:((A->real)->real)#((A->real)->complex)) u /\
                                  SND w1 u = SND w0 u` THEN
    MAP_EVERY EXPAND_TAC ["u3";"u2";"u1";"e1";"e2";"e3"] THEN
    SPEC_TAC(`w1:((A->real)->real)#((A->real)->complex)`,`w1:((A->real)->
      real)#((A->real)->complex)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN SIMP_TAC[RESTRICTION] THEN
    X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
    ASM_CASES_TAC `u:A->real = v` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                IM_MUL_CX; RE_II; IM_II; RE_SUB; IM_SUB] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
      real)->complex)->complex))`;
        `e1:((A->real)->real)#((A->real)->complex)`;
          `w0:((A->real)->real)#((A->real)->complex)`;
                 `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                   real) [e1] v`] APSB_AP_MIXED_LINE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `FST
    (w1:((A->real)->real)#((A->real)->complex)) v - FST
      (w0:((A->real)->real)#((A->real)->complex)) v`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
      real)->complex)->complex))`;
        `e2:((A->real)->real)#((A->real)->complex)`;
          `u1:((A->real)->real)#((A->real)->complex)`;
                 `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                   real) [e2] v`] APSB_AP_MIXED_LINE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Re(SND
    (w1:((A->real)->real)#((A->real)->complex)) v - SND
      (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
      real)->complex)->complex))`;
        `e3:((A->real)->real)#((A->real)->complex)`;
          `u2:((A->real)->real)#((A->real)->complex)`;
                 `(B:(((A->real)->real)#((A->real)->complex))list->(A->real)->
                   real) [e3] v`] APSB_AP_MIXED_LINE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Im(SND
    (w1:((A->real)->real)#((A->real)->complex)) v - SND
      (w0:((A->real)->real)#((A->real)->complex)) v)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SMT_TAC[NORM_ARITH
   `!a b c x:real^2 w y z.
      norm(a - x) <= w /\ norm(b - a) <= y /\ norm(c - b) <= z
      ==> norm(c - x) <= w + y + z`]);;

(* Copy of AP_MIXED_COORD_INDUCT, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml.                    *)
let APSB_AP_MIXED_COORD_INDUCT = prove
 (`!(k:A ring)
   (d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
     real)->complex)->complex))
       (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
    (x1:(A->real)->real) (x2:(A->real)->complex) y1 y2.
     (!l e x. e IN ring_carrier(mixed_space_ring k) /\
              x IN ring_carrier(mixed_space_ring k)
              ==> ((\t. d l (RESTRICTION (real_infinite_places k)
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION (complex_infinite_places k)
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l v x. x IN ring_carrier(mixed_space_ring k) /\
              (v IN real_infinite_places k \/ v IN complex_infinite_places k)
              ==> norm(d l x) <= B l v) /\
     x1 IN EXTENSIONAL(real_infinite_places k) /\ x2 IN
       EXTENSIONAL(complex_infinite_places k) /\
     y1 IN EXTENSIONAL(real_infinite_places k) /\ y2 IN
       EXTENSIONAL(complex_infinite_places k)
     ==> !s. FINITE s
             ==> s SUBSET (real_infinite_places k UNION
               complex_infinite_places k)
             ==> norm(d [] (RESTRICTION (real_infinite_places k) (\u. if u IN
               s then y1 u else x1 u),
         RESTRICTION (complex_infinite_places k) (\u. if u IN s then y2 u else
           x2 u)) - d [] (x1,x2)) <=
                 sum s (\v. B [(RESTRICTION (real_infinite_places k) (\u. if u
                   = v then &1 else &0),
               RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v *
                 abs(y1 v - x1 v) +
             B [(RESTRICTION (real_infinite_places k) (\u. &0),
               RESTRICTION (complex_infinite_places k) (\u. if u = v then
                 Cx(&1) else Cx(&0)))] v * abs(Re(y2 v - x2 v)) +
             B [(RESTRICTION (real_infinite_places k) (\u. &0),
               RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                 else Cx(&0)))] v * abs(Im(y2 v - x2 v)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; ETA_AX] THEN
    ASM_SIMP_TAC[MESON[RESTRICTION_FIXPOINT]
     `!s (f:B->C). f IN EXTENSIONAL s ==> RESTRICTION s f = f`] THEN
    REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->real`; `s:(A->real)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
      real)->complex)->complex))`;
        `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
    `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN
      (s:(A->real)->bool) then (y1:(A->real)->real) u else x1 u),
         RESTRICTION (complex_infinite_places k) (\u. if u IN
           (s:(A->real)->bool) then (y2:(A->real)->complex) u else x2 u))`;
    `(RESTRICTION (real_infinite_places (k:A ring)) (\u. if u IN (v INSERT
      (s:(A->real)->bool)) then (y1:(A->real)->real) u else x1 u),
         RESTRICTION (complex_infinite_places k) (\u. if u IN (v INSERT
           (s:(A->real)->bool)) then (y2:(A->real)->complex) u else x2 u))`;
             `v:A->real`] APSB_AP_MIXED_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
       REAL_RING_CLAUSES;
                 COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                   IN_ELIM_THM;
                 IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
        REAL_RING_CLAUSES;
                 COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                   IN_ELIM_THM;
                 IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[GSYM IN_UNION];
      X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT]];
    ALL_TAC] THEN
  REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
  SUBGOAL_THEN `(if v IN real_infinite_places k then (y1:(A->real)->real) v
    else ARB) -
                (if v IN real_infinite_places k then x1 v else ARB) = y1 v -
                  x1 v /\
                (if v IN complex_infinite_places k then
                  (y2:(A->real)->complex) v else ARB) -
                (if v IN complex_infinite_places k then x2 v else ARB) = y2 v
                  - x2 v`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SMT_TAC[NORM_ARITH
   `!a b c:real^2 p q. norm(c - b) <= p /\ norm(b - a) <= q
                       ==> norm(c - a) <= p + q`]);;

(* Copy of AP_MIXED_COORD, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_MIXED_COORD = prove
 (`!(k:A ring) g.
     number_field k /\ mixed_schwartz k g
     ==> ?b1 b2 b3.
           !x y. x IN ring_carrier(mixed_space_ring k) /\ y IN
             ring_carrier(mixed_space_ring k)
                 ==> norm(g y - g x) <=
                     sum (real_infinite_places k UNION complex_infinite_places
                       k)
                      (\v. b1 v * abs(FST y v - FST x v) +
                           b2 v * abs(Re(SND y v - SND x v)) +
                           b3 v * abs(Im(SND y v - SND x v)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[mixed_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
      real)->complex)->complex))` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
    FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l v. ?b. !x. x IN ring_carrier(mixed_space_ring k) /\
                    (v IN real_infinite_places k \/ v IN
                      complex_infinite_places k)
                    ==>
                      norm((d:((((A->real)->real)#((A->real)->complex))list->
                        ((A->real)->real)#((A->real)->complex)->complex)) l x)
                          <= b`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:(((A->real)->real)#((A->real)->complex))list`;
     `v:A->real`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`l:(((A->real)->real)#((A->real)->complex))list`; `0`; `v:A->real`])
        THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC
      `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`)]
        THEN
  MAP_EVERY EXISTS_TAC
   [`\v:A->real.
     (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
       [(RESTRICTION (real_infinite_places k) (\u. if u = v then &1 else &0),
                 RESTRICTION (complex_infinite_places k) (\u. Cx(&0)))] v`;
    `\v:A->real.
      (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
        [(RESTRICTION (real_infinite_places k) (\u. &0),
                 RESTRICTION (complex_infinite_places k) (\u. if u = v then
                   Cx(&1) else Cx(&0)))] v`;
    `\v:A->real.
      (B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))
        [(RESTRICTION (real_infinite_places k) (\u. &0),
                 RESTRICTION (complex_infinite_places k) (\u. if u = v then ii
                   else Cx(&0)))] v`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`x1:(A->real)->real`; `x2:(A->real)->complex`;
                       `y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
  REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
              COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product; IN_ELIM_THM;
              IN_UNIV] THEN
  DISCH_THEN(MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM IN]) o
             CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `(d:((((A->real)->real)#((A->real)->complex))list->((A->real)->real)#((A->
      real)->complex)->complex))`;
        `(B:((((A->real)->real)#((A->real)->complex))list->(A->real)->real))`;
                 `x1:(A->real)->real`; `x2:(A->real)->complex`;
                 `y1:(A->real)->real`; `y2:(A->real)->complex`]
         APSB_AP_MIXED_COORD_INDUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `real_infinite_places (k:A ring) UNION complex_infinite_places k`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET_REFL] THEN
  (SUBGOAL_THEN
    `(RESTRICTION (real_infinite_places (k:A ring))
       (\u. if u IN real_infinite_places k UNION complex_infinite_places k
            then (y1:(A->real)->real) u else x1 u),
      RESTRICTION (complex_infinite_places k)
       (\u. if u IN real_infinite_places k UNION complex_infinite_places k
            then (y2:(A->real)->complex) u else x2 u)) = (y1,y2)`
    (fun th -> REWRITE_TAC[th]) THEN
   REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
   MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
    `!(s:B->bool) (f:B->C) g.
       g IN EXTENSIONAL s /\ (!x. x IN s ==> f x = g x)
       ==> RESTRICTION s f = g`) THEN
   ASM_SIMP_TAC[IN_UNION]));;

(* Copy of AP_PROJ_CONT, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_PROJ_CONT = prove
 (`!(s:K->bool) (top:A topology) v.
     ARB IN topspace top
     ==> continuous_map (product_topology s (\v. top),top) (\z. z v)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(v:K) IN s` THENL
   [MP_TAC(ISPECL [`(\v:K. top:A topology)`; `s:K->bool`; `v:K`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `(\z:K->A. ARB:A)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
                REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
    ASM_MESON_TAC[IN]]);;

(* Copy of AP_MIXED_CONTINUOUS, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_MIXED_CONTINUOUS = prove
 (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex).
     number_field k /\ mixed_schwartz k g
     ==> continuous_map (mixed_space_topology k,euclidean) g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP APSB_AP_MIXED_COORD) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(A->real)->real`
   (X_CHOOSE_THEN `b2:(A->real)->real`
    (X_CHOOSE_THEN `b3:(A->real)->real` ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places(k:A ring) UNION complex_infinite_places k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES; FINITE_UNION;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A->real. continuous_map (mixed_space_topology k,euclideanreal)
       (\y:((A->real)->real)#((A->real)->complex). FST y v)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). FST y v) =
                  (\z. z v) o FST` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `product_topology (real_infinite_places(k:A ring)) (\v. euclideanreal)`
       THEN
    REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_FST] THEN
    MATCH_MP_TAC APSB_AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL;
      IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A->real. continuous_map (mixed_space_topology k,euclidean)
       (\y:((A->real)->real)#((A->real)->complex). SND y v)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:((A->real)->real)#((A->real)->complex). SND y v) =
                  (\z. z v) o SND` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `product_topology (complex_infinite_places(k:A ring))
        (\v. (euclidean:(complex)topology))` THEN
    REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC APSB_AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEAN;
      IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A->real x:((A->real)->real)#((A->real)->complex).
      continuous_map (mixed_space_topology k,euclideanreal)
        (\y. (SND y v - SND x v)$1) /\
      continuous_map (mixed_space_topology k,euclideanreal)
        (\y. (SND y v - SND x v)$2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `continuous_map (mixed_space_topology k,euclidean)
       (\y:((A->real)->real)#((A->real)->complex).
          SND y v - SND (x:((A->real)->real)#((A->real)->complex)) v)`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:((A->real)->real)#((A->real)->complex).
      continuous_map (mixed_space_topology k,euclideanreal)
       (\y. sum (real_infinite_places k UNION complex_infinite_places k)
             (\v. b1 v * abs(FST y v - FST x v) +
                  b2 v * abs(Re(SND y v - SND x v)) +
                  b3 v * abs(Im(SND y v - SND x v))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; TOPSPACE_INFINITE_ADELE_MIXED_SPACE]
    THEN
  X_GEN_TAC `x:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  EXISTS_TAC
   `{y | y IN ring_carrier(mixed_space_ring k) /\
         sum (real_infinite_places k UNION complex_infinite_places k)
             (\v. b1 v * abs(FST y v - FST x v) +
                  b2 v * abs(Re(SND y v - SND
                    (x:((A->real)->real)#((A->real)->complex)) v)) +
                  b3 v * abs(Im(SND y v - SND x v))) < r}` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:((A->real)->real)#((A->real)->complex)`)
     THEN
    REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT;
                TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
    SMT_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; COMPLEX_SUB_REFL; RE_CX;
      IM_CX;
                    REAL_ABS_NUM; REAL_MUL_RZERO; REAL_ADD_LID; SUM_0];
    REWRITE_TAC[IN_ELIM_THM; dist] THEN
    X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN POP_ASSUM MP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> b < r ==> a < r`) THEN
    ASM_SIMP_TAC[]]);;

(* Copy of AP_MIXED_DECAY, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_MIXED_DECAY = prove
 (`!(k:A ring) g n.
     number_field k /\ mixed_schwartz k g
     ==> ?C. &0 <= C /\
             !x R. x IN ring_carrier(mixed_space_ring k) /\ &0 <= R /\
                   ((?v. v IN real_infinite_places k /\ R <= abs(FST x v)) \/
                    (?v. v IN complex_infinite_places k /\
                         R <= norm(SND x v)))
                   ==> R pow n * norm(g x) <= C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
   `d:(((A->real)->real)#((A->real)->complex))list->
      ((A->real)->real)#((A->real)->complex)->complex` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`[]:(((A->real)->real)#((A->real)->complex))list`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:(A->real)->real`) THEN
  SUBGOAL_THEN `FINITE(real_infinite_places (k:A ring)) /\
                FINITE(complex_infinite_places k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `sum (real_infinite_places (k:A ring) UNION
                   complex_infinite_places k) (\v. abs((b:(A->real)->real)
                     v))` THEN
  ASM_SIMP_TAC[SUM_POS_LE; REAL_ABS_POS; FINITE_UNION] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((b:(A->real)->real) v)` THEN
  (CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`{v:A->real}`;
      `real_infinite_places (k:A ring) UNION complex_infinite_places k`;
      `\v. abs((b:(A->real)->real) v)`] SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[FINITE_UNION; SUM_SING; REAL_ABS_POS; SING_SUBSET;
      IN_UNION]])
  THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(FST (x:((A->real)->real)#((A->real)->complex)) v) pow n *
                norm((g:((A->real)->real)#((A->real)->complex)->complex) x)`
                  THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:(A->real)->real) v` THEN
      REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(SND (x:((A->real)->real)#((A->real)->complex)) v) pow n *
                norm((g:((A->real)->real)#((A->real)->complex)->complex) x)`
                  THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:(A->real)->real) v` THEN
      REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]]]);;

(* Copy of AP_POW_DECAY_ARITH, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_POW_DECAY_ARITH = prove
 (`!(M:real) a C0 C1 n.
     &0 <= M /\ &0 <= a /\ a <= C0 /\ M pow n * a <= C1 /\ &0 <= C1
     ==> (&1 + M) pow n * a <= &2 pow n * (C0 + C1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 * max (&1) M) pow n * (a:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    ASM_CASES_TAC `(M:real) <= &1` THENL
     [ASM_SIMP_TAC[REAL_ARITH `(M:real) <= &1 ==> max (&1) M = &1`;
       REAL_POW_ONE] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH `~((M:real) <= &1) ==> max (&1) M = M`] THEN
      ASM_REAL_ARITH_TAC]]);;

(* Copy of AP_MIXED_SUP_DECAY, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_AP_MIXED_SUP_DECAY = prove
 (`!(k:A ring) (g:((A->real)->real)#((A->real)->complex)->complex) n.
     number_field k /\ mixed_schwartz k g
     ==> ?C. !y. y IN topspace(mixed_space_topology k)
                 ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k}
                   UNION
                               {norm(SND y w) | w IN complex_infinite_places
                                 k}))
                     pow n * norm(g y) <= C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
  ASM_CASES_TAC
   `real_infinite_places(k:A ring) = {} /\ complex_infinite_places k = {}`
     THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; UNION_EMPTY] THEN
    EXISTS_TAC `(&1 + sup {}) pow n *
                norm((g:((A->real)->real)#((A->real)->complex)->complex)
                       ((\v:A->real. ARB:real),(\v:A->real. ARB:complex)))`
                         THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`y1:(A->real)->real`; `y2:(A->real)->complex`] THEN
    ASM_REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                    cartesian_product; IN_ELIM_THM; NOT_IN_EMPTY;
                    REWRITE_RULE[IN] IN_EXTENSIONAL;
                    REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `y1 = (\v:A->real. ARB:real) /\ y2 = (\v:A->real.
      ARB:complex)`
     (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places(k:A ring)) /\ FINITE(complex_infinite_places
     k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `g:((A->real)->real)#((A->real)->complex)->complex`; `0`]
                APSB_AP_MIXED_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "d0"))) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `g:((A->real)->real)#((A->real)->complex)->complex`; `n:num`]
                APSB_AP_MIXED_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "d1"))) THEN
  EXISTS_TAC `&2 pow n * (C0 + C1:real)` THEN
  X_GEN_TAC `y:((A->real)->real)#((A->real)->complex)` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `{abs(FST (y:((A->real)->real)#((A->real)->complex)) v) |
                 v IN real_infinite_places (k:A ring)} UNION
                {norm(SND y w) | w IN complex_infinite_places k}` SUP_FINITE)
                  THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_UNION; FINITE_IMAGE; EMPTY_UNION;
                 IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC APSB_AP_POW_DECAY_ARITH THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
   [(USE_THEN "d0" (MP_TAC o SPECL
      [`y:((A->real)->real)#((A->real)->complex)`; `&0:real`]) THEN
     REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_SMT_TAC[]);
    (USE_THEN "d1" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_MESON_TAC[REAL_LE_REFL]);
    (USE_THEN "d0" (MP_TAC o SPECL
      [`y:((A->real)->real)#((A->real)->complex)`; `&0:real`]) THEN
     REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_SMT_TAC[]);
    (USE_THEN "d1" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_MESON_TAC[REAL_LE_REFL])]);;

(* Copy of MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE = prove
 (`!(k:A ring) mu g.
   number_field k /\
   haar_measure (ring_additive_group(mixed_space_ring k))
                (mixed_space_topology k) mu /\
   mixed_schwartz k g
   ==> continuous_map (mixed_space_topology k,euclidean) g /\
       measure_integrable mu g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[APSB_AP_MIXED_CONTINUOUS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `g:((A->real)->real)#((A->real)->complex)->complex`;
                 `CARD(real_infinite_places(k:A ring)) + 2 *
                   CARD(complex_infinite_places k) + 1`]
                     APSB_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MATCH_MP_TAC APSB_ADH_L198_MIXINT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `CARD(real_infinite_places(k:A ring)) + 2
    * CARD(complex_infinite_places k) + 1`; `C:real`] THEN
  ASM_SIMP_TAC[APSB_AP_MIXED_CONTINUOUS] THEN ARITH_TAC);;

(* Copy of msi_tr_sum, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_MSI_TR_SUM = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> sum (complex_embeddings k) (\g. Re(z g)) =
         sum (real_infinite_places k) (\v. FST(mixed_space_map k z) v) +
         sum (complex_infinite_places k)
             (\v. &2 * Re(SND(mixed_space_map k z) v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN `FINITE(infinite_places(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[infinite_places; FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\h:A->complex. \y:A. norm(h y)`;
                 `\h:A->complex. Re((z:(A->complex)->complex) h)`;
                 `complex_embeddings(k:A ring)`; `infinite_places(k:A ring)`]
         SUM_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[infinite_places; SUBSET_REFL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `infinite_places(k:A ring) =
    real_infinite_places k UNION complex_infinite_places k /\
    DISJOINT (real_infinite_places k) (complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[complex_infinite_places] THEN
    MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                FINITE(complex_infinite_places(k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION] THEN
  BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[mixed_space_map; RESTRICTION] THEN
  (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
   ABBREV_TAC `s = infinite_place_embedding (k:A ring) v` THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
   ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDINGS])
  THENL
   [SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
     [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[SET_RULE `{a:A->complex,a} = {a}`; SUM_SING];
    SUBGOAL_THEN `~((s:A->complex) IN real_embeddings k)` MP_TAC THENL
     [ASM_MESON_TAC[COMPLEX_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; REAL_ADD_RID] THEN
    SUBGOAL_THEN
     `(z:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj o s)) =
      cnj(z s)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[RE_CNJ] THEN REAL_ARITH_TAC]]);;

(* Copy of msi_psi_inf, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_MSI_PSI_INF = prove
 (`!(k:A ring) psi u w.
     number_field k /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     u IN ring_carrier(infinite_adele_ring k) /\
     w IN ring_carrier(infinite_adele_ring k)
     ==> psi(ring_neg (infinite_adele_ring k)
               (ring_mul (infinite_adele_ring k) u w),
             ring_0 (finite_adele_ring (ring_of_integers k))) =
         cexp(--(Cx(&2 * pi) * ii *
           Cx(sum (real_infinite_places k)
                (\v. FST (mixed_space_map k u) v *
                     FST (mixed_space_map k w) v) +
              sum (complex_infinite_places k)
                (\v. &2 * Re(SND (mixed_space_map k u) v *
                             SND (mixed_space_map k w) v)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_neg (infinite_adele_ring k) (ring_mul (infinite_adele_ring k) u w)
    IN ring_carrier(infinite_adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_neg (infinite_adele_ring k)
     (ring_mul (infinite_adele_ring k) u w):(A->complex)->complex`]
     APSB_MSI_TR_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_RNEG; GSYM CX_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_NEG_ADD; GSYM SUM_NEG] THEN
  BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  (SUBGOAL_THEN `infinite_place_embedding (k:A ring) v IN complex_embeddings
    k`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING;
                   REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
     ALL_TAC] THEN
   REWRITE_TAC[mixed_space_map; INFINITE_ADELE_RING] THEN
   ASM_REWRITE_TAC[RESTRICTION])
  THENL
   [SUBGOAL_THEN `infinite_place_embedding (k:A ring) v IN real_embeddings k`
    MP_TAC THENL [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cnj((u:(A->complex)->complex) (infinite_place_embedding k v)) =
      u(infinite_place_embedding k v) /\
      cnj((w:(A->complex)->complex) (infinite_place_embedding k v)) =
      w(infinite_place_embedding k v)`
    MP_TAC THENL
     [UNDISCH_TAC `u IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      UNDISCH_TAC `w IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_EQ; cnj; complex_mul; complex_neg; RE; IM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `Im((u:(A->complex)->complex) (infinite_place_embedding k v)) = &0`
    SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REWRITE_TAC[complex_neg; RE] THEN REAL_ARITH_TAC]);;

(* Copy of msi_mu_haar, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_MSI_MU_HAAR = prove
 (`!(k:A ring) mi.
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> haar_measure (ring_additive_group(mixed_space_ring k))
                      (mixed_space_topology k)
           (pushforward_measure (mixed_space_map k)
                                (ring_carrier(mixed_space_ring k)) mi)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(mixed_space_ring (k:A ring)) =
    group_carrier(ring_additive_group(mixed_space_ring k))`
  SUBST1_TAC THENL [REWRITE_TAC[RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`ring_additive_group(infinite_adele_ring (k:A ring))`;
    `infinite_adele_topology (k:A ring)`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `ring_isomorphism (infinite_adele_ring k,mixed_space_ring k)
                     (mixed_space_map (k:A ring))` THEN
  REWRITE_TAC[ring_isomorphism; group_isomorphism; ring_isomorphisms;
              group_isomorphisms] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  SMT_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP]);;

(* Copy of msi_ft_push, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_MSI_FT_PUSH = prove
 (`!(k:A ring) psi mi g u.
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     u IN ring_carrier(infinite_adele_ring k)
     ==> measure_integral mi
          (\v. psi(ring_neg (infinite_adele_ring k)
                     (ring_mul (infinite_adele_ring k) v u),
                   ring_0 (finite_adele_ring (ring_of_integers k))) *
               g(mixed_space_map k v)) =
         measure_integral
          (pushforward_measure (mixed_space_map k)
                               (ring_carrier(mixed_space_ring k)) mi)
          (\z. cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum (real_infinite_places k)
                      (\v. FST z v * FST (mixed_space_map k u) v) +
                    sum (complex_infinite_places k)
                      (\v. &2 * Re(SND z v * SND (mixed_space_map k u) v)))))
               * g z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
    ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (ring_additive_group(infinite_adele_ring (k:A
     ring)))
                  (infinite_adele_topology k) mi` THEN
    SIMP_TAC[haar_measure; radon_measure;
      TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
    ALL_TAC] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                 `ring_carrier(mixed_space_ring (k:A ring))`;
                 `mi:((A->complex)->complex)measure_space`; rand(rhs w)]
         MEASURE_INTEGRAL_PUSHFORWARD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:B->real^2) g. (!x. x IN measure_carrier m ==> f x = g x)
          ==> measure_integral m f = measure_integral m g`) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `v:(A->complex)->complex` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC APSB_MSI_PSI_INF THEN
  ASM_REWRITE_TAC[]);;

(* Copy of msi_ms_comp, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_MSI_MS_COMP = prove
 (`!(k:A ring) mi (g:((A->real)->real)#((A->real)->complex)->complex).
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     mixed_schwartz k g
     ==> continuous_map (infinite_adele_topology k,euclidean)
                        (\u. g(mixed_space_map k u)) /\
         measure_integrable mi (\u. g(mixed_space_map k u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\u. (g:((A->real)->real)#((A->real)->complex)->complex)
                       (mixed_space_map k u)) = g o mixed_space_map k`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `pushforward_measure (mixed_space_map (k:A ring))
                    (ring_carrier(mixed_space_ring k)) mi`;
                 `g:((A->real)->real)#((A->real)->complex)->complex`]
         APSB_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
  ASM_SIMP_TAC[APSB_MSI_MU_HAAR] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `mixed_space_topology (k:A ring)` THEN
    ASM_MESON_TAC[CONTINUOUS_MAP_MIXED_SPACE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
    ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (ring_additive_group(infinite_adele_ring (k:A
     ring)))
                  (infinite_adele_topology k) mi` THEN
    SIMP_TAC[haar_measure; radon_measure;
      TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                 `ring_carrier(mixed_space_ring (k:A ring))`;
                 `mi:((A->complex)->complex)measure_space`;
                 `g:((A->real)->real)#((A->real)->complex)->complex`]
         MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* Copy of msi_pt_inner, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_MSI_PT_INNER = prove
 (`!(k:A ring) m mi nu psi.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g)))))
     ==> ?c. &0 < c /\
             !g h w.
               mixed_schwartz k g /\
               schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h
                 /\
               w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         g(mixed_space_map k (FST v)) * h(SND v)) =
                   Cx c *
                   measure_integral
                    (pushforward_measure (mixed_space_map k)
                                         (ring_carrier(mixed_space_ring k))
                            mi)
                    (\z. cexp(--(Cx(&2 * pi) * ii *
                           Cx(sum (real_infinite_places k)
                                (\v. FST z v *
                                     FST (mixed_space_map k (FST w)) v) +
                              sum (complex_infinite_places k)
                                (\v. &2 * Re(SND z v *
                                     SND (mixed_space_map k (FST w)) v))))) *
                         g z) *
                   measure_integral nu
                    (\v. psi(ring_0 (infinite_adele_ring k),
                             ring_neg (finite_adele_ring(ring_of_integers k))
                               (ring_mul (finite_adele_ring(ring_of_integers
                            k))
                                  v (SND w))) *
                         h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` ADELIC_FOURIER_PURE_TENSOR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST w IN ring_carrier(infinite_adele_ring(k:A ring)) /\
    SND w IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `w IN ring_carrier(adele_ring(k:A ring))` THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN SMT_TAC[IN_CROSS; PAIR];
    ALL_TAC] THEN
  W(fun (_,w0) ->
    let fvs = frees w0 in
    let pick n = find (fun v -> name_of v = n) fvs in
    MP_TAC(ISPECL [`k:A ring`; pick "mi"; pick "g"] APSB_MSI_MS_COMP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun (_,w0) ->
    let fvs = frees w0 in
    let pick n = find (fun v -> name_of v = n) fvs in
    let msm = `mixed_space_map (k:A ring)` in
    let u = mk_var("u",fst(dest_fun_ty(type_of msm))) in
    FIRST_X_ASSUM(MP_TAC o ISPECL
     [pick "psi"; mk_abs(u,mk_comb(pick "g",mk_comb(msm,u)));
      pick "h"; pick "w"])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  W(fun (_,w0) ->
    let fvs = frees w0 in
    let pick n = find (fun v -> name_of v = n) fvs in
    MP_TAC(ISPECL [`k:A ring`; pick "psi"; pick "mi"; pick "g";
                   mk_icomb(`FST:C#D->C`,pick "w")] APSB_MSI_FT_PUSH)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let APSB_COMPLEX_INTEGRABLE_DOMINATED = prove
 (`!(m:A measure_space) (q:A->complex) (f:A->complex).
     measure_measurable m q /\ measure_integrable m f /\
     (!x. x IN measure_carrier m ==> norm(q x) <= norm(f x))
     ==> measure_integrable m q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_real_integrable m (\x:A. abs((f:A->complex) x$1)) /\
                measure_real_integrable m (\x:A. abs((f:A->complex) x$2))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `measure_integrable m (f:A->complex)` THEN
    REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `1`); FIRST_X_ASSUM(MP_TAC o SPEC `2`)] THEN
    REWRITE_TAC[ARITH] THEN
    GEN_REWRITE_TAC LAND_CONV [MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x. (q:A->complex) x$i))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MEASURE_MEASURABLE_COMPONENTWISE]) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((q:A->complex) x$i)`;
                 `\x:A. abs((f:A->complex) x$1) + abs(f x$2)`]
                MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->complex) x$1)`;
                   `\x:A. abs((f:A->complex) x$2)`] MEASURE_REAL_INTEGRAL_ADD)
                     THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm((q:A->complex) x)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[COMPONENT_LE_NORM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm((f:A->complex) x)` THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; COMPLEX_NORM_LE_RE_IM]]);;

(* Copy of au3_integrable_imp_measurable, a local let in *)
(* FLT/adelicinversion.ml. *)
let APSB_INTEGRABLE_IMP_MEASURABLE = prove
 (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
  REWRITE_TAC[LE_REFL; LIFT_COMPONENT; o_THM]);;

(* Copy of dev_c4_l6, a local let in FLT/measureconv.ml. *)
let APSB_MEASURABLE_COMPLEX_MUL = prove
 (`!(m:X measure_space) (a:X->complex) (b:X->complex).
     measure_measurable m a /\ measure_measurable m b
     ==> measure_measurable m (\z. a z * b z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:X. (a:X->complex) z * (b:X->complex) z) =
    (\w:real^(2,2)finite_sum. fstcart w * sndcart w) o
    (\z. pastecart (a z) (b z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[MEASURE_MEASURABLE_PASTECART]; ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]);;

let ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE = prove
 (`!(k:A ring) m psi f w.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\ f IN adelic_schwartz_bruhat k /\
     w IN ring_carrier(adele_ring k)
     ==> measure_integrable m
           (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                f v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring k))
                   (adele_topology(k:A ring)) m` THEN
    ASM_SIMP_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m (f:((A->real^2)->real^2)#((A->bool)->(num->
    A->bool)#(num->A->bool)->bool)->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC APSB_COMPLEX_INTEGRABLE_DOMINATED THEN
  EXISTS_TAC `f:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool)->complex` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC APSB_MEASURABLE_COMPLEX_MUL THEN
    ASM_SIMP_TAC[APSB_INTEGRABLE_IMP_MEASURABLE] THEN
    MATCH_MP_TAC APSB_ADH_L198_MEAS THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    MP_TAC(ISPECL [`adele_topology(k:A ring)`; `adele_topology(k:A ring)`;
                   `euclidean:(real^2)topology`;
                   `\v. ring_neg (adele_ring k)
                          (ring_mul (adele_ring(k:A ring)) v w)`;
                   `psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->
                     A->bool)->bool)->complex`] CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[adelic_additive_character]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; CONTINUOUS_MAP_ID;
                 CONTINUOUS_MAP_CONST; TOPSPACE_ADELE_TOPOLOGY];
    X_GEN_TAC `v:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(MESON[REAL_MUL_LID; REAL_LE_REFL]
      `!a b:real. a = &1 ==> a * b <= b`) THEN
    MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_NEG; RING_MUL]]);;

(* Copy of INTEQ, a local let of *)
(* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD *)
(* in FLT/adelicinversion.ml. *)
let APSB_INTEQ = prove
 (`!(m:B measure_space) (f:B->complex) g.
     (!x. x IN measure_carrier m ==> f x = g x)
     ==> measure_integral m f = measure_integral m g`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let MIXED_SPACE_TRACE_EMBEDDING_SUM = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> algebra_trace(real_ring,mixed_space_ring k)
           (\a. RESTRICTION (real_infinite_places k) (\v. a),
                RESTRICTION (complex_infinite_places k) (\v. Cx a))
           (mixed_space_map k z) =
         sum (complex_embeddings k) (\g. Re(z g))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[APSB_MSI_TR_SUM] THEN
  MATCH_MP_TAC MIXED_SPACE_ALGEBRA_TRACE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let ADELIC_FOURIER_PURE_TENSOR_STANDARD_SB = prove
 (`!(k:A ring) m psi f.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     adelic_pure_tensor k f
     ==> (\w. measure_integral m
                (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w))
                  *
                     f v)) IN adelic_schwartz_bruhat k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:((A->real^2)->real^2)measure_space`) THEN
  MP_TAC(ISPEC `k:A ring` FINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:((A->bool)->(num->A->bool)#(num->A->bool)->
    bool)measure_space` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` APSB_MSI_PT_INNER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)
    THEN
  SUBGOAL_THEN `haar_measure (ring_additive_group(mixed_space_ring (k:A ring)))
                  (mixed_space_topology k) (pushforward_measure (mixed_space_map
                    (k:A ring)) (ring_carrier(mixed_space_ring k)) (mi:((A->
                    real^2)->real^2)measure_space))` ASSUME_TAC THENL
   [MATCH_MP_TAC APSB_MSI_MU_HAAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring k))
                   (adele_topology(k:A ring)) m` THEN
    ASM_SIMP_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  UNDISCH_TAC `adelic_pure_tensor (k:A ring) f` THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:((A->real)->real)#((A->real)->complex)->complex`
   (X_CHOOSE_THEN `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
     STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
  EXISTS_TAC `\w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
    bool)->bool). Cx c * ((\y:((A->real)->real)#((A->real)->complex).
    measure_integral (pushforward_measure (mixed_space_map (k:A ring))
    (ring_carrier(mixed_space_ring k)) (mi:((A->real^2)->real^2)measure_space))
              (\x. cexp(--(Cx(&2 * pi) * ii *
                     Cx(sum (real_infinite_places k) (\v. FST x v * FST y v) +
                        sum (complex_infinite_places k)
                            (\v. &2 * Re(SND x v * SND y v))))) *
                   (g:((A->real)->real)#((A->real)->complex)->complex) x))
                     (mixed_space_map k (FST w)) * (\u:(A->bool)->(num->A->
                     bool)#(num->A->bool)->bool. measure_integral (nu:((A->
                     bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)
              (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool)->complex)(ring_0(infinite_adele_ring k),
                     ring_neg (finite_adele_ring(ring_of_integers k))
                       (ring_mul (finite_adele_ring(ring_of_integers k)) v u)) *
                   (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                     v)) (SND w))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    REWRITE_TAC[adelic_pure_tensor] THEN
    EXISTS_TAC `(\y:((A->real)->real)#((A->real)->complex). measure_integral
      (pushforward_measure (mixed_space_map (k:A ring))
      (ring_carrier(mixed_space_ring k)) (mi:((A->real^2)->
      real^2)measure_space))
              (\x. cexp(--(Cx(&2 * pi) * ii *
                     Cx(sum (real_infinite_places k) (\v. FST x v * FST y v) +
                        sum (complex_infinite_places k)
                            (\v. &2 * Re(SND x v * SND y v))))) *
                   (g:((A->real)->real)#((A->real)->complex)->complex) x))` THEN
                     EXISTS_TAC `(\u:(A->bool)->(num->A->bool)#(num->A->bool)->
                     bool. measure_integral (nu:((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)measure_space)
              (\v. (psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool)->complex)(ring_0(infinite_adele_ring k),
                     ring_neg (finite_adele_ring(ring_of_integers k))
                       (ring_mul (finite_adele_ring(ring_of_integers k)) v u)) *
                   (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                     v))` THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MIXED_SPACE_FOURIER_SCHWARTZ;
                 FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT];
    X_GEN_TAC `w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `measure_integral m
        (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
             g(mixed_space_map (k:A ring) (FST v)) * h(SND v):complex)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC APSB_INTEQ THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]);;

let ADELIC_FOURIER_SCHWARTZ_BRUHAT_STANDARD = prove
 (`!(k:A ring) m psi f.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!x. x IN ring_carrier(infinite_adele_ring k)
          ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(algebra_trace(real_ring,mixed_space_ring k)
                       (\a. RESTRICTION (real_infinite_places k) (\v. a),
                            RESTRICTION (complex_infinite_places k) (\v. Cx a))
                       (mixed_space_map k x)))) /\
     f IN adelic_schwartz_bruhat k
     ==> (\w. measure_integral m
                (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w))
                  *
                     f v)) IN adelic_schwartz_bruhat k`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `m:(((A->real^2)->real^2)#((A->bool)->(num->
    A->bool)#(num->A->bool)->bool))measure_space`;
                      `psi:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool)->complex`; `f0:((A->real^2)->
                        real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->
                        bool)->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring k)
        ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) =
            cexp(Cx(&2 * pi) * ii *
                 Cx(sum (complex_embeddings k) (\g. Re(z g))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM MIXED_SPACE_TRACE_EMBEDDING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN adelic_schwartz_bruhat (k:A ring)
        ==> f IN adelic_schwartz_bruhat k /\
            (\w. measure_integral m
                   (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v
                     w)) *
                        f v)) IN adelic_schwartz_bruhat k`
   (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN
  REWRITE_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
    MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_STANDARD_SB THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC `\w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool). Cx(&0)` THEN
    REWRITE_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES; COMPLEX_MUL_RZERO;
                MEASURE_INTEGRAL_0] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC `\w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool). measure_integral m (\v. psi(ring_neg (adele_ring k)
      (ring_mul (adele_ring k) v w)) * (f:((A->real^2)->real^2)#((A->bool)->
      (num->A->bool)#(num->A->bool)->bool)->complex) v) + measure_integral m
      (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) * (g:((A->
      real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
      complex) v)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB; MEASURE_INTEGRAL_ADD;
                   ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC `\w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool). c * measure_integral m (\v. psi(ring_neg (adele_ring k)
      (ring_mul (adele_ring k) v w)) * (f:((A->real^2)->real^2)#((A->bool)->
      (num->A->bool)#(num->A->bool)->bool)->complex) v)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:((A->real^2)->real^2)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[COMPLEX_RING `a * c * b:complex = c * a * b`] THEN
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL;
                   ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE]]]);;

let ADELIC_ADDITIVE_CHARACTER_FIELD_MUL = prove
 (`!(k:A ring) psi a.
     number_field k /\ adelic_additive_character k psi /\ a IN ring_carrier k
     ==> adelic_additive_character k
           (\y. psi(ring_mul (adele_ring k) (adele_map k a) y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_additive_character] THEN
    STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `adele_map k (a:A) IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL];
    ASM_SIMP_TAC[RING_MUL_RZERO];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul (adele_ring k) (adele_map k a) (adele_map k b) =
                  adele_map k (ring_mul k (a:A) b)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[RING_MUL]];
    MP_TAC(ISPECL [`adele_topology (k:A ring)`; `adele_topology (k:A ring)`;
                   `euclidean:complex topology`;
                   `ring_mul (adele_ring k) (adele_map (k:A ring) a)`;
                   `psi:((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                          complex`]
                  CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
                   `adele_topology (k:A ring)`;
                   `\y:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
                       adele_map (k:A ring) a`;
                   `\y:((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool). y`]
                  CONTINUOUS_MAP_RING_MUL) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; CONTINUOUS_MAP_ID;
      CONTINUOUS_MAP_CONST] THEN
    ASM_SMT_TAC[topological_ring; TOPOLOGICAL_RING_ADELE_RING]]);;

let APSB_FIELD_MUL_CHAR_INFINITE = prove
 (`!(k:A ring)
    (psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)
         ->complex) a z.
     number_field k /\ a IN ring_carrier k /\
     z IN ring_carrier(infinite_adele_ring k)
     ==> (\y. psi(ring_mul (adele_ring k) (adele_map k a) y))
           (z,ring_0 (finite_adele_ring (ring_of_integers k))) =
         psi(ring_mul (infinite_adele_ring k) (FST(adele_map k a)) z,
             ring_0 (finite_adele_ring (ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `adele_map k (a:A) IN ring_carrier(adele_ring k)` MP_TAC THENL
   [MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[adele_ring; adele_map; PROD_RING; IN_CROSS] THEN STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_SIMP_TAC[RING_MUL_RZERO]);;

let ADELIC_FOURIER_SCHWARTZ_BRUHAT =
  let afs_alg = prove
   (`!(r:B ring) c d v w.
       c IN ring_carrier r /\ d IN ring_carrier r /\
       v IN ring_carrier r /\ w IN ring_carrier r /\
       ring_mul r c d = ring_1 r
       ==> ring_mul r c (ring_neg r (ring_mul r v (ring_mul r d w))) =
           ring_neg r (ring_mul r v w)`,
    RING_TAC) in
  prove
   (`!(k:A ring) m psi f.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       adelic_additive_character k psi /\
       ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
       f IN adelic_schwartz_bruhat k
       ==> (\w. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v w)) *
                       f v)) IN adelic_schwartz_bruhat k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
      `psi:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k /\
                  ring_mul k a (ring_inv k a) = ring_1 k`
      STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_INV; FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (adele_map k (a:A))
        (adele_map k (ring_inv k a)) = ring_1 (adele_ring k)`
      ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
      ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology(k:A ring)) m` THEN
      ASM_SIMP_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `m:(((A->real^2)->real^2)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `\y:((A->real^2)->real^2)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
         (psi:((A->real^2)->real^2)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
         (ring_mul (adele_ring k) (adele_map k (a:A)) y)`;
      `f:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      ADELIC_FOURIER_SCHWARTZ_BRUHAT_STANDARD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_FIELD_MUL;
                   APSB_FIELD_MUL_CHAR_INFINITE;
                   MIXED_SPACE_TRACE_EMBEDDING_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN adelic_schwartz_bruhat k
          ==> (\x. g(ring_mul (adele_ring k)
                       (adele_map k (ring_inv k (a:A))) x))
              IN adelic_schwartz_bruhat k`
      (fun lem -> DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP lem)) THENL
     [REWRITE_TAC[IN] THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT THEN
      ASM_REWRITE_TAC[ring_unit] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `adele_map k (a:A)` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    POP_ASSUM(fun th -> EXISTS_TAC(lhand(concl th)) THEN REWRITE_TAC[th]) THEN
    X_GEN_TAC `w:((A->real^2)->real^2)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC APSB_INTEQ THEN
    X_GEN_TAC `v:((A->real^2)->real^2)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC afs_alg THEN ASM_SIMP_TAC[]);;

let USUM_FIELD_MUL_REINDEX = prove
 (`!(k:A ring) b (g:A->real^N).
     field k /\ b IN ring_carrier k /\ ~(b = ring_0 k)
     ==> (family_summable (ring_carrier k) (\x. g(ring_mul k b x)) <=>
          family_summable (ring_carrier k) g) /\
         family_sum (ring_carrier k) (\x. g(ring_mul k b x)) =
         family_sum (ring_carrier k) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (ring_mul k b) (ring_carrier k) = ring_carrier (k:A ring)`
    ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_TAC THEN EXISTS_TAC `ring_mul k (ring_inv k b) (y:A)` THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC; FIELD_MUL_RINV;
                   RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                      ring_mul k b x = ring_mul k b y ==> x = (y:A)`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_mul k (b:A)`; `ring_carrier (k:A ring)`; `g:A->real^N`]
    FAMILY_SUM_REINDEX) THEN
  MP_TAC(ISPECL [`ring_mul k (b:A)`; `ring_carrier (k:A ring)`; `g:A->real^N`]
    FAMILY_SUMMABLE_REINDEX) THEN
  ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[]);;

(* Copy of USUM_EQ (FLT/mf_eisnh.ml; outside this closure). *)
let APSB_USUM_EQ = prove
 (`!s f g:A->real^N. (!x. x IN s ==> f x = g x) ==> family_sum s f =
  family_sum s g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[family_sum] THEN AP_TERM_TAC THEN
  ABS_TAC THEN
  EQ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] FAMILY_SUMS_EQ) THEN
  ASM_MESON_TAC[]);;

let ADELIC_FOURIER_INTEGRAL_CHAR_FIELD_MUL =
  let afc_alg = prove
   (`!(r:B ring) c d v w.
       c IN ring_carrier r /\ d IN ring_carrier r /\
       v IN ring_carrier r /\ w IN ring_carrier r /\
       ring_mul r c d = ring_1 r
       ==> ring_mul r c (ring_neg r (ring_mul r v (ring_mul r d w))) =
           ring_neg r (ring_mul r v w)`,
    RING_TAC) in
  prove
   (`!(k:A ring) m
      (psi:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (f:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a w.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       a IN ring_carrier k /\ ~(a = ring_0 k) /\
       w IN ring_carrier(adele_ring k)
       ==> measure_integral m
             (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                  f v) =
           measure_integral m
             (\v. psi(ring_mul (adele_ring k) (adele_map k a)
                       (ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v
                           (ring_mul (adele_ring k)
                             (adele_map k (ring_inv k a)) w)))) * f v)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k /\
                  ring_mul k a (ring_inv k a) = ring_1 k`
      STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_INV; FIELD_MUL_RINV; NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (adele_map k (a:A))
        (adele_map k (ring_inv k a)) = ring_1 (adele_ring k)`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
      ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology(k:A ring)) m` THEN
      ASM_SIMP_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    MATCH_MP_TAC APSB_INTEQ THEN
    X_GEN_TAC `v:((A->real^2)->real^2)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC afc_alg THEN ASM_SIMP_TAC[]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_BOX_ONE = prove
 (`!(k:A ring) (w:num->A) m
    (psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (f:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     measure_value m (adelic_box k w) = &1 /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     adelic_pure_tensor k f
     ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v)) /\
         family_sum (ring_carrier k) (\a. f(adele_map k a)) =
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
    `m:(((A->real^2)->real^2)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\y:((A->real^2)->real^2)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       (psi:((A->real^2)->real^2)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       (ring_mul (adele_ring k) (adele_map k (c:A)) y)`;
    `f:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    ADELIC_PURE_TENSOR_POISSON_SUMMATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_FIELD_MUL;
                 APSB_FIELD_MUL_CHAR_INFINITE;
                 MIXED_SPACE_TRACE_EMBEDDING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k (c:A) IN ring_carrier k /\
                ~(ring_inv k c = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; FIELD_INV_EQ_0; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier k
        ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k b))) *
                   (f:((A->real^2)->real^2)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                      complex) v) =
            (\b. measure_integral m
                   (\v. psi(ring_mul (adele_ring k) (adele_map k (c:A))
                              (ring_neg (adele_ring k)
                                (ring_mul (adele_ring k) v
                                  (adele_map k b)))) * f v))
            (ring_mul k (ring_inv k c) b)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ADELIC_FOURIER_INTEGRAL_CHAR_FIELD_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k (c:A)`;
    `\b. measure_integral
           (m:(((A->real^2)->real^2)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
              measure_space)
           (\v. (psi:((A->real^2)->real^2)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                     complex)
                  (ring_mul (adele_ring k) (adele_map k (c:A))
                     (ring_neg (adele_ring k)
                       (ring_mul (adele_ring k) v (adele_map k b)))) *
                (f:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                   complex) v)`]
    USUM_FIELD_MUL_REINDEX) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC APSB_USUMMABLE_EQ_ON THEN
    FIRST_X_ASSUM(fun th -> EXISTS_TAC(rand(lhand(concl th))) THEN
      REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC APSB_USUM_EQ THEN
    ASM_SIMP_TAC[]]);;

(* Copy of afp_ric, a local let of ADELIC_PURE_TENSOR_POISSON_SUMMATION *)
(* in FLT/adelicpoissonsum.ml. *)
let APSB_AFP_RIC = prove
 (`!(g:real->real) (s:real->bool) (c:real).
     ~(c = &0)
     ==> ((\t. c * g t) real_integrable_on s <=> g real_integrable_on s)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `inv c:real` o MATCH_MP
     REAL_INTEGRABLE_LMUL) THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]);;

(* Copy of afp_pscale, a local let of ADELIC_PURE_TENSOR_POISSON_SUMMATION *)
(* in FLT/adelicpoissonsum.ml. *)
let APSB_AFP_PSCALE = prove
 (`!(m:B measure_space) m' a (g:B->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
     (!x. x IN measure_carrier m ==> &0 <= g x)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ({x | x IN measure_carrier m /\ t < (g:B->real) x} IN
         measure_finite m' <=>
         {x | x IN measure_carrier m /\ t < g x} IN measure_finite m) /\
        measure_value m' {x | x IN measure_carrier m /\ t < g x} =
        a * measure_value m {x | x IN measure_carrier m /\ t < g x}`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`measure_measurable m' (lift o (g:B->real))`;
                           `measure_measurable m (lift o (g:B->real))`] THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN measure_carrier m' ==> &0 <= (g:B->real) x`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (g:B->real) <=> measure_real_integrable m g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[APSB_AFP_RIC];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `measure_real_integrable m (g:B->real)` THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[measure_real_integral] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
  SUBGOAL_THEN `measure_real_integrable m' (g:B->real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  MP_TAC(ISPECL [`m:B measure_space`; `g:B->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* Copy of afp_rscale, a local let of ADELIC_PURE_TENSOR_POISSON_SUMMATION *)
(* in FLT/adelicpoissonsum.ml. *)
let APSB_AFP_RSCALE = prove
 (`!(m:B measure_space) m' a (f:B->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o f) /\ measure_measurable m' (lift o f)
     ==> (measure_real_integrable m' f <=> measure_real_integrable m f) /\
         measure_real_integral m' f = a * measure_real_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:B->real.
      measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
      (!x. x IN measure_carrier m ==> &0 <= g x)
      ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
          measure_real_integral m' g = a * measure_real_integral m g`
  (LABEL_TAC "pos") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC APSB_AFP_PSCALE THEN
     ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (f:B->real) <=> measure_real_integrable m f`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
     ASM_REWRITE_TAC[] THEN
    USE_THEN "pos" (MP_TAC o SPEC `\x. abs((f:B->real) x)`) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_ABS; REAL_ABS_POS];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `measure_real_integrable m (f:B->real)` THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[measure_real_integral] THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO]] THEN
  SUBGOAL_THEN `measure_real_integrable m' (f:B->real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m':B measure_space`; `f:B->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`m:B measure_space`; `f:B->real`]
    MEASURE_REAL_INTEGRAL_POSNEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "pos" (MP_TAC o SPEC `\x. max (--((f:B->real) x)) (&0)`) THEN
  USE_THEN "pos" (MP_TAC o SPEC `\x. max ((f:B->real) x) (&0)`) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_MAX; MEASURE_MEASURABLE_REAL_NEG;
               MEASURE_MEASURABLE_REAL_CONST; REAL_LE_MAX; REAL_LE_REFL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[REAL_SUB_LDISTRIB]);;

(* Copy of afp_vscale, a local let of ADELIC_PURE_TENSOR_POISSON_SUMMATION *)
(* in FLT/adelicpoissonsum.ml. *)
let APSB_AFP_VSCALE = prove
 (`!(m:B measure_space) m' a (f:B->real^N).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m f /\ measure_measurable m' f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_measurable m (lift o (\x. (f:B->real^N) x$i)) /\
            measure_measurable m' (lift o (\x. f x$i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    MAP_EVERY UNDISCH_TAC [`measure_measurable m' (f:B->real^N)`;
                           `measure_measurable m (f:B->real^N)`] THEN
    ASM_REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (measure_real_integrable m' (\x. (f:B->real^N) x$i) <=>
             measure_real_integrable m (\x. f x$i)) /\
            measure_real_integral m' (\x. f x$i) =
            a * measure_real_integral m (\x. f x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC APSB_AFP_RSCALE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable m' (f:B->real^N) <=> measure_integrable m f`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_integrable] THEN ASM_SIMP_TAC[];
     ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[measure_integral] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_MUL_RZERO] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; VECTOR_MUL_COMPONENT] THEN ASM_SIMP_TAC[]);;

let USUM_COMPLEX_LMUL_EQ_ON = prove
 (`!s (f:A->complex) g c.
     family_summable s f /\ (!x. x IN s ==> g x = c * f x)
     ==> family_summable s g /\ family_sum s g = c * family_sum s f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (\x. c * (f:A->complex) x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[APSB_USUMMABLE_CMUL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_USUMMABLE_EQ_ON THEN
    EXISTS_TAC `\x. c * (f:A->complex) x` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GSYM APSB_USUM_CMUL] THEN MATCH_MP_TAC APSB_USUM_EQ THEN
    ASM_SIMP_TAC[]]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_HAAR = prove
 (`!(k:A ring) (w:num->A) m
    (psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (f:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     adelic_pure_tensor k f
     ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v)) /\
         family_sum (ring_carrier k) (\a. f(adele_map k a)) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`] ADELIC_BOX_HAAR_MEASURE_NORMALIZED)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `m0:(((A->real^2)->real^2)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m0:(((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `m:(((A->real^2)->real^2)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`]
    ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!m':(((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space.
      haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m'
      ==> adelic_box (k:A ring) w IN measure_sets m'`
    ASSUME_TAC THENL
   [REWRITE_TAC[haar_measure; radon_measure] THEN
    ASM_SMT_TAC[BOREL_IN_ADELIC_BOX];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_value m (adelic_box (k:A ring) w) = c` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `adelic_box (k:A ring) w`) THEN
    ASM_SIMP_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
    `m0:(((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `f:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    ADELIC_PURE_TENSOR_POISSON_SUMMATION_BOX_ONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `f IN adelic_schwartz_bruhat (k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier k
        ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k b))) *
                   f v) =
            Cx c *
            measure_integral m0
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map (k:A ring) b))) *
                   f v)`
    ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`m0:(((A->real^2)->real^2)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
       `m:(((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
       `c:real`; rand(lhs w)] APSB_AFP_VSCALE)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC APSB_INTEGRABLE_IMP_MEASURABLE THEN
      MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
      ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_carrier (k:A ring)`;
    `\b. measure_integral
           (m0:(((A->real^2)->real^2)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
               measure_space)
           (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v (adele_map (k:A ring) b))) *
                (f:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                   complex) v)`;
    `\b. measure_integral
           (m:(((A->real^2)->real^2)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
              measure_space)
           (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v (adele_map (k:A ring) b))) *
                (f:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                   complex) v)`;
    `Cx c`] USUM_COMPLEX_LMUL_EQ_ON) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LINV; COMPLEX_MUL_LID]);;

let USUM_COMPLEX_ADD_EQ_ON = prove
 (`!s (f:A->complex) g h.
     family_summable s f /\ family_summable s g /\
         (!x. x IN s ==> h x = f x + g x)
     ==> family_summable s h /\ family_sum s h = family_sum s f +
         family_sum s g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (\x. (f:A->complex) x + g x)` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[APSB_USUMMABLE_ADD]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_USUMMABLE_EQ_ON THEN
    EXISTS_TAC `\x. (f:A->complex) x + g x` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GSYM APSB_USUM_ADD] THEN MATCH_MP_TAC APSB_USUM_EQ THEN
    ASM_SIMP_TAC[]]);;

let ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION =
  let asbp_ft =
    let tm = `\b. measure_integral
                 (m:(((A->real^2)->real^2)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                    measure_space)
                 (\v. (psi:((A->real^2)->real^2)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                           complex)
                        (ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) v
                            (adele_map (k:A ring) b))) *
                      (f:((A->real^2)->real^2)#
                         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                         complex) v)`
    and fv = `f:((A->real^2)->real^2)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` in
    fun fn -> rhs(concl(DEPTH_CONV BETA_CONV (vsubst [fn,fv] tm))) in
  prove
   (`!(k:A ring) (w:num->A) m
      (psi:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (f:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
         (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       adelic_additive_character k psi /\
       ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
       f IN adelic_schwartz_bruhat k
       ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
           family_summable (ring_carrier k)
             (\a. measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v (adele_map k a))) *
                         f v)) /\
           family_sum (ring_carrier k) (\a. f(adele_map k a)) =
           inv(Cx(measure_value m (adelic_box k w))) *
           family_sum (ring_carrier k)
             (\a. measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v (adele_map k a))) *
                         f v))`,
    MAP_EVERY X_GEN_TAC [`k:A ring`; `w:num->A`;
      `m:(((A->real^2)->real^2)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `psi:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `f0:((A->real^2)->real^2)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!b. b IN ring_carrier k
                      ==> adele_map k b IN ring_carrier(adele_ring(k:A ring))`
      ASSUME_TAC THENL
     [MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
      ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f. f IN adelic_schwartz_bruhat (k:A ring)
          ==> f IN adelic_schwartz_bruhat k /\
              family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
              family_summable (ring_carrier k)
                (\a. measure_integral m
                       (\v. psi(ring_neg (adele_ring k)
                                  (ring_mul (adele_ring k) v
                                    (adele_map k a))) * f v)) /\
              family_sum (ring_carrier k) (\a. f(adele_map k a)) =
              inv(Cx(measure_value m (adelic_box k w))) *
              family_sum (ring_carrier k)
                (\a. measure_integral m
                       (\v. psi(ring_neg (adele_ring k)
                                  (ring_mul (adele_ring k) v
                                    (adele_map k a))) * f v))`
     (fun th -> ASM_SMT_TAC[th]) THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN
    REWRITE_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES]; ALL_TAC] THEN
      MATCH_MP_TAC ADELIC_PURE_TENSOR_POISSON_SUMMATION_HAAR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [
      MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
        `m:(((A->real^2)->real^2)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
        `psi:((A->real^2)->real^2)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `\x:((A->real^2)->real^2)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool). Cx(&0)`]
        ADELIC_PURE_TENSOR_POISSON_SUMMATION_HAAR) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[adelic_pure_tensor] THEN
        EXISTS_TAC `\x:((A->real)->real)#((A->real)->complex). Cx(&0)` THEN
        EXISTS_TAC
          `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. Cx(&0)` THEN
        ASM_SIMP_TAC[MIXED_SCHWARTZ_ZERO; SCHWARTZ_BRUHAT_ZERO;
                     COMPLEX_MUL_LZERO];
        SIMP_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`f:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `g:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
      MP_TAC(ISPECL [`ring_carrier (k:A ring)`; asbp_ft `f:((A->real^2)->
        real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        asbp_ft `g:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        asbp_ft `\x. (f:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x +
                     (g:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x`]
        USUM_COMPLEX_ADD_EQ_ON) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB; MEASURE_INTEGRAL_ADD;
                     ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE];
        ALL_TAC] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[APSB_USUMMABLE_ADD; APSB_USUM_ADD] THEN
      CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC
       [`c:complex`;
        `f:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
      MP_TAC(ISPECL [`ring_carrier (k:A ring)`; asbp_ft `f:((A->real^2)->
        real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        asbp_ft `\x. (c:complex) *
                     (f:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x`;
        `c:complex`]
        USUM_COMPLEX_LMUL_EQ_ON) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        ONCE_REWRITE_TAC[COMPLEX_RING `a * c * b:complex = c * a * b`] THEN
        ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL;
                     ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE];
        ALL_TAC] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[APSB_USUMMABLE_CMUL; APSB_USUM_CMUL] THEN
      CONV_TAC COMPLEX_RING]);;

(* Generalized copy of USUM_DELETE_POINT (FLT/mf_lseries.ml, stated    *)
(* there for num->complex; outside this closure).                      *)
let APSB_USUM_DELETE_POINT = prove
 (`!s (u:A->real^N) a.
        family_summable s u /\ a IN s
        ==> family_summable (s DELETE a) u /\
            family_sum s u = u a + family_sum (s DELETE a) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `family_summable (s DELETE a) (u:A->real^N)` ASSUME_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  SUBGOAL_THEN
   `((u:A->real^N) family_sums (u a + family_sum (s DELETE a) u))
     ({a:A} UNION (s DELETE a))`
  MP_TAC THENL
   [MATCH_MP_TAC USUMS_UNION THEN REPEAT CONJ_TAC THENL
     [SET_TAC[];
      MP_TAC(ISPECL [`{a:A}`; `u:A->real^N`] FAMILY_SUMS_FINITE) THEN
      REWRITE_TAC[FINITE_SING; VSUM_SING];
      MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `{a} UNION (s DELETE a) = s:A->bool` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[]]]);;

let ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_NONZERO = prove
 (`!(k:A ring) (w:num->A) m
    (psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (f:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k
     ==> family_summable (ring_carrier k DELETE ring_0 k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v)) /\
         family_sum (ring_carrier k) (\a. f(adele_map k a)) -
         inv(Cx(measure_value m (adelic_box k w))) * measure_integral m f =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k DELETE ring_0 k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
    `m:(((A->real^2)->real^2)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `f:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_carrier (k:A ring)`;
    `\a. measure_integral
           (m:(((A->real^2)->real^2)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
              measure_space)
           (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v (adele_map (k:A ring) a))) *
                (f:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                   complex) v)`;
    `ring_0 (k:A ring)`] APSB_USUM_DELETE_POINT) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_integral m
      (\v. psi(ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) v (adele_map k (ring_0 k)))) *
           f v) =
    measure_integral m
      (f:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`
    SUBST1_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN
    SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
      SUBST1_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology(k:A ring)) m` THEN
      ASM_SIMP_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    X_GEN_TAC `v:((A->real^2)->real^2)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG_0] THEN
    UNDISCH_TAC `adelic_additive_character (k:A ring) psi` THEN
    SIMP_TAC[adelic_additive_character; COMPLEX_MUL_LID];
    CONV_TAC COMPLEX_RING]);;

let ADELE_HAAR_INTEGRAL_TRANSLATE = prove
 (`!(k:A ring) m y
    (h:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real^N).
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     y IN ring_carrier(adele_ring k)
     ==> (measure_integrable m (\v. h(ring_add (adele_ring k) y v)) <=>
          measure_integrable m h) /\
         measure_integral m (\v. h(ring_add (adele_ring k) y v)) =
         measure_integral m h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `left_invariant_measure (ring_additive_group(adele_ring k))
                  (m:(((A->real^2)->real^2)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                     measure_space)`
    MP_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  REWRITE_TAC[left_invariant_measure; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `y:((A->real^2)->real^2)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_add (adele_ring k)
                   (y:((A->real^2)->real^2)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
                 `ring_carrier(adele_ring(k:A ring))`;
                 `m:(((A->real^2)->real^2)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                    measure_space`;
                 `h:((A->real^2)->real^2)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real^N`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[RING_ADD; o_DEF] THEN MESON_TAC[]);;

let ADELIC_FOURIER_INTEGRAL_TRANSLATE =
  let afit_alg = prove
   (`!(r:B ring) x v w.
       x IN ring_carrier r /\ v IN ring_carrier r /\ w IN ring_carrier r
       ==> ring_add r (ring_mul r x w)
             (ring_neg r (ring_mul r (ring_add r x v) w)) =
           ring_neg r (ring_mul r v w)`,
    RING_TAC) in
  prove
   (`!(k:A ring) m
      (psi:((A->real^2)->real^2)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      (f:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x w.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       adelic_additive_character k psi /\ f IN adelic_schwartz_bruhat k /\
       x IN ring_carrier(adele_ring k) /\ w IN ring_carrier(adele_ring k)
       ==> measure_integral m
             (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                  f(ring_add (adele_ring k) v x)) =
           psi(ring_mul (adele_ring k) x w) *
           measure_integral m
             (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                  f v)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
      ASSUME_TAC THENL
     [UNDISCH_TAC `haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology(k:A ring)) m` THEN
      ASM_SIMP_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `m:(((A->real^2)->real^2)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
      `x:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `\u. psi(ring_add (adele_ring k) (ring_mul (adele_ring k) x w)
                 (ring_neg (adele_ring k) (ring_mul (adele_ring k) u w))) *
           (f:((A->real^2)->real^2)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) u`]
      ADELE_HAAR_INTEGRAL_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[]
     `a = a' /\ b' = c ==> a' = b' ==> a = (c:complex)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `v:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[afit_alg] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[RING_ADD_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `measure_integral m
        (\u. psi(ring_mul (adele_ring k) x w) *
             (psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) u w)) *
              (f:((A->real^2)->real^2)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              u))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `u:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
      DISCH_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN
      UNDISCH_TAC `adelic_additive_character (k:A ring) psi` THEN
      REWRITE_TAC[adelic_additive_character] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[RING_MUL; RING_NEG];
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL;
                   ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE]]);;

let ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_TRANSLATE = prove
 (`!(k:A ring) (w:num->A) m
    (psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (f:((A->real^2)->real^2)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ x IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k)
           (\a. f(ring_add (adele_ring k) x (adele_map k a))) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v) *
                psi(ring_mul (adele_ring k) (adele_map k a) x)) /\
         family_sum (ring_carrier k)
           (\a. f(ring_add (adele_ring k) x (adele_map k a))) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v) *
                psi(ring_mul (adele_ring k) (adele_map k a) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!b. b IN ring_carrier k
                    ==> adele_map k b IN ring_carrier(adele_ring(k:A ring))`
    ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
    `m:(((A->real^2)->real^2)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `psi:((A->real^2)->real^2)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\v. (f:((A->real^2)->real^2)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (ring_add (adele_ring k) v x)`]
    ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION) THEN
  ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_TRANSLATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> (f:((A->real^2)->real^2)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              (ring_add (adele_ring k) x (adele_map k a)) =
            f(ring_add (adele_ring k) (adele_map (k:A ring) a) x)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_ADD_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k a))) *
                   f v) *
            psi(ring_mul (adele_ring k) (adele_map k a) x) =
            measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map (k:A ring) a))) *
                   f(ring_add (adele_ring k) v x))`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_FOURIER_INTEGRAL_TRANSLATE] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_carrier (k:A ring)`;
    `\a. (f:((A->real^2)->real^2)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (ring_add (adele_ring k) (adele_map (k:A ring) a) x)`;
    `\a. (f:((A->real^2)->real^2)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
           (ring_add (adele_ring k) x (adele_map (k:A ring) a))`;
    `Cx(&1)`] USUM_COMPLEX_LMUL_EQ_ON) THEN
  MP_TAC(ISPECL [`ring_carrier (k:A ring)`;
    `\a. measure_integral
           (m:(((A->real^2)->real^2)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
              measure_space)
           (\v. (psi:((A->real^2)->real^2)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                     complex)
                  (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) v (adele_map (k:A ring) a))) *
                (f:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                (ring_add (adele_ring k) v x))`;
    `\a. measure_integral
           (m:(((A->real^2)->real^2)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
              measure_space)
           (\v. (psi:((A->real^2)->real^2)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                     complex)
                  (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) v (adele_map (k:A ring) a))) *
                (f:((A->real^2)->real^2)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                v) *
         psi(ring_mul (adele_ring k) (adele_map k a) x)`;
    `Cx(&1)`] USUM_COMPLEX_LMUL_EQ_ON) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LID]);;

the_interface := adelicpoissonsb_saved_interface;;
