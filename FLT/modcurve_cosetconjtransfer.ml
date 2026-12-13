(* ========================================================================= *)
(* Integer identities at a primitive root of unity transfer from C to any    *)
(* field: the coset conjugates of j(q).                                      *)
(*                                                                           *)
(* On top of FLT/modcurve_primcoset.ml (laurent_cosetconj,                   *)
(* modular_primcosetreps), FLT/modcurve_phi.ml (laurent_zpoly2,              *)
(* LAURENT_QEXPAND_DIV_INT_SERIES_C), FLT/laurentpowserresidue.ml and the    *)
(* cyclotomic polynomials of ANT/cyclotomic_integers.ml.                     *)
(*                                                                           *)
(* The main statement: the vanishing of Phi(j(q^N)) over C for one primitive *)
(* N-th root of unity gives it over every field with a primitive N-th root   *)
(* of unity. The modular polynomial data are given by the coefficient array  *)
(* c and the bound m of laurent_zpoly2, as in                                *)
(* MODULAR_POLYNOMIAL_DATA_RELATION_CHAR; the data hypotheses are not        *)
(* needed. Since laurent_field needs a field, the cleared numerator is the   *)
(* image of ONE power series over Z[x] under x -> z                          *)
(* (MODULAR_JQ_COSETCONJ_ZPOLY2_NUMERATOR), and                              *)
(* INTEGER_POLY_ROOT_OF_ORDER_TRANSFER moves its coefficients from C to the  *)
(* field.                                                                    *)
(*                                                                           *)
(* General lemmas: INTEGER_POLY_ROOT_OF_ORDER_TRANSFER, FIELD_ZPOLY2_DIV_    *)
(* CLEAR (a top-level copy of a local lemma of LAURENT_ZPOLY2_TRANSFER) and  *)
(* LAURENT_ZPOLY2_DIV_CLEAR_HOMOMORPHISM. Local copies inside the helper:    *)
(* LAURENT_QTWIST_EMBED (FLT/modcurve_cuspmap.ml),                           *)
(* LAURENT_QEXPAND_EMBED_POWSER (FLT/modcurve_tateindep.ml) and              *)
(* IN_POWSER_RING_1_CARRIER (FLT/ectatemodeval.ml), not in this closure.     *)
(* No new definitions, overloads or infix. Numeral priority: real, pinned    *)
(* after the needs; prioritize_real at the end, then the interface is        *)
(* restored.                                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
needs "EC/misc.ml";;
needs "EC/weierstrass.ml";;
needs "ANT/ufd.ml";;
needs "ANT/integral_primes.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/dedekind_extension.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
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
needs "ANT/cyclotomic_split.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_subfield_split.ml";;
needs "Library/jacobi.ml";;
needs "ANT/gauss_sum.ml";;
needs "ANT/cyclotomic_quadratic_split.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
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
needs "Multivariate/complex_ring.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_subfields.ml";;
needs "FLT/laurentpowserresidue.ml";;
type_invention_error := false;;
needs "FLT/modcurve_primcoset.ml";;

let modcurve_cosetconjtransfer_saved_interface = !the_interface;;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* An integer polynomial vanishing at an element of order n.                 *)
(* ------------------------------------------------------------------------- *)

(* An integer polynomial vanishing at an element of order n of a field of    *)
(* characteristic 0 vanishes at every element of order n of an integral      *)
(* domain (the n-th cyclotomic polynomial divides it over Z).                *)
let INTEGER_POLY_ROOT_OF_ORDER_TRANSFER = prove
 (`!(l:A ring) (k:B ring) n z w p.
        field l /\ ring_char l = 0 /\ z IN ring_carrier l /\
        ring_order l z = n /\ ~(n = 0) /\
        integral_domain k /\ w IN ring_carrier k /\ ring_order k w = n /\
        p IN ring_carrier(poly_ring integer_ring (:1)) /\
        poly_extend (integer_ring,l) (ring_of_int l) (\v. z) p = ring_0 l
        ==> poly_extend (integer_ring,k) (ring_of_int k) (\v. w) p =
            ring_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `z:A`; `n:num`] CYCLOTOMIC_SUBFIELD_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(subfield_generated l {z})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated l {z:A}`; `z:A`; `n:num`;
                 `p:(1->num)->int`] CYCLOTOMIC_POLY_DIVIDES_INTEGER_POLY) THEN
  ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `subfield_generated l {z:A}`; `l:A ring`;
                   `ring_of_int(subfield_generated l {z:A})`; `(:1)`;
                   `(\v:1. (z:A))`; `I:A->A`; `p:(1->num)->int`]
      POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                    RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[I_THM; I_O_ID; RING_OF_INT_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; SUBFIELD_GENERATED]);
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->int` STRIP_ASSUME_TAC o
    last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `k:B ring`; `(:1)`; `ring_of_int k:int->B`;
                 `(\v:1. (w:B))`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                    CYCLOTOMIC_POLY_IN_CARRIER]) THEN
  ASM_SIMP_TAC[CYCLOTOMIC_POLY_INTEGER_ROOT] THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN
  MP_TAC(ISPECL [`integer_ring`; `k:B ring`; `(:1)`; `ring_of_int k:int->B`;
                 `(\v:1. (w:B))`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Clearing the denominators of laurent_zpoly2.                              *)
(* ------------------------------------------------------------------------- *)

(* FIELD_ZPOLY2_DIV_CLEAR: in a field, the double sum of Phi(f/g, f'/g')     *)
(* times g^m g'^m (copied from a local lemma of LAURENT_ZPOLY2_TRANSFER,     *)
(* FLT/modcurve_phi.ml).                                                     *)
let FIELD_ZPOLY2_DIV_CLEAR =
  let QP59_RING_POW_DIV_CLEAR = prove
   (`!r x y:A b m.
          field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
          ~(y = ring_0 r) /\ b <= m
          ==> ring_mul r (ring_pow r y m) (ring_pow r (ring_div r x y) b) =
              ring_mul r (ring_pow r x b) (ring_pow r y (m - b))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ADD_SUB2] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r y b) (ring_pow r (ring_inv r y) b) = ring_1 r:A`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ring_div; RING_POW_ADD; RING_MUL_POW; RING_INV] THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; RING_RULE
     `ring_mul r a b = ring_1 r
      ==> ring_mul r (ring_mul r a d) (ring_mul r c b) = ring_mul r c (d:A)`])
        in
  let QP60_FIELD_ZPOLY_CLEAR1 =
    let mem_tac =
      REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE
              MATCH_MP_TAC RING_DIV) THEN REPEAT CONJ_TAC) THEN
      ASM_REWRITE_TAC[RING_OF_INT] in
    prove
   (`!r (k:num->int) m i f g f' g'.
          field (r:A ring) /\
          f IN ring_carrier r /\ g IN ring_carrier r /\ ~(g = ring_0 r) /\
          f' IN ring_carrier r /\ g' IN ring_carrier r /\ ~(g' = ring_0 r) /\
          i <= m
          ==> ring_mul r (ring_pow r g m)
               (ring_mul r (ring_pow r g' m)
                 (ring_mul r
                   (ring_sum r (0..m)
                     (\j. ring_mul r (ring_of_int r (k j)) (ring_pow r
                       (ring_div r f g) j)))
                   (ring_pow r (ring_div r f' g') i))) =
              ring_sum r (0..m)
               (\j. ring_mul r (ring_of_int r (k j))
                     (ring_mul r
                       (ring_mul r (ring_pow r f j) (ring_pow r g (m - j)))
                       (ring_mul r (ring_pow r f' i) (ring_pow r g' (m -
                         i)))))`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o rand o lhand o
      snd) THEN
    ANTS_TAC THENL [mem_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o lhand o snd)
      THEN
    ANTS_TAC THENL [mem_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL [mem_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (r:A ring) (ring_of_int r (k j))
       (ring_mul r (ring_mul r (ring_pow r g m) (ring_pow r (ring_div r f g)
         j))
                   (ring_mul r (ring_pow r g' m) (ring_pow r (ring_div r f' g')
                     i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r a (ring_mul r b (ring_mul r (ring_mul r c x) y)) =
        ring_mul r c (ring_mul r (ring_mul r a x) (ring_mul r b (y:A)))`) THEN
      mem_tac;
      ASM_SIMP_TAC[QP59_RING_POW_DIV_CLEAR]]) in
    let mem_tac =
      REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE
              MATCH_MP_TAC RING_DIV) THEN REPEAT CONJ_TAC) THEN
      ASM_REWRITE_TAC[RING_OF_INT; RING_SUM] in
    prove
   (`!r (c:num->num->int) m f g f' g'.
          field (r:A ring) /\
          f IN ring_carrier r /\ g IN ring_carrier r /\ ~(g = ring_0 r) /\
          f' IN ring_carrier r /\ g' IN ring_carrier r /\ ~(g' = ring_0 r)
          ==> ring_mul r (ring_pow r g m)
               (ring_mul r (ring_pow r g' m)
                 (ring_sum r (0..m)
                   (\i. ring_mul r
                         (ring_sum r (0..m)
                           (\j. ring_mul r (ring_of_int r (c i j)) (ring_pow r
                             (ring_div r f g) j)))
                         (ring_pow r (ring_div r f' g') i)))) =
              ring_sum r (0..m)
               (\i. ring_sum r (0..m)
                 (\j. ring_mul r (ring_of_int r (c i j))
                       (ring_mul r
                         (ring_mul r (ring_pow r f j) (ring_pow r g (m - j)))
                         (ring_mul r (ring_pow r f' i) (ring_pow r g' (m -
                           i))))))`,
    REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o lhand o snd)
      THEN
    ANTS_TAC THENL [mem_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL [mem_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC QP60_FIELD_ZPOLY_CLEAR1 THEN ASM_REWRITE_TAC[]);;

(* The same along any ring homomorphism H into k((q)): the cleared           *)
(* value is the image under H of the double sum computed in the source.      *)
let LAURENT_ZPOLY2_DIV_CLEAR_HOMOMORPHISM =
  let mem_tac =
    REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE
            MATCH_MP_TAC RING_DIV) THEN REPEAT CONJ_TAC) THEN
    ASM_REWRITE_TAC[RING_OF_INT; RING_SUM] in
  prove
 (`!(p:B ring) (k:A ring) H (c:num->num->int) m f g f' g'.
        field k /\ ring_homomorphism(p,laurent_field k) H /\
        f IN ring_carrier p /\ g IN ring_carrier p /\
        f' IN ring_carrier p /\ g' IN ring_carrier p /\
        ~(H g = ring_0 (laurent_field k)) /\
        ~(H g' = ring_0 (laurent_field k))
        ==> ring_mul (laurent_field k) (ring_pow (laurent_field k) (H g) m)
             (ring_mul (laurent_field k) (ring_pow (laurent_field k) (H g') m)
               (laurent_zpoly2 k c m
                 (ring_div (laurent_field k) (H f) (H g))
                 (ring_div (laurent_field k) (H f') (H g')))) =
            H (ring_sum p (0..m)
                (\a. ring_sum p (0..m)
                  (\b. ring_mul p (ring_of_int p (c a b))
                        (ring_mul p
                          (ring_mul p (ring_pow p f b) (ring_pow p g (m - b)))
                          (ring_mul p (ring_pow p f' a)
                                      (ring_pow p g' (m - a)))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:A ring)`)) THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier p
                    ==> (H:B->((1->num)->A)#((1->num)->A)->bool) x IN
                        ring_carrier (laurent_field k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (p,laurent_field k)
                   (H:B->((1->num)->A)#((1->num)->A)->bool)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[LAURENT_ZPOLY2; MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
   (ASSUME `ring_homomorphism (k,laurent_field k) (laurent_const (k:A
     ring))`)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FIELD_ZPOLY2_DIV_CLEAR o lhand o snd)
    THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM
    (ASSUME `ring_homomorphism (p,laurent_field k)
               (H:B->((1->num)->A)#((1->num)->A)->bool)`)) o lhand o snd) THEN
  ANTS_TAC THENL [mem_tac; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_NUMSEG; o_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM
    (ASSUME `ring_homomorphism (p,laurent_field k)
               (H:B->((1->num)->A)#((1->num)->A)->bool)`)) o lhand o snd) THEN
  ANTS_TAC THENL [mem_tac; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:num` THEN
  REWRITE_TAC[IN_NUMSEG; o_THM] THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `ring_of_int p (c (a:num) (b:num)) IN ring_carrier (p:B ring) /\
    ring_mul p (ring_mul p (ring_pow p f b) (ring_pow p g (m - b)))
      (ring_mul p (ring_pow p f' a) (ring_pow p (g':B) (m - a))) IN
    ring_carrier p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_INT]; ALL_TAC] THEN
  MP_TAC(ASSUME `ring_homomorphism (p,laurent_field k)
                   (H:B->((1->num)->A)#((1->num)->A)->bool)`) THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
                 RING_OF_INT; RING_MUL; RING_POW]));;

(* ------------------------------------------------------------------------- *)
(* The coset conjugates of j(q) through a power series over Z[x].            *)
(* ------------------------------------------------------------------------- *)

(* For a field k, z nonzero in k, N and a nonzero and j = f0/g0 a ratio      *)
(* of integer series, Phi(j(q^N), cosetsubst z a b j) = 0 iff every          *)
(* coefficient of one explicit power series over Z[x] vanishes at z.         *)
let MODULAR_JQ_COSETCONJ_ZPOLY2_NUMERATOR =
  let gcl_in_powser1 = prove
   (`!(k:A ring) (f:(1->num)->A).
       f IN ring_carrier(powser_ring k (:1)) <=> !m. f m IN ring_carrier k`,
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                INFINITE; FINITE_MONOMIAL_VARS_1]) in
  let gcl_qtwist_embed = prove
   (`!(k:A ring) u s.
       field k /\ u IN ring_carrier k /\ ~(u = ring_0 k) /\
       s IN ring_carrier(powser_ring k (:1))
       ==> laurent_qtwist k u (laurent_embed k s) =
           laurent_embed k (\m. ring_mul k (ring_pow k u (m one)) (s m))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\m. ring_mul k (ring_pow k u (m one)) ((s:(1->num)->A) m)) IN
      ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[gcl_in_powser1] THEN GEN_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
      ASM_MESON_TAC[gcl_in_powser1];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. group_zpow (unit_group k) u i IN ring_carrier (k:A ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`unit_group(k:A ring)`; `u:A`; `i:int`] GROUP_ZPOW) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`; `laurent_embed k (s:(1->num)->A)`]
      LAURENT_COEFF_QTWIST) THEN
    ASM_SIMP_TAC[LRF_EMBED] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
    ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFF_EMBED] THEN
    X_GEN_TAC `i:int` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    REWRITE_TAC[coeff] THEN
    FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; GROUP_NPOW; UNIT_GROUP_POW]) in
  let gcl_qexpand_embed = prove
   (`!(k:A ring) n (a:(1->num)->A).
       field k /\ ~(n = 0) /\ a IN ring_carrier(powser_ring k (:1))
       ==> laurent_qexpand k n (laurent_embed k a) =
           laurent_embed k (\m. if n divides m one then a (\v:1. m one DIV n)
                                else ring_0 k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:A ring)`)) THEN STRIP_TAC THEN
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
      REWRITE_TAC[GSYM num_divides; INT_OF_NUM_DIV; NUM_OF_INT_OF_NUM; INT_POS]
        THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:int` SUBST_ALL_TAC o GEN_REWRITE_RULE I
        [int_divides]) THEN
      ASM_SIMP_TAC[MC_INT_DIV_LMUL] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[INT_LE_MUL;
        INT_POS]]) in
  prove
 (`!(k:A ring) z (c:num->num->int) m N a b (f0:(1->num)->int) g0.
  field k /\ z IN ring_carrier k /\ ~(z = ring_0 k) /\ ~(N = 0) /\
  ~(a = 0) /\ ~(int_series_c k g0 = ring_0 (laurent_field k))
  ==> (laurent_zpoly2 k c m (laurent_qexpand k N (ring_div (laurent_field k)
      (int_series_c k f0) (int_series_c k g0)))
        (laurent_cosetsubst k z a b (ring_div (laurent_field k) (int_series_c
            k f0) (int_series_c k g0))) =
       ring_0 (laurent_field k) <=>
       !mm. poly_extend (integer_ring,k) (ring_of_int k) (\v. z)
             ((ring_sum (powser_ring (poly_ring integer_ring (:1)) (:1)) (0..m)
 (\i. ring_sum (powser_ring (poly_ring integer_ring (:1)) (:1)) (0..m)
  (\j. ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_of_int
      (powser_ring (poly_ring integer_ring (:1)) (:1)) (c i j))
   (ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1))
    (ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_pow
        (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm. ring_of_int
        (poly_ring integer_ring (:1))
        (if N divides mm one then f0 (\v:1. mm one DIV N)
         else &0))
 j) (ring_pow (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm.
     ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then g0 (\v:1. mm one DIV N)
         else &0))
 (m - j)))
    (ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_pow
        (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm. if a * a
        divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (f0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1)))
 i) (ring_pow (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm. if a * a
     divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (g0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1)))
 (m - i))))))) mm) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP LRF_BASICS (ASSUME `field (k:A ring)`)) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `f0:(1->num)->int`; `g0:(1->num)->int`]
    LAURENT_QEXPAND_DIV_INT_SERIES_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[LAURENT_COSETSUBST] THEN
  ABBREV_TAC `ev = poly_extend (integer_ring,k) (ring_of_int k) (\v:1. (z:A))`
      THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring integer_ring (:1),k) (ev:((1->num)->int)->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
  ABBREV_TAC `H = \x:(1->num)->((1->num)->int). laurent_embed (k:A ring) (ev o
      x)` THEN
  SUBGOAL_THEN `ring_homomorphism(powser_ring (poly_ring integer_ring (:1))
      (:1), laurent_field k) (H:((1->num)->((1->num)->int))->((1->num)->A)#
      ((1->num)->A)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC LAURENT_EMBED_POWSER_MAP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier(powser_ring (poly_ring integer_ring
      (:1)) (:1)) ==> (H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->
      A)->bool) x IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(powser_ring (poly_ring integer_ring (:1))
       (:1), laurent_field k) (H:((1->num)->((1->num)->int))->((1->num)->A)#
       ((1->num)->A)->bool)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!h:(1->num)->int. int_series_c (k:A ring) h =
     (H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->bool) (\mm.
         ring_of_int (poly_ring integer_ring (:1)) (h mm))` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "H" THEN REWRITE_TAC[INT_SERIES_C; o_DEF] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism(poly_ring integer_ring (:1),k) (ev:((1->num)->int)->
         A)`))
    THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\mm. ring_of_int (poly_ring integer_ring (:1)) ((f0:(1->num)->
      int) mm)) IN ring_carrier(powser_ring (poly_ring integer_ring (:1))
      (:1)) /\
    (\mm. ring_of_int (poly_ring integer_ring (:1)) ((g0:(1->num)->int) mm))
        IN ring_carrier(powser_ring (poly_ring integer_ring (:1)) (:1)) /\
    (\mm. ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then f0 (\v:1. mm one DIV N)
         else &0)) IN ring_carrier(powser_ring (poly_ring integer_ring (:1))
             (:1)) /\
    (\mm. ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then g0 (\v:1. mm one DIV N)
         else &0)) IN ring_carrier(powser_ring (poly_ring integer_ring (:1))
             (:1)) /\
    (\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (f0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))) IN ring_carrier(powser_ring
           (poly_ring integer_ring (:1)) (:1)) /\
    (\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (g0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))) IN ring_carrier(powser_ring
           (poly_ring integer_ring (:1)) (:1))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[gcl_in_powser1] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
    TRY COND_CASES_TAC THEN
    SIMP_TAC[RING_OF_INT; RING_MUL; RING_POW; RING_0; POLY_VAR_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k z (a * b) IN ring_carrier k /\
                ~(ring_pow k (z:A) (a * b) = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(laurent_field k,laurent_field k)
      (laurent_qexpand k (a * a) o laurent_qtwist k (ring_pow k (z:A) (a * b)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST;
                 RING_HOMOMORPHISM_LAURENT_QEXPAND; MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(powser_ring (poly_ring integer_ring (:1)) (:1))
        ==> laurent_qexpand k (a * a) (laurent_qtwist k (ring_pow k (z:A) (a *
            b))
              ((H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->
                  bool) x)) = (H:((1->num)->((1->num)->int))->((1->num)->A)#
                  ((1->num)->A)->bool) ((\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (x (\v:1. mm one DIV (a * a)))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "H" THEN
    SUBGOAL_THEN `((ev:((1->num)->int)->A) o x) IN ring_carrier(powser_ring k
        (:1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_POWERSERIES_CARRIER_COMPOSE THEN
      EXISTS_TAC `poly_ring integer_ring (:1)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[gcl_qtwist_embed] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) gcl_qexpand_embed o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0; gcl_in_powser1] THEN GEN_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW] THEN
      ASM_SMT_TAC[gcl_in_powser1]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    X_GEN_TAC `mm:1->num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
     `ring_homomorphism(poly_ring integer_ring (:1),k) (ev:((1->num)->int)->
         A)`)] THEN
    SUBGOAL_THEN `(x:(1->num)->((1->num)->int)) (\v:1. mm one DIV (a * a)) IN
                  ring_carrier(poly_ring integer_ring (:1))` ASSUME_TAC THENL
     [ASM_SMT_TAC[gcl_in_powser1]; ALL_TAC] THEN
    MP_TAC(ASSUME
     `ring_homomorphism(poly_ring integer_ring (:1),k) (ev:((1->num)->int)->
         A)`) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; POLY_VAR_UNIV; IN_UNIV]) THEN
    SUBGOAL_THEN `(ev:((1->num)->int)->A) (poly_var integer_ring one) = z`
    SUBST1_TAC THENL
     [EXPAND_TAC "ev" THEN MATCH_MP_TAC POLY_EXTEND_VAR THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ASSUME
     `ring_homomorphism(poly_ring integer_ring (:1),k) (ev:((1->num)->int)->
         A)`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `laurent_qexpand k (a * a) (laurent_qtwist k (ring_pow k (z:A) (a * b))
      (ring_div (laurent_field k) ((H:((1->num)->((1->num)->int))->((1->num)->
          A)#((1->num)->A)->bool) (\mm. ring_of_int (poly_ring integer_ring
          (:1)) ((f0:(1->num)->int) mm))) ((H:((1->num)->((1->num)->int))->
          ((1->num)->A)#((1->num)->A)->bool) (\mm. ring_of_int (poly_ring
          integer_ring (:1)) ((g0:(1->num)->int) mm))))) =
    ring_div (laurent_field k) ((H:((1->num)->((1->num)->int))->((1->num)->A)#
        ((1->num)->A)->bool) (\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (f0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1)))) ((H:((1->num)->((1->num)->
           int))->((1->num)->A)#((1->num)->A)->bool) (\mm. if a * a divides mm
           one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (g0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
       `(laurent_qexpand k (a * a) o laurent_qtwist k (ring_pow k (z:A) (a *
       b)))`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`(H:((1->num)->((1->num)->int))->((1->num)->A)#
        ((1->num)->A)->bool) (\mm. ring_of_int (poly_ring integer_ring (:1))
        ((f0:(1->num)->int) mm))`; `(H:((1->num)->((1->num)->int))->((1->num)->
        A)#((1->num)->A)->bool) (\mm. ring_of_int (poly_ring integer_ring
        (:1)) ((g0:(1->num)->int) mm))`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->
      bool) (\mm. ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then g0 (\v:1. mm one DIV N)
         else &0)) IN ring_carrier(laurent_field k) /\
    (H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->bool) (\mm.
        if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (g0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))) IN
           ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (poly_ring integer_ring (:1)) (:1)`; `k:A ring`;
      `(H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->bool)`;
      `c:num->num->int`; `m:num`;
    `(\mm. ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then f0 (\v:1. mm one DIV N)
         else &0))`; `(\mm. ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then g0 (\v:1. mm one DIV N)
         else &0))`; `(\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (f0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1)))`; `(\mm. if a * a divides mm
           one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (g0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1)))`]
           LAURENT_ZPOLY2_DIV_CLEAR_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q ==> r) ==> (p ==> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(BETA_RULE(SPEC `\m:1->num. if N divides m one
          then (g0:(1->num)->int) (\v:1. m one DIV N) else &0`
        (ASSUME `!h:(1->num)->int. int_series_c (k:A ring) h =
     (H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->bool) (\mm.
         ring_of_int (poly_ring integer_ring (:1)) (h mm))`))) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(MP (SPEC `(\mm. ring_of_int (poly_ring integer_ring (:1))
        ((g0:(1->num)->int) mm))` (ASSUME `!x. x IN ring_carrier(powser_ring
        (poly_ring integer_ring (:1)) (:1))
        ==> laurent_qexpand k (a * a) (laurent_qtwist k (ring_pow k (z:A) (a *
            b))
              ((H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->
                  bool) x)) = (H:((1->num)->((1->num)->int))->((1->num)->A)#
                  ((1->num)->A)->bool) ((\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (x (\v:1. mm one DIV (a * a)))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))))`))
      (ASSUME `(\mm. ring_of_int (poly_ring integer_ring (:1)) ((g0:(1->num)->
          int) mm)) IN ring_carrier(powser_ring (poly_ring integer_ring (:1))
          (:1))`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC `g0:(1->num)->int` (ASSUME `!h:(1->num)->int. int_series_c
        (k:A ring) h =
     (H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->bool) (\mm.
         ring_of_int (poly_ring integer_ring (:1)) (h mm))`)) THEN
    DISCH_THEN(fun th -> SUBST1_TAC(SYM th) THEN
      SUBGOAL_THEN `int_series_c (k:A ring) g0 IN ring_carrier(laurent_field k)`
      ASSUME_TAC THENL [REWRITE_TAC[th] THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
        `(laurent_qexpand k (a * a) o laurent_qtwist k (ring_pow k (z:A) (a *
        b)))`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 (laurent_field (k:A ring))`) THEN
      REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
        `ring_homomorphism(laurent_field k,laurent_field k) (laurent_qexpand k
            (a * a) o laurent_qtwist k (ring_pow k (z:A) (a * b)))`)] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM o_THM] THEN
      MP_TAC(MP (ISPECL [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
        `(laurent_qexpand k (a * a) o laurent_qtwist k (ring_pow k (z:A) (a *
            b)))`; `int_series_c (k:A ring) g0`] RING_MONOMORPHISM_EQ_0)
        (CONJ (ASSUME `ring_monomorphism(laurent_field k,laurent_field k)
            (laurent_qexpand k (a * a) o laurent_qtwist k (ring_pow k (z:A) (a
            * b)))`)
              (ASSUME `int_series_c (k:A ring) g0 IN
                       ring_carrier(laurent_field k)`))) THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_sum (powser_ring (poly_ring integer_ring (:1)) (:1))
      (0..m) (\i. ring_sum (powser_ring (poly_ring integer_ring (:1)) (:1))
      (0..m) (\j.
     ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_of_int
         (powser_ring (poly_ring integer_ring (:1)) (:1)) (c i j)) (ring_mul
         (powser_ring (poly_ring integer_ring (:1)) (:1))
      (ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_pow
          (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm. ring_of_int
          (poly_ring integer_ring (:1))
        (if N divides mm one then f0 (\v:1. mm one DIV N)
         else &0)) j) (ring_pow (powser_ring (poly_ring integer_ring (:1))
             (:1)) (\mm. ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then g0 (\v:1. mm one DIV N)
         else &0)) (m - j)))
      (ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_pow
          (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm. if a * a
          divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (f0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))) i) (ring_pow (powser_ring
           (poly_ring integer_ring (:1)) (:1)) (\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (g0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))) (m - i))))))
     IN ring_carrier(powser_ring (poly_ring integer_ring (:1)) (:1))`
         ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(H:((1->num)->((1->num)->int))->((1->num)->A)#((1->num)->A)->
      bool) (ring_sum (powser_ring (poly_ring integer_ring (:1)) (:1)) (0..m)
      (\i. ring_sum (powser_ring (poly_ring integer_ring (:1)) (:1)) (0..m) (\j.
     ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_of_int
         (powser_ring (poly_ring integer_ring (:1)) (:1)) (c i j)) (ring_mul
         (powser_ring (poly_ring integer_ring (:1)) (:1))
      (ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_pow
          (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm. ring_of_int
          (poly_ring integer_ring (:1))
        (if N divides mm one then f0 (\v:1. mm one DIV N)
         else &0)) j) (ring_pow (powser_ring (poly_ring integer_ring (:1))
             (:1)) (\mm. ring_of_int (poly_ring integer_ring (:1))
        (if N divides mm one then g0 (\v:1. mm one DIV N)
         else &0)) (m - j)))
      (ring_mul (powser_ring (poly_ring integer_ring (:1)) (:1)) (ring_pow
          (powser_ring (poly_ring integer_ring (:1)) (:1)) (\mm. if a * a
          divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (f0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))) i) (ring_pow (powser_ring
           (poly_ring integer_ring (:1)) (:1)) (\mm. if a * a divides mm one
       then ring_mul (poly_ring integer_ring (:1))
             (ring_of_int (poly_ring integer_ring (:1))
               (g0 (\v:1. mm one DIV (a * a))))
             (ring_pow (poly_ring integer_ring (:1))
               (poly_var integer_ring one)
               ((a * b) * (mm one DIV (a * a))))
       else ring_0 (poly_ring integer_ring (:1))) (m - i)))))))
     = ring_0 (laurent_field k)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> (p <=> q)`) THEN
    W(fun (asl,w) ->
      let e = lhand(lhand w) in
      SUBGOAL_THEN (mk_comb(mk_comb(`(IN):(((1->num)->A)#((1->num)->A)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)->bool`, e),
        `ring_carrier(laurent_field(k:A ring))`)) ASSUME_TAC) THENL
     [REWRITE_TAC[LAURENT_ZPOLY2; RING_SUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                 RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  EXPAND_TAC "H" THEN
  W(MP_TAC o PART_MATCH (lhand o lhand o rand)
    (ISPECL [`powser_ring (k:A ring) (:1)`; `laurent_field (k:A ring)`]
       RING_MONOMORPHISM_EQ_0) o lhand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC IN_RING_POWERSERIES_CARRIER_COMPOSE THEN
    EXISTS_TAC `poly_ring integer_ring (:1)` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; poly_const; FUN_EQ_THM; o_THM;
              COND_ID]);;

(* The vanishing of Phi(., j(q^N)) at the coset conjugates over C at         *)
(* one primitive N-th root of unity transfers to any field k and any         *)
(* primitive N-th root z of unity in k.                                      *)
let MODULAR_POLYNOMIAL_DATA_FORALL_ISROOT_COSETCONJ_JQMODC_OF_COMPLEX = prove
 (`!N (c:num->num->int) m.
     ~(N = 0) /\
     (?zc. zc IN ring_carrier complex_ring /\ ring_order complex_ring zc = N /\
           !t. t IN modular_primcosetreps N
               ==> laurent_zpoly2 complex_ring c m
                     (laurent_qexpand complex_ring N (modular_jq complex_ring))
                     (laurent_cosetconj complex_ring zc
                        (modular_jq complex_ring) t) =
                   ring_0 (laurent_field complex_ring))
     ==> !(k:A ring) z.
           field k /\ z IN ring_carrier k /\ ring_order k z = N
           ==> !t. t IN modular_primcosetreps N
                   ==> laurent_zpoly2 k c m
                         (laurent_qexpand k N (modular_jq k))
                         (laurent_cosetconj k z (modular_jq k) t) =
                       ring_0 (laurent_field k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `zc:complex` STRIP_ASSUME_TAC)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `d:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a:num,b:num,d:num)`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_MODULAR_PRIMCOSETREPS; MULT_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `~(zc = ring_0 complex_ring) /\ ~(z:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `ring_order complex_ring zc = N`;
      UNDISCH_TAC `ring_order k (z:A) = N`] THEN
    ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COSETCONJ_TRIPLE] THEN
  ASM_SIMP_TAC[MODULAR_JQ_RATIO; FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun th ->
    MP_TAC(PART_MATCH (lhand o rand) MODULAR_JQ_COSETCONJ_ZPOLY2_NUMERATOR
      (concl th)) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; MODULAR_JQ_DENOM_NONZERO; th]) THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULAR_JQ_COSETCONJ_ZPOLY2_NUMERATOR o
    snd) THEN
  ASM_SIMP_TAC[MODULAR_JQ_DENOM_NONZERO] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `mm:1->num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `mm:1->num`) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `complex_ring` INTEGER_POLY_ROOT_OF_ORDER_TRANSFER) THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `zc:complex`] THEN
  ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  SUBGOAL_THEN
   `!(f:(1->num)->((1->num)->int)) (n:1->num).
      f IN ring_carrier(powser_ring (poly_ring integer_ring (:1)) (:1))
      ==> f n IN ring_carrier(poly_ring integer_ring (:1))`
  MATCH_MP_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                INFINITE; FINITE_MONOMIAL_VARS_1] THEN MESON_TAC[];
    REWRITE_TAC[RING_SUM]]);;

prioritize_real();;

the_interface := modcurve_cosetconjtransfer_saved_interface;;
