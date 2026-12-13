(* ========================================================================= *)
(* The orbit-sum identities of the toric points of modular_toricpoint.       *)
(*                                                                           *)
(* modular_toricpoint k p c (FLT/modcurve_tateslots.ml) is a pair of         *)
(* Laurent series. For z of order l <> 0, c <> 0,                            *)
(* c^l <> 1 and ring_char k = 0, the sum over j < l of the level-1 point     *)
(* at c z^j minus the sum over 1 <= j < l of the level-1 point at z^j is,    *)
(* in the fst component, l^2 times the level-l fst at c^l plus the constant  *)
(* (l^2 - 1)/12, and in the snd component l^3 times the level-l snd plus     *)
(* l^2(l - 1)/2 times the level-l fst minus (l^2 - 1)/24. Route: compare     *)
(* Laurent coefficients (LAURENT_COEFF_EQ); at q^m, m >= 1, the divisor      *)
(* sums of MODULAR_TORICPOINT_FST_COEFF_MUL and                              *)
(* MODULAR_TORICPOINT_SND_COEFF_MUL_EQ_SUM_DIVISORS are reindexed by         *)
(* RING_SUM_DIVIDES_RESTRICT_MUL after the orbit sums of powers              *)
(* (RING_SUM_ORBIT_POW); the constant terms come from the closed forms of    *)
(* the sums of y/(1 - y)^2 and y^2/(1 - y)^3 over the orbit of c and over    *)
(* the nontrivial roots of unity. The forms with l <> 0, ring_order k z = l  *)
(* and ring_char k = 0 are used.                                             *)
(* General lemmas are named as proved. No new                                *)
(* definitions, overloads or infixes.                                        *)
(*                                                                           *)
(* Numeral priority: num, pinned after the needs; the interface is           *)
(* restored at the end.                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 17 theorems of this file are kept.  *)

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
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecdivisor.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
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
needs "Elliptic/descent2.ml";;
needs "Elliptic/posdef.ml";;
needs "Elliptic/descent3.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/ectorsion.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/frey.ml";;
needs "Elliptic/minimal.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Algebra/powseries.ml";;
needs "Elliptic/formalgroup.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Elliptic/ectatepar.ml";;
needs "Elliptic/ecaddlaws.ml";;
needs "Elliptic/ectateseries.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "FLT/modcurve_tateslots.ml";;
needs "FLT/modcurve_basechangefix.ml";;

let modcurve_toricorbit_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* Carrier conditions of ring expressions.                                   *)
let TORICORBIT_CARR_TAC =
  REPEAT STRIP_TAC THEN BETA_TAC THEN
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC RING_SUM; FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_ACCEPT_TAC RING_0; MATCH_ACCEPT_TAC RING_1;
    MATCH_ACCEPT_TAC RING_OF_NUM; MATCH_MP_TAC RING_POW;
    MATCH_MP_TAC RING_INV; MATCH_MP_TAC RING_NEG;
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC;
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC;
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC;
    MATCH_MP_TAC RING_DIV THEN CONJ_TAC]);;

(* Rewrite with a conditional ring_sum lemma, proving its side conditions.   *)
let TORICORBIT_SUMRW_TAC th =
  let rw = PART_MATCH (lhand o rand) th in
  W(fun (asl,w) ->
     let tm = find_term (fun t -> can rw t) w in
     MP_TAC(rw tm) THEN ANTS_TAC THENL
      [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
       DISCH_THEN SUBST1_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Orbit sums of powers and of rational functions over roots of unity.       *)
(* ------------------------------------------------------------------------- *)

(* General lemma: sum over j < l of (a z^j)^e, z of order l.                 *)
let RING_SUM_ORBIT_POW = prove
 (`!(r:A ring) z l a e.
     integral_domain r /\ z IN ring_carrier r /\ ring_order r z = l /\
     ~(l = 0) /\ a IN ring_carrier r
     ==> ring_sum r {j | j < l}
           (\j. ring_pow r (ring_mul r a (ring_pow r z j)) e) =
         if l divides e then ring_mul r (ring_of_num r l) (ring_pow r a e)
         else ring_0 r`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; RING_POW; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `l:num`; `e:num`]
    RING_SUM_ROOT_OF_UNITY_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; RING_OF_NUM; RING_MUL_SYM]);;

(* General lemma: (1 - y) times a binomial power sum.                        *)
let RING_MUL_ONE_SUB_BINOM_GEOMETRIC = prove
 (`!(r:A ring) y n k.
     y IN ring_carrier r
     ==> ring_mul r (ring_sub r (ring_1 r) y)
           (ring_sum r {i | i < n}
              (\i. ring_mul r (ring_of_num r (binom(i + k + 1,k + 1)))
                              (ring_pow r y i))) =
         ring_sub r
           (ring_sum r {i | i < n}
              (\i. ring_mul r (ring_of_num r (binom(i + k,k)))
                              (ring_pow r y i)))
           (ring_mul r (ring_of_num r (binom(n + k,k + 1))) (ring_pow r y n))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; RING_SUM_CLAUSES; ADD_CLAUSES] THEN
    SIMP_TAC[BINOM_LT; ARITH_RULE `k < k + 1`; RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_POW; RING_SUB_REFL;
                 RING_SUB; RING_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
               RING_MUL; RING_OF_NUM; RING_POW] THEN
  REWRITE_TAC[ARITH_RULE `SUC n + k = n + k + 1`; ring_pow] THEN
  SUBGOAL_THEN `binom(n + k + 1,k + 1) = binom(n + k,k) + binom(n + k,k + 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ADD1; ADD_CLAUSES; binom] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_NUM_ADD] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
  MAP_EVERY ABBREV_TAC
   [`S1 = ring_sum r {i | i < n}
            (\i. ring_mul r (ring_of_num r (binom(i + k + 1,k + 1)))
                            (ring_pow r (y:A) i))`;
    `S0 = ring_sum r {i | i < n}
            (\i. ring_mul r (ring_of_num r (binom(i + k,k)))
                            (ring_pow r (y:A) i))`] THEN
  SUBGOAL_THEN `(S0:A) IN ring_carrier r /\ (S1:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S0"; "S1"] THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `binom(n + k,k)`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `binom(n + k,k + 1)`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A`; `n:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN RING_TAC THEN REWRITE_TAC[RING_SUM]);;

(* General lemma: orbit sum of a polynomial of degree < l.                   *)
let RING_SUM_ORBIT_POLY_LT = prove
 (`!(r:A ring) z l c (a:num->A).
     integral_domain r /\ z IN ring_carrier r /\ ring_order r z = l /\
     ~(l = 0) /\ c IN ring_carrier r /\ (!i. a i IN ring_carrier r)
     ==> ring_sum r {j | j < l}
           (\j. ring_sum r {i | i < l}
                  (\i. ring_mul r (a i)
                         (ring_pow r (ring_mul r c (ring_pow r z j)) i))) =
         ring_mul r (ring_of_num r l) (a 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ring_sum r {j | j < l}
          (\j. ring_mul r ((a:num->A) i)
                 (ring_pow r (ring_mul r c (ring_pow r z j)) i)) =
        ring_mul r (a i)
          (if l divides i then ring_mul r (ring_of_num r l) (ring_pow r c i)
           else ring_0 r)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\j. ring_pow r (ring_mul r c (ring_pow r z j)) i:A`;
                   `(a:num->A) i`; `{j:num | j < l}`] RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_POW; RING_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUM_ORBIT_POW];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POW THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_POW];
    DISCH_THEN SUBST1_TAC THEN BETA_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {i | i < l}
      (\i. if i = 0 then ring_mul r (ring_of_num r l) (a 0:A)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(i:num) = 0` THEN
    ASM_REWRITE_TAC[DIVIDES_0; RING_POW_0] THENL
     [ASM_SIMP_TAC[RING_MUL_RID; RING_OF_NUM; RING_MUL_SYM];
      SUBGOAL_THEN `~((l:num) divides i)` (fun th -> REWRITE_TAC[th]) THENL
       [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_RZERO]]];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[LE_1; ARITH_RULE `0 < (l:num) <=> ~(l = 0)`; RING_MUL;
                 RING_OF_NUM]]);;

(* General lemma: sum over j < l of y/(1 - y)^2, y = c z^j.                  *)
let RING_SUM_ORBIT_DIV_ONE_SUB_POW_2 =
  let hlem = prove
   (`!(k:A ring) y d0 d1 u L.
       field k /\ y IN ring_carrier k /\ d0 IN ring_carrier k /\
       d1 IN ring_carrier k /\ u IN ring_carrier k /\ L IN ring_carrier k /\
       ~(ring_sub k (ring_1 k) y = ring_0 k) /\
       ~(ring_sub k (ring_1 k) u = ring_0 k) /\
       ring_mul k (ring_sub k (ring_1 k) y) d0 = ring_sub k (ring_1 k) u /\
       ring_mul k (ring_sub k (ring_1 k) y) d1 =
       ring_sub k d0 (ring_mul k L u)
       ==> ring_div k y (ring_pow k (ring_sub k (ring_1 k) y) 2) =
           ring_div k
            (ring_add k (ring_mul k (ring_sub k (ring_1 k) u) d1)
               (ring_mul k (ring_sub k (ring_mul k (ring_add k L (ring_1 k)) u)
                                       (ring_1 k)) d0))
            (ring_pow k (ring_sub k (ring_1 k) u) 2)`,
    FIELD_TAC) in
  prove
   (`!(k:A ring) z l c.
       field k /\ z IN ring_carrier k /\ ring_order k z = l /\ ~(l = 0) /\
       c IN ring_carrier k /\ ~(ring_pow k c l = ring_1 k)
       ==> ring_sum k {j | j < l}
             (\j. ring_div k (ring_mul k c (ring_pow k z j))
                    (ring_pow k (ring_sub k (ring_1 k)
                                   (ring_mul k c (ring_pow k z j))) 2)) =
           ring_mul k (ring_pow k (ring_of_num k l) 2)
             (ring_div k (ring_pow k c l)
                (ring_pow k (ring_sub k (ring_1 k) (ring_pow k c l)) 2))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!j. ring_mul k c (ring_pow k z j) IN ring_carrier (k:A ring)) /\
      (!i j. ring_pow k (ring_mul k c (ring_pow k z j)) i IN ring_carrier k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_MUL]; ALL_TAC] THEN
    ABBREV_TAC `u = ring_pow (k:A ring) c l` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub k (ring_1 k) u = ring_0 (k:A ring))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[];
           ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_pow k (ring_mul k c (ring_pow k z j)) l = (u:A)`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ~(ring_sub k (ring_1 k) (ring_mul k c (ring_pow k z j)) =
            ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_MUL; RING_POW] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\x:A. ring_pow k x l`) THEN
      ASM_REWRITE_TAC[RING_POW_ONE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ring_div (k:A ring) (ring_mul k c (ring_pow k z j))
            (ring_pow k (ring_sub k (ring_1 k)
                           (ring_mul k c (ring_pow k z j))) 2) =
          ring_mul k
            (ring_add k
              (ring_mul k (ring_sub k (ring_1 k) u)
                (ring_sum k {i | i < l}
                  (\i. ring_mul k (ring_of_num k (binom(i + 0 + 1,0 + 1)))
                         (ring_pow k (ring_mul k c (ring_pow k z j)) i))))
              (ring_mul k
                (ring_sub k (ring_mul k (ring_add k (ring_of_num k l)
                                                  (ring_1 k)) u)
                            (ring_1 k))
                (ring_sum k {i | i < l}
                  (\i. ring_mul k (ring_of_num k (binom(i + 0,0)))
                         (ring_pow k (ring_mul k c (ring_pow k z j)) i)))))
            (ring_inv k (ring_pow k (ring_sub k (ring_1 k) u) 2))`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[GSYM ring_div] THEN
      MATCH_MP_TAC hlem THEN
      ASM_SIMP_TAC[RING_SUM; RING_MUL; RING_POW; RING_OF_NUM] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ADD_CLAUSES; binom; RING_OF_NUM_1] THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_POW; RING_MUL] THEN
        MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k z j):A`; `l:num`]
          RING_GEOMETRIC_SUM) THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        MP_TAC(ISPECL [`k:A ring`; `{a:num | a < l}`;
           `\a. ring_pow k (ring_mul k c (ring_pow k z j)) a:A`] RING_SUM) THEN
        MP_TAC(ISPECL [`k:A ring`; `c:A`; `ring_pow k z j:A`] RING_MUL) THEN
        ASM_SIMP_TAC[RING_POW] THEN
        SPEC_TAC(`ring_sum k {i | i < l}
                    (\i. ring_pow k (ring_mul k c (ring_pow k z j)) i):A`,
                 `S:A`) THEN
        GEN_TAC THEN RING_TAC;
        MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k z j):A`; `l:num`;
                       `0:num`] RING_MUL_ONE_SUB_BINOM_GEOMETRIC) THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[ADD_CLAUSES; BINOM_1]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TORICORBIT_SUMRW_TAC RING_SUM_RMUL THEN
    TORICORBIT_SUMRW_TAC RING_SUM_ADD THEN
    TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
    TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `z:A`; `l:num`; `c:A`;
                   `\i. ring_of_num k (binom(i + 0 + 1,0 + 1)):A`]
      RING_SUM_ORBIT_POLY_LT)) THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `z:A`; `l:num`; `c:A`;
                   `\i. ring_of_num k (binom(i + 0,0)):A`]
      RING_SUM_ORBIT_POLY_LT)) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BINOM_REFL; binom; RING_OF_NUM_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`] RING_OF_NUM) THEN
    REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (ring_sub k (ring_1 k) u) 2:A`]
      RING_INV) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1] THEN
    RING_TAC);;

(* General lemma: closed forms of small binomial coefficients.               *)
let BINOM_SMALL_CLOSED_FORMS = prove
 (`!n. binom(n + 1,2) = binom(n,2) + n /\
       2 * binom(n,2) + n = n * n /\
       2 * binom(n + 1,2) = n * (n + 1) /\
       6 * binom(n + 2,3) = n * (n + 1) * (n + 2) /\
       24 * binom(n + 3,4) = n * (n + 1) * (n + 2) * (n + 3)`,
  SUBGOAL_THEN `!n. binom(n + 1,2) = binom(n,2) + n` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ARITH_RULE `n + 1 = SUC n /\ 2 = SUC 1`] THEN
    REWRITE_TAC[binom; BINOM_1] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. 2 * binom(n,2) + n = n * n` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2 = SUC 1`; binom] THEN ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC) THEN ASM_REWRITE_TAC[ADD1] THEN
      CONV_TAC NUM_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. 2 * binom(n + 1,2) = n * (n + 1)` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. 6 * binom(n + 2,3) = n * (n + 1) * (n + 2)` ASSUME_TAC
  THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN SIMP_TAC[BINOM_LT; ARITH] THEN ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n + 1`) THEN
      REWRITE_TAC[ARITH_RULE `SUC n + 2 = SUC(n + 2) /\ 3 = SUC 2`; binom] THEN
      REWRITE_TAC[ARITH_RULE `SUC 2 = 3 /\ (n + 1) + 1 = n + 2`; ADD1] THEN
      CONV_TAC NUM_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 24 * binom(n + 3,4) = n * (n + 1) * (n + 2) * (n + 3)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN SIMP_TAC[BINOM_LT; ARITH] THEN ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n + 1`) THEN
      REWRITE_TAC[ARITH_RULE `SUC n + 3 = SUC(n + 3) /\ 4 = SUC 3`; binom] THEN
      REWRITE_TAC[ARITH_RULE `SUC 3 = 4 /\ (n + 1) + 2 = n + 3`; ADD1] THEN
      CONV_TAC NUM_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* General lemma: sum over j < l of y^2/(1 - y)^3, y = c z^j.                *)
let RING_SUM_ORBIT_DIV_ONE_SUB_POW_3 =
  let divlem = prove
   (`!(k:A ring) t x d.
       field k /\ t IN ring_carrier k /\ x IN ring_carrier k /\
       d IN ring_carrier k /\ ~(t = ring_0 k) /\ ring_mul k t d = x
       ==> d = ring_div k x t`,
    FIELD_TAC) in
  let hlem0 = prove
   (`!(k:A ring) y u L B.
       field k /\ y IN ring_carrier k /\ u IN ring_carrier k /\
       L IN ring_carrier k /\ B IN ring_carrier k /\
       ~(ring_sub k (ring_1 k) y = ring_0 k) /\
       ~(ring_sub k (ring_1 k) u = ring_0 k)
       ==> ring_div k (ring_pow k y 2)
             (ring_pow k (ring_sub k (ring_1 k) y) 3) =
           ring_div k
            (ring_add k
              (ring_add k
                (ring_mul k (ring_pow k (ring_sub k (ring_1 k) u) 2)
                  (ring_div k (ring_sub k (ring_div k (ring_sub k
                    (ring_div k (ring_sub k (ring_1 k) u)
                                (ring_sub k (ring_1 k) y))
                    (ring_mul k L u)) (ring_sub k (ring_1 k) y))
                    (ring_mul k B u)) (ring_sub k (ring_1 k) y)))
                (ring_mul k
                  (ring_mul k
                    (ring_sub k (ring_mul k L u)
                      (ring_mul k (ring_of_num k 2) (ring_sub k (ring_1 k) u)))
                    (ring_sub k (ring_1 k) u))
                  (ring_div k (ring_sub k
                    (ring_div k (ring_sub k (ring_1 k) u)
                                (ring_sub k (ring_1 k) y))
                    (ring_mul k L u)) (ring_sub k (ring_1 k) y))))
              (ring_mul k
                (ring_add k
                  (ring_mul k
                    (ring_sub k (ring_mul k L u)
                      (ring_mul k (ring_of_num k 2) (ring_sub k (ring_1 k) u)))
                    (ring_mul k L u))
                  (ring_mul k
                    (ring_add k (ring_mul k B u) (ring_sub k (ring_1 k) u))
                    (ring_sub k (ring_1 k) u)))
                (ring_div k (ring_sub k (ring_1 k) u)
                            (ring_sub k (ring_1 k) y))))
            (ring_pow k (ring_sub k (ring_1 k) u) 3)`,
    FIELD_TAC) in
  let hlem = prove
   (`!(k:A ring) y d0 d1 d2 u L B.
       field k /\ y IN ring_carrier k /\ d0 IN ring_carrier k /\
       d1 IN ring_carrier k /\ d2 IN ring_carrier k /\ u IN ring_carrier k /\
       L IN ring_carrier k /\ B IN ring_carrier k /\
       ~(ring_sub k (ring_1 k) y = ring_0 k) /\
       ~(ring_sub k (ring_1 k) u = ring_0 k) /\
       ring_mul k (ring_sub k (ring_1 k) y) d0 = ring_sub k (ring_1 k) u /\
       ring_mul k (ring_sub k (ring_1 k) y) d1 =
       ring_sub k d0 (ring_mul k L u) /\
       ring_mul k (ring_sub k (ring_1 k) y) d2 =
       ring_sub k d1 (ring_mul k B u)
       ==> ring_div k (ring_pow k y 2)
             (ring_pow k (ring_sub k (ring_1 k) y) 3) =
           ring_div k
            (ring_add k
              (ring_add k
                (ring_mul k (ring_pow k (ring_sub k (ring_1 k) u) 2) d2)
                (ring_mul k
                  (ring_mul k
                    (ring_sub k (ring_mul k L u)
                      (ring_mul k (ring_of_num k 2) (ring_sub k (ring_1 k) u)))
                    (ring_sub k (ring_1 k) u)) d1))
              (ring_mul k
                (ring_add k
                  (ring_mul k
                    (ring_sub k (ring_mul k L u)
                      (ring_mul k (ring_of_num k 2) (ring_sub k (ring_1 k) u)))
                    (ring_mul k L u))
                  (ring_mul k
                    (ring_add k (ring_mul k B u) (ring_sub k (ring_1 k) u))
                    (ring_sub k (ring_1 k) u))) d0))
            (ring_pow k (ring_sub k (ring_1 k) u) 3)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `d2 = ring_div k (ring_sub k d1 (ring_mul k B u))
                      (ring_sub k (ring_1 k) (y:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC divlem THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `d1 = ring_div k (ring_sub k d0 (ring_mul k L u))
                      (ring_sub k (ring_1 k) (y:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC divlem THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `d0 = ring_div k (ring_sub k (ring_1 k) u)
                      (ring_sub k (ring_1 k) (y:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC divlem THEN ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1];
      ALL_TAC] THEN
    MATCH_MP_TAC hlem0 THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring) z l c.
       field k /\ z IN ring_carrier k /\ ring_order k z = l /\ ~(l = 0) /\
       c IN ring_carrier k /\ ~(ring_pow k c l = ring_1 k)
       ==> ring_sum k {j | j < l}
             (\j. ring_div k (ring_pow k (ring_mul k c (ring_pow k z j)) 2)
                    (ring_pow k (ring_sub k (ring_1 k)
                                   (ring_mul k c (ring_pow k z j))) 3)) =
           ring_div k
             (ring_mul k (ring_of_num k l)
                (ring_add k
                   (ring_mul k (ring_of_num k (binom(l,2))) (ring_pow k c l))
                   (ring_mul k (ring_of_num k (binom(l + 1,2)))
                      (ring_pow k (ring_pow k c l) 2))))
             (ring_pow k (ring_sub k (ring_1 k) (ring_pow k c l)) 3)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!j. ring_mul k c (ring_pow k z j) IN ring_carrier (k:A ring)) /\
      (!i j. ring_pow k (ring_mul k c (ring_pow k z j)) i IN ring_carrier k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_MUL]; ALL_TAC] THEN
    ABBREV_TAC `u = ring_pow (k:A ring) c l` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub k (ring_1 k) u = ring_0 (k:A ring))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[];
           ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_pow k (ring_mul k c (ring_pow k z j)) l = (u:A)`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ~(ring_sub k (ring_1 k) (ring_mul k c (ring_pow k z j)) =
            ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_MUL; RING_POW] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\x:A. ring_pow k x l`) THEN
      ASM_REWRITE_TAC[RING_POW_ONE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ring_div (k:A ring) (ring_pow k (ring_mul k c (ring_pow k z j)) 2)
            (ring_pow k (ring_sub k (ring_1 k)
                           (ring_mul k c (ring_pow k z j))) 3) =
          ring_mul k
           (ring_add k
             (ring_add k
               (ring_mul k (ring_pow k (ring_sub k (ring_1 k) u) 2)
                 (ring_sum k {i | i < l}
                  (\i. ring_mul k (ring_of_num k (binom(i + 2,2)))
                         (ring_pow k (ring_mul k c (ring_pow k z j)) i))))
               (ring_mul k
                 (ring_mul k
                   (ring_sub k (ring_mul k (ring_of_num k l) u)
                     (ring_mul k (ring_of_num k 2) (ring_sub k (ring_1 k) u)))
                   (ring_sub k (ring_1 k) u))
                 (ring_sum k {i | i < l}
                  (\i. ring_mul k (ring_of_num k (binom(i + 1,1)))
                         (ring_pow k (ring_mul k c (ring_pow k z j)) i)))))
             (ring_mul k
               (ring_add k
                 (ring_mul k
                   (ring_sub k (ring_mul k (ring_of_num k l) u)
                     (ring_mul k (ring_of_num k 2) (ring_sub k (ring_1 k) u)))
                   (ring_mul k (ring_of_num k l) u))
                 (ring_mul k
                   (ring_add k (ring_mul k (ring_of_num k (binom(l + 1,2))) u)
                      (ring_sub k (ring_1 k) u))
                   (ring_sub k (ring_1 k) u)))
               (ring_sum k {i | i < l}
                  (\i. ring_mul k (ring_of_num k (binom(i,0)))
                         (ring_pow k (ring_mul k c (ring_pow k z j)) i)))))
           (ring_inv k (ring_pow k (ring_sub k (ring_1 k) u) 3))`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[GSYM ring_div] THEN
      MATCH_MP_TAC hlem THEN
      ASM_SIMP_TAC[RING_SUM; RING_MUL; RING_POW; RING_OF_NUM] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[binom; RING_OF_NUM_1] THEN
        ASM_SIMP_TAC[RING_MUL_LID] THEN
        MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k z j):A`; `l:num`]
          RING_GEOMETRIC_SUM) THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        MP_TAC(ISPECL [`k:A ring`; `{a:num | a < l}`;
           `\a. ring_pow k (ring_mul k c (ring_pow k z j)) a:A`] RING_SUM) THEN
        ASM_SIMP_TAC[RING_POW] THEN
        SPEC_TAC(`ring_sum k {i | i < l}
                    (\i. ring_pow k (ring_mul k c (ring_pow k z j)) i):A`,
                 `S:A`) THEN
        GEN_TAC THEN RING_TAC;
        MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k z j):A`; `l:num`;
                       `0:num`] RING_MUL_ONE_SUB_BINOM_GEOMETRIC) THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        REWRITE_TAC[ADD_CLAUSES; BINOM_1] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `ring_mul k c (ring_pow k z j):A`; `l:num`;
                       `1:num`] RING_MUL_ONE_SUB_BINOM_GEOMETRIC) THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TORICORBIT_SUMRW_TAC RING_SUM_RMUL THEN
    TORICORBIT_SUMRW_TAC RING_SUM_ADD THEN
    TORICORBIT_SUMRW_TAC RING_SUM_ADD THEN
    TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
    TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
    TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `z:A`; `l:num`; `c:A`;
                   `\i. ring_of_num k (binom(i + 2,2)):A`]
      RING_SUM_ORBIT_POLY_LT)) THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `z:A`; `l:num`; `c:A`;
                   `\i. ring_of_num k (binom(i + 1,1)):A`]
      RING_SUM_ORBIT_POLY_LT)) THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `z:A`; `l:num`; `c:A`;
                   `\i. ring_of_num k (binom(i,0)):A`]
      RING_SUM_ORBIT_POLY_LT)) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BINOM_REFL; binom; RING_OF_NUM_1] THEN
    MP_TAC(AP_TERM `ring_of_num (k:A ring)`
      (CONJUNCT1(SPEC `l:num` BINOM_SMALL_CLOSED_FORMS))) THEN
    MP_TAC(AP_TERM `ring_of_num (k:A ring)`
      (CONJUNCT1(CONJUNCT2(SPEC `l:num` BINOM_SMALL_CLOSED_FORMS)))) THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`] RING_OF_NUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `binom(l,2)`] RING_OF_NUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `binom(l + 1,2)`] RING_OF_NUM) THEN
    REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (ring_sub k (ring_1 k) u) 3:A`]
      RING_INV) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1] THEN
    RING_TAC);;

(* General lemma: split off the term j = 0 of a sum over j < l.              *)
let RING_SUM_SPLIT_0_LT = prove
 (`!(r:A ring) l (f:num->A).
     ~(l = 0) /\ (!j. f j IN ring_carrier r)
     ==> ring_sum r {j | j < l} f =
         ring_add r (f 0) (ring_sum r {j | 1 <= j /\ j < l} f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{j | j < l} = 0 INSERT {j | 1 <= j /\ j < l}` SUBST1_TAC
  THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; IN_ELIM_THM; ARITH_RULE `~(1 <= 0)`]);;

(* General lemma: sum over 1 <= j < l of a polynomial at z^j.                *)
let RING_SUM_ROOTS_POLY_LT =
  prove
   (`!(r:A ring) z l (a:num->A).
       integral_domain r /\ z IN ring_carrier r /\ ring_order r z = l /\
       ~(l = 0) /\ (!i. a i IN ring_carrier r)
       ==> ring_sum r {j | 1 <= j /\ j < l}
             (\j. ring_sum r {i | i < l}
                    (\i. ring_mul r (a i) (ring_pow r (ring_pow r z j) i))) =
           ring_sub r (ring_mul r (ring_of_num r l) (a 0))
                      (ring_sum r {i | i < l} a)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(!j. ring_pow r z j IN ring_carrier (r:A ring)) /\
      (!i j. ring_pow r (ring_pow r z j) i IN ring_carrier r)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `z:A`; `l:num`; `ring_1 r:A`; `a:num->A`]
      RING_SUM_ORBIT_POLY_LT) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN
    MP_TAC(BETA_RULE(ISPECL [`r:A ring`; `l:num`;
      `\j. ring_sum r {i | i < l}
             (\i. ring_mul r ((a:num->A) i) (ring_pow r (ring_pow r z j) i))`]
      RING_SUM_SPLIT_0_LT)) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_POW_0] THEN
    SUBGOAL_THEN
     `ring_sum r {i | i < l}
        (\i. ring_mul r (a i) (ring_pow r (ring_1 r) i)) =
      ring_sum r {i | i < l} (a:num->A)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `{i:num | i < l}`; `a:num->A`] RING_SUM) THEN
    MP_TAC(ISPECL [`r:A ring`; `{j:num | 1 <= j /\ j < l}`;
      `\j. ring_sum r {i | i < l}
             (\i. ring_mul r ((a:num->A) i) (ring_pow r (ring_pow r z j) i))`]
      RING_SUM) THEN
    MP_TAC(ISPECL [`r:A ring`; `l:num`] RING_OF_NUM) THEN
    SPEC_TAC(`ring_sum r {j | 1 <= j /\ j < l}
               (\j. ring_sum r {i | i < l}
                      (\i. ring_mul r ((a:num->A) i)
                             (ring_pow r (ring_pow r z j) i)))`, `X:A`) THEN
    SPEC_TAC(`ring_sum r {i | i < l} (a:num->A)`, `Y:A`) THEN
    REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN RING_TAC);;

(* General lemma: the hockey-stick identity in a ring.                       *)
let RING_SUM_BINOM_HOCKEY = prove
 (`!(r:A ring) n k.
     ring_sum r {i | i < n} (\i. ring_of_num r (binom(i + k,k))) =
     ring_of_num r (binom(n + k,k + 1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_1 r:A`; `n:num`; `k:num`]
    RING_MUL_ONE_SUB_BINOM_GEOMETRIC) THEN
  REWRITE_TAC[RING_1; RING_POW_ONE] THEN
  SUBGOAL_THEN
   `!m. ring_sum r {i | i < n}
          (\i. ring_mul r (ring_of_num r (binom(i + m,m))) (ring_1 r)) =
        ring_sum r {i | i < n} (\i. ring_of_num r (binom(i + m,m))):A`
  (fun th -> REWRITE_TAC[th; ARITH_RULE `i + k + 1 = i + (k + 1)`;
    ARITH_RULE `n + k + 1 = n + (k + 1)`])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    SIMP_TAC[RING_MUL_RID; RING_OF_NUM];
    ALL_TAC] THEN
  SIMP_TAC[RING_SUB_REFL; RING_1; RING_MUL_LZERO; RING_SUM; RING_MUL_RID;
           RING_OF_NUM] THEN
  MP_TAC(ISPECL [`r:A ring`; `{i:num | i < n}`;
    `\i. ring_of_num r (binom(i + k,k)):A`] RING_SUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `binom(n + k,k + 1)`] RING_OF_NUM) THEN
  SPEC_TAC(`ring_sum r {i | i < n} (\i. ring_of_num r (binom(i + k,k))):A`,
           `S:A`) THEN
  GEN_TAC THEN RING_TAC);;

(* General lemma: 12 sum_{1 <= j < l} z^j/(1 - z^j)^2 = 1 - l^2.             *)
let RING_SUM_ROOTS_DIV_ONE_SUB_POW_2 =
  let divlem = prove
   (`!(k:A ring) t x d.
       field k /\ t IN ring_carrier k /\ x IN ring_carrier k /\
       d IN ring_carrier k /\ ~(t = ring_0 k) /\ ring_mul k t d = x
       ==> d = ring_div k x t`,
    FIELD_TAC) in
  let invlem = prove
   (`!(k:A ring) L.
       field k /\ L IN ring_carrier k /\ ~(L = ring_0 k)
       ==> ring_mul k (ring_pow k L 2) (ring_inv k (ring_pow k L 2)) =
           ring_1 k`,
    FIELD_TAC) in
  let hlem0 = prove
   (`!(k:A ring) y L B.
       field k /\ y IN ring_carrier k /\ L IN ring_carrier k /\
       B IN ring_carrier k /\ ~(ring_sub k (ring_1 k) y = ring_0 k) /\
       ~(L = ring_0 k)
       ==> ring_div k y (ring_pow k (ring_sub k (ring_1 k) y) 2) =
           ring_div k
             (ring_sub k (ring_mul k (ring_add k B L)
                            (ring_div k (ring_sub k (ring_div k (ring_0 k)
                              (ring_sub k (ring_1 k) y)) L) (ring_sub k (ring_1
                              k) y)))
                         (ring_mul k L
                            (ring_div k (ring_sub k (ring_div k (ring_sub k
                              (ring_div k (ring_0 k) (ring_sub k (ring_1 k) y))
                              L) (ring_sub k (ring_1 k) y)) B) (ring_sub k
                              (ring_1 k) y))))
             (ring_pow k L 2)`,
    FIELD_TAC) in
  let hlem = prove
   (`!(k:A ring) y d0 d1 d2 L B.
       field k /\ y IN ring_carrier k /\ d0 IN ring_carrier k /\
       d1 IN ring_carrier k /\ d2 IN ring_carrier k /\
       L IN ring_carrier k /\ B IN ring_carrier k /\
       ~(ring_sub k (ring_1 k) y = ring_0 k) /\ ~(L = ring_0 k) /\
       ring_mul k (ring_sub k (ring_1 k) y) d0 = ring_0 k /\
       ring_mul k (ring_sub k (ring_1 k) y) d1 = ring_sub k d0 L /\
       ring_mul k (ring_sub k (ring_1 k) y) d2 = ring_sub k d1 B
       ==> ring_div k y (ring_pow k (ring_sub k (ring_1 k) y) 2) =
           ring_div k
             (ring_sub k (ring_mul k (ring_add k B L) d1) (ring_mul k L d2))
             (ring_pow k L 2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `d2 = ring_div k (ring_sub k d1 B) (ring_sub k (ring_1 k) (y:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC divlem THEN ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `d1 = ring_div k (ring_sub k d0 L) (ring_sub k (ring_1 k) (y:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC divlem THEN ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `d0 = ring_div k (ring_0 k) (ring_sub k (ring_1 k) (y:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC divlem THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC hlem0 THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring) z l.
       field k /\ z IN ring_carrier k /\ ring_order k z = l /\
       ~(ring_of_num k l = ring_0 k)
       ==> ring_mul k (ring_of_num k 12)
             (ring_sum k {j | 1 <= j /\ j < l}
               (\j. ring_div k (ring_pow k z j)
                      (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 2)))
                        =
           ring_sub k (ring_1 k) (ring_pow k (ring_of_num k l) 2)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k l = ring_0 (k:A ring))` THEN
      ASM_REWRITE_TAC[RING_OF_NUM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!j. ring_pow k z j IN ring_carrier (k:A ring)) /\
      (!i j. ring_pow k (ring_pow k z j) i IN ring_carrier k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. ring_pow k (ring_pow k z j) l = ring_1 (k:A ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[RING_POW_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j < l
          ==> ~(ring_sub k (ring_1 k) (ring_pow k z j) = ring_0 (k:A ring))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC
       `ring_sub k (ring_1 k) (ring_pow k z j) = ring_0 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_POW] THEN
      DISCH_THEN(ASSUME_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`] RING_POW_EQ_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j < l
          ==> ring_div k (ring_pow k z j)
                (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 2) =
              ring_mul (k:A ring)
                (ring_sub k
                  (ring_mul k (ring_add k (ring_of_num k (binom(l + 1,2)))
                    (ring_of_num k l))
                    (ring_sum k {i | i < l}
              (\i. ring_mul k (ring_of_num k (binom(i + 1,1)))
                     (ring_pow k (ring_pow k z j) i))))
                  (ring_mul k (ring_of_num k l)
                    (ring_sum k {i | i < l}
              (\i. ring_mul k (ring_of_num k (binom(i + 2,2)))
                     (ring_pow k (ring_pow k z j) i)))))
                (ring_inv k (ring_pow k (ring_of_num k l) 2))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ring_div] THEN
      MATCH_MP_TAC hlem THEN
      EXISTS_TAC
       `ring_sum (k:A ring) {i | i < l}
              (\i. ring_mul k (ring_of_num k (binom(i,0)))
                     (ring_pow k (ring_pow k z j) i))` THEN
      ASM_SIMP_TAC[RING_SUM; RING_POW; RING_OF_NUM] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[binom; RING_OF_NUM_1] THEN
        ASM_SIMP_TAC[RING_MUL_LID] THEN
        MP_TAC(ISPECL [`k:A ring`; `ring_pow k z j:A`; `l:num`]
          RING_GEOMETRIC_SUM) THEN
        ASM_SIMP_TAC[RING_POW] THEN
        MP_TAC(ISPECL [`k:A ring`; `{a:num | a < l}`;
           `\a. ring_pow k (ring_pow k z j) a:A`] RING_SUM) THEN
        SPEC_TAC(`ring_sum k {i | i < l} (\i. ring_pow k (ring_pow k z j) i):A`,
                 `S:A`) THEN
        GEN_TAC THEN MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`] RING_POW) THEN
        ASM_REWRITE_TAC[] THEN RING_TAC;
        MP_TAC(ISPECL [`k:A ring`; `ring_pow k z j:A`; `l:num`;
                       `0:num`] RING_MUL_ONE_SUB_BINOM_GEOMETRIC) THEN
        ASM_SIMP_TAC[RING_POW] THEN
        REWRITE_TAC[ADD_CLAUSES; BINOM_1] THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_OF_NUM];
        MP_TAC(ISPECL [`k:A ring`; `ring_pow k z j:A`; `l:num`;
                       `1:num`] RING_MUL_ONE_SUB_BINOM_GEOMETRIC) THEN
        ASM_SIMP_TAC[RING_POW] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_OF_NUM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum k {j | 1 <= j /\ j < l}
        (\j. ring_div k (ring_pow k z j)
               (ring_pow k (ring_sub k (ring_1 k) (ring_pow k z j)) 2)) =
      ring_sum (k:A ring) {j | 1 <= j /\ j < l}
        (\j. ring_mul (k:A ring)
                (ring_sub k
                  (ring_mul k (ring_add k (ring_of_num k (binom(l + 1,2)))
                    (ring_of_num k l))
                    (ring_sum k {i | i < l}
              (\i. ring_mul k (ring_of_num k (binom(i + 1,1)))
                     (ring_pow k (ring_pow k z j) i))))
                  (ring_mul k (ring_of_num k l)
                    (ring_sum k {i | i < l}
              (\i. ring_mul k (ring_of_num k (binom(i + 2,2)))
                     (ring_pow k (ring_pow k z j) i)))))
                (ring_inv k (ring_pow k (ring_of_num k l) 2)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TORICORBIT_SUMRW_TAC RING_SUM_RMUL THEN
    TORICORBIT_SUMRW_TAC RING_SUM_SUB THEN
    TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
    TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `z:A`; `l:num`;
                   `\i. ring_of_num k (binom(i + 2,2)):A`]
      RING_SUM_ROOTS_POLY_LT)) THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `z:A`; `l:num`;
                   `\i. ring_of_num k (binom(i + 1,1)):A`]
      RING_SUM_ROOTS_POLY_LT)) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[RING_SUM_BINOM_HOCKEY] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[BINOM_REFL; RING_OF_NUM_1] THEN
    MP_TAC(AP_TERM `ring_of_num (k:A ring)`
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `l:num` BINOM_SMALL_CLOSED_FORMS)))))
        THEN
    MP_TAC(AP_TERM `ring_of_num (k:A ring)`
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2
        (SPEC `l:num` BINOM_SMALL_CLOSED_FORMS)))))) THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_num k l:A`] invlem) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`] RING_OF_NUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `binom(l + 1,2)`] RING_OF_NUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `binom(l + 2,3)`] RING_OF_NUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k (ring_of_num k l) 2:A`]
      RING_INV) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
    RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Divisor sums and orders.                                                  *)
(* ------------------------------------------------------------------------- *)

(* General lemma: a divisor sum restricted to multiples of l.                *)
let RING_SUM_DIVIDES_RESTRICT_MUL = prove
 (`!(r:A ring) (f:num->A) l m.
        ~(l = 0)
        ==> ring_sum r {e | e divides m /\ ~(m = 0)}
              (\e. if l divides e then f e else ring_0 r) =
            if l divides m
            then ring_sum r {d | d divides m DIV l /\ ~(m DIV l = 0)}
                   (\d. f(l * d))
            else ring_0 r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST1_TAC o
      REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN
     `{x | x IN {e | e divides l * q /\ ~(l * q = 0)} /\ l divides x} =
      IMAGE (\d. l * d) {d | d divides q /\ ~(q = 0)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
          (X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o REWRITE_RULE[divides])) THEN
        EXISTS_TAC `d:num` THEN ASM_MESON_TAC[DIVIDES_LMUL2_EQ];
        DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[DIVIDES_LMUL2_EQ] THEN
        REWRITE_TAC[divides] THEN MESON_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC]
       THEN
    REWRITE_TAC[o_DEF];
    MATCH_MP_TAC(SMT[RING_SUM_CLAUSES]
     `s = {} ==> ring_sum r s (f:num->A) = ring_0 r`) THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    ASM_MESON_TAC[DIVIDES_TRANS]]);;

(* General lemma: a unit and its inverse have the same order.                *)
let RING_ORDER_INV = prove
 (`!r x:A. ring_unit r x ==> ring_order r (ring_inv r x) = ring_order r x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE; RING_INV; GSYM RING_INV_POW] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `x:A`; `ring_order r (x:A)`]
    RING_ORDER_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `ring_unit r (ring_pow r (x:A) n)` MP_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_POW]; ALL_TAC] THEN
  MESON_TAC[RING_INV_INV; RING_INV_1]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients q^m, m >= 1, of the orbit sums of toric points.              *)
(* ------------------------------------------------------------------------- *)

(* Coefficient &m (m <> 0) of the fst orbit-sum identity.                    *)
let MODULAR_TORICPOINT_FST_ORBIT_COEFF = prove
 (`!(k:A ring) l z c m.
     field k /\ ~(l = 0) /\ z IN ring_carrier k /\ ring_order k z = l /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\ ~(m = 0)
     ==> ring_sub k
          (ring_sum k {j | j < l}
            (\j. laurent_coeff k (&m)
                   (FST(modular_toricpoint k 1
                          (ring_mul k c (ring_pow k z j))))))
          (ring_sum k {j | 1 <= j /\ j < l}
            (\j. laurent_coeff k (&m)
                   (FST(modular_toricpoint k 1 (ring_pow k z j))))) =
         ring_mul k (ring_pow k (ring_of_num k l) 2)
          (laurent_coeff k (&m)
             (FST(modular_toricpoint k l (ring_pow k c l))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order k (ring_0 k:A) = l` THEN
    ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_order k (ring_inv k z:A) = l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_ORDER_INV; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> laurent_coeff k (&m) (FST(modular_toricpoint k 1 x)) =
              ring_sum k {e | e divides m /\ ~(m = 0)}
               (\e. ring_mul k (ring_of_num k e)
                     (ring_sub k
                        (ring_add k (ring_pow k x e)
                                    (ring_pow k (ring_inv k x) e))
                        (ring_of_num k 2)))`
   (fun th -> SIMP_TAC[th; RING_MUL; RING_POW; ASSUME `c:A IN ring_carrier k`;
                       ASSUME `z:A IN ring_carrier k`]) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `1`; `x:A`; `m:num`]
      MODULAR_TORICPOINT_FST_COEFF_MUL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {e:num | e divides m /\ ~(m = 0)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {j:num | 1 <= j /\ j < l}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < l}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `!e. ring_sub (k:A ring)
         (ring_sum k {j | j < l}
           (\a. ring_mul k (ring_of_num k e)
                 (ring_sub k
                   (ring_add k
                     (ring_pow k (ring_mul k (c:A) (ring_pow k (z:A) a)) e)
                     (ring_pow k (ring_inv k (ring_mul k c (ring_pow k z a)))
                        e))
                   (ring_of_num k 2))))
         (ring_sum k {j | 1 <= j /\ j < l}
           (\a. ring_mul k (ring_of_num k e)
                 (ring_sub k
                   (ring_add k (ring_pow k (ring_pow k z a) e)
                     (ring_pow k (ring_inv k (ring_pow k z a)) e))
                   (ring_of_num k 2)))) =
        if l divides e
        then ring_mul k (ring_of_num k l)
               (ring_mul k (ring_of_num k e)
                 (ring_sub k (ring_add k (ring_pow k c e)
                                         (ring_pow k (ring_inv k c) e))
                             (ring_of_num k 2)))
        else ring_0 k`
   (fun th -> REWRITE_TAC[th]) THENL
  [X_GEN_TAC `e:num` THEN
    SUBGOAL_THEN
       `!a:A. a IN ring_carrier k /\ ~(a = ring_0 k)
              ==> ring_sum k {j | j < l}
                   (\j. ring_mul k (ring_of_num k e)
                     (ring_sub k
                       (ring_add k
                         (ring_pow k (ring_mul k a (ring_pow k z j)) e)
                         (ring_pow k
                           (ring_inv k (ring_mul k a (ring_pow k z j)))
                            e))
                       (ring_of_num k 2))) =
                  ring_mul k (ring_of_num k e)
                   (ring_sub k
                     (ring_add k
                       (if l divides e
                        then ring_mul k (ring_of_num k l) (ring_pow k a e)
                        else ring_0 k)
                       (if l divides e
                        then ring_mul k (ring_of_num k l)
                               (ring_pow k (ring_inv k a) e)
                        else ring_0 k))
                     (ring_mul k (ring_of_num k l) (ring_of_num k 2)))`
       ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_INV_MUL; RING_INV_POW; RING_POW] THEN
        TORICORBIT_SUMRW_TAC RING_SUM_LMUL THEN AP_TERM_TAC THEN
        TORICORBIT_SUMRW_TAC RING_SUM_SUB THEN
        TORICORBIT_SUMRW_TAC RING_SUM_ADD THEN
        ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                     RING_OF_NUM; RING_SUM_ORBIT_POW; RING_INV];
        ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_1 k:A`) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_POW; RING_POW_ONE; RING_INV_1;
                   GSYM TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_1 k:A`) THEN
      SIMP_TAC[RING_1; RING_MUL_LID; RING_POW; RING_POW_ONE; RING_INV_1;
               ASSUME `z:A IN ring_carrier k`] THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING];
        DISCH_TAC] THEN
      W(fun (asl,w) -> let f = rand(rand(lhand w)) in
         MP_TAC(ISPECL [`k:A ring`; `l:num`; f] RING_SUM_SPLIT_0_LT)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN TORICORBIT_CARR_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
      BETA_TAC THEN REWRITE_TAC[RING_POW_0; RING_INV_1; RING_POW_ONE] THEN
    W(fun (asl,w) -> let s1 = rand(lhand(rand w)) in
         SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`, s1),
                               `ring_carrier k:A->bool`)) MP_TAC THENL
          [MATCH_ACCEPT_TAC RING_SUM; SPEC_TAC(s1, `s:A`)]) THEN
      SUBGOAL_THEN `ring_inv k c:A IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      GEN_TAC THEN ASM_CASES_TAC `(l:num) divides e` THEN ASM_REWRITE_TAC[] THEN
      RING_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DIVIDES_RESTRICT_MUL o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `ring_pow k c l:A IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[MODULAR_TORICPOINT_FST_COEFF_OF_NOT_DVD; RING_MUL_RZERO;
                 RING_POW; RING_OF_NUM]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `M:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT; MODULAR_TORICPOINT_FST_COEFF_MUL; LE_1] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS; FINITE_RESTRICT] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN TORICORBIT_CARR_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW; RING_INV_POW; RING_OF_NUM_MUL; RING_INV] THEN
  SUBGOAL_THEN `ring_inv k c:A IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The orbit-sum identities of toric points.                                 *)
(* ------------------------------------------------------------------------- *)

the_interface := modcurve_toricorbit_saved_interface;;
