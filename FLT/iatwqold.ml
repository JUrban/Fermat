(* ========================================================================= *)
(* The q-old comparison hypothesis of Ihara avoidance (ia_tw_qold_hyp of     *)
(* FLT/iaavoid.ml) at every Taylor-Wiles level, derived from the level       *)
(* comparison COHCARRIER_ML_AT_TW_QOLD_EQUIV of FLT/cohtwqold.ml.            *)
(* ========================================================================= *)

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
needs "Library/binomial.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_det.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/integer.ml";;
needs "Library/isum.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "Library/group_cohomology.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "Library/representations.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "ANT/integral_primes.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/integral.ml";;
needs "Algebra/nullstellensatz.ml";;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/flatness.ml";;
needs "Algebra/cohenmacaulay.ml";;
needs "Algebra/kahler.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/galois.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Algebra/hopf.ml";;
needs "Library/dickson.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Algebra/powseries.ml";;
needs "FLT/cohtwqold.ml";;
needs "FLT/iaavoid.ml";;
needs "FLT/qbarunram_reps.ml";;

(* ------------------------------------------------------------------------- *)
(* Discharge of ia_tw_qold_hyp: the head's hypotheses plus three call-site   *)
(* hypotheses (every prime in S gives an ideal in Sg, alg maps r onto k, and *)
(* thetabar is 1 on the diamonds). For q in a TW set Q: q is outside S and   *)
(* prime to N, q = 1 in k (p lies in the kernel of alg), and a root al q of  *)
(* X^2 - T_q X + q is not a double root (distinct Frobenius eigenvalues).    *)
(* ------------------------------------------------------------------------- *)

let IA_TW_QOLD_HYP_DISCHARGE =
  let iaq_char_one = prove
   (`!(r:R ring) (k:K ring) (alg:R->K) p n q.
       local_ring r /\ field k /\ ring_homomorphism (r,k) alg /\
       IMAGE alg (ring_carrier r) = ring_carrier k /\ prime p /\
       ~ring_unit r (ring_of_num r p) /\ 1 <= n /\ (q == 1) (mod (p EXP n))
       ==> ring_of_num k q = ring_1 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num (k:K ring) p = ring_0 k` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
      MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `alg:R->K`]
        MAXIMAL_IDEAL_EPIMORPHISM_KERNEL) THEN
      ASM_REWRITE_TAC[ring_epimorphism] THEN
      ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
      REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_of_num (r:R ring) p`) THEN
      ASM_REWRITE_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG_TO_1]) THEN
    STRIP_TAC THENL
     [UNDISCH_TAC `p EXP n = 1` THEN ASM_REWRITE_TAC[EXP_EQ_1] THEN
      ASM_MESON_TAC[PRIME_1];
      ASM_REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_EXP;
                      RING_OF_NUM_1] THEN
      ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO; RING_OF_NUM;
                   RING_ADD_RZERO; RING_1]]) in
  let iaq_two_alpha = prove
   (`!(k:K ring) a x y.
       field k /\ a IN ring_carrier k /\ x IN ring_carrier k /\
       y IN ring_carrier k /\ ~(x = y) /\
       ring_add k (ring_pow k a 2) (ring_mul k x y) =
       ring_mul k (ring_add k x y) a
       ==> ~(ring_mul k (ring_of_num k 2) a = ring_add k x y)`,
    FIELD_TAC) in
  let iaq_frob_exists = prove
   (`!(qb:A ring) q.
       qbar_setting qb /\ prime q
       ==> ?v m f. valuation_lies_over qb (v,m) q /\
                   is_frobenius_at (subfield_generated qb {},qb) I
                     (v,m) q f`,
    REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `valuation_lies_over (qb:A ring) (v,m) q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`]
      IS_FROBENIUS_AT_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) in
  prove
   (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
      (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K).
       prime p /\ field k /\ ring_homomorphism (r,k) alg /\ ia2_ca_hyp r /\
       ~ring_unit r (ring_of_num r p) /\
       (!g:num+int. thetabar g IN ring_carrier k) /\
       qbar_setting qb /\ ~(N = 0) /\
       (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
       (!l. prime l /\ l divides N * p
            ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb l} IN Sg) /\
       ia_theta_frob qb rb k S thetabar /\
       (!l. prime l /\ l IN S
            ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb l} IN Sg) /\
       IMAGE alg (ring_carrier r) = ring_carrier k /\
       (!d:int. thetabar (INR d) = ring_1 k)
       ==> ia_tw_qold_hyp qb rb Sg r p N Tp S k alg thetabar`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ia_tw_qold_hyp] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `Q:num->bool`; `al:num->K`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
    SUBGOAL_THEN `!v:num. v IN (Tp:num->bool) ==> v divides (N:num)`
      ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `tw_set (qb:A ring) (k:K ring) rb Sg p n Q` THEN
    REWRITE_TAC[tw_set] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!q. q IN Q
          ==> prime q /\ ~(q IN S) /\ ~(q divides N) /\
              ring_of_num k q = ring_1 k /\
              (al:num->K) q IN ring_carrier k /\
              ring_add k (ring_pow k (al q) 2)
                (ring_mul k (ring_of_num k q) (thetabar (INR (&q:int)))) =
              ring_mul k (thetabar (INL q)) (al q) /\
              ~(ring_mul k (ring_of_num k 2) (al q) = thetabar (INL q))`
    ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      UNDISCH_TAC `ia_tw_alpha (k:K ring) thetabar Q al` THEN
      REWRITE_TAC[ia_tw_alpha] THEN
      DISCH_THEN(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `~(q IN (S:num->bool)) /\ ~(q divides N)`
        STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN DISCH_TAC THEN
        UNDISCH_TAC
         `~(ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
             {})) {ring_of_num qb q} IN Sg)` THEN
        REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th ->
          MATCH_MP_TAC th THEN ASM_SIMP_TAC[DIVIDES_RMUL] THEN NO_TAC);
        ASM_REWRITE_TAC[]] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC iaq_char_one THEN
        MAP_EVERY EXISTS_TAC [`r:R ring`; `alg:R->K`; `p:num`; `n:num`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`qb:A ring`; `q:num`] iaq_frob_exists) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `f:A->A`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
      UNDISCH_TAC `ia_theta_frob (qb:A ring) rb (k:K ring) S thetabar` THEN
      REWRITE_TAC[ia_theta_frob] THEN
      DISCH_THEN(MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`;
                                 `f:A->A`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
      MATCH_MP_TAC iaq_two_alpha THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:R ring`; `{a | a IN ring_carrier (r:R ring) /\ ~ring_unit r a}`;
      `p:num`; `N:num`; `Tp:num->bool`; `S:num->bool`; `k:K ring`;
      `alg:R->K`; `thetabar:num+int->K`; `Q:num->bool`; `al:num->K`]
     COHCARRIER_ML_AT_TW_QOLD_EQUIV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
      REWRITE_TAC[ia_tw_theta; restrict_scalars; o_THM] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]]);;
