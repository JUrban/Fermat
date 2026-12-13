(* ========================================================================= *)
(* The Dirichlet coefficients of the Artin L-series:                         *)
(* for a complex representation r of Gal(Qbar/Q) the coefficient             *)
(* at p^e is defined by the Newton recursion from the traces of the powers   *)
(* of a Frobenius at p on the inertia invariants, and the coefficient at n   *)
(* is the product of those at the prime powers exactly dividing n. Basic     *)
(* properties; the trace on the invariants of a finite group as an average   *)
(* of traces; and, for r of finite image, the absolute convergence of the    *)
(* L-series sum_n a(n) / n^s for Re s > 1.                                   *)
(*                                                                           *)
(* Two new definitions; no overloads, no infix or priority changes.          *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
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
needs "Multivariate/infinite_galois.ml";;
needs "Library/products.ml";;
needs "Library/group_cohomology.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/matrixdeformations.ml";;
needs "FLT/galrep.ml";;
needs "FLT/ltcond.ml";;

(* ------------------------------------------------------------------------- *)
(* The e-th coefficient of the inverse of the Euler factor at p, i.e. h_e    *)
(* with h_0 = 1 and (j + 1) h_(j+1) = sum_(i=1..j+1) t_i h_(j+1-i), t_i      *)
(* the trace of Frob_p^i on the inertia invariants.                          *)
(* ------------------------------------------------------------------------- *)

let artin_coeff_prime_pow = new_definition
 `artin_coeff_prime_pow (k:A ring) (r:(A->A)->complex^N^N) (p:num) (e:num) =
    let vm = @(vm:(A->bool)#(A->bool)).
               ?s. valuation_lies_over k vm p /\
                   is_frobenius_at (subfield_generated k {},k) I
                     vm p s in
    let s = @s. is_frobenius_at (subfield_generated k {},k) I
                  vm p s in
    let t = \i. ds_invariants_trace complex_ring
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k (FST vm)) (SND vm)) r
                  (group_pow
                     (galois_group(subfield_generated k {},k) I)
                     s i) in
    (@h:num->complex.
        h 0 = Cx(&1) /\
        !j. Cx(&(SUC j)) * h(SUC j) =
            vsum (1..SUC j) (\i. t i * h(SUC j - i))) e`;;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet coefficients of the Artin L-series.                        *)
(* ------------------------------------------------------------------------- *)

let artin_coeff = new_definition
 `artin_coeff (k:A ring) (r:(A->A)->complex^N^N) (n:num) =
    if n = 0 then Cx(&0)
    else cproduct {p | prime p /\ p divides n}
                  (\p. artin_coeff_prime_pow k r p (index p n))`;;

(* ------------------------------------------------------------------------- *)
(* Basic properties of the coefficients.                                     *)
(* ------------------------------------------------------------------------- *)

let ARTIN_COEFF_RECURSION_SELECT =
  let artin_coeff_recursion_exists = prove
   (`!t:num->complex.
       ?h. h 0 = Cx(&1) /\
           !j. Cx(&(SUC j)) * h(SUC j) = vsum(1..SUC j) (\i. t i * h(SUC j -
               i))`,
    GEN_TAC THEN
    MP_TAC(ISPEC `\(f:num->complex) (n:num).
                    if n = 0 then Cx(&1)
                    else inv(Cx(&n)) * vsum(1..n) (\i. t i * f(n - i))`
           (MATCH_MP WF_REC WF_num)) THEN
    ANTS_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      BETA_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:num->complex` THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `0`) THEN BETA_TAC THEN REWRITE_TAC[];
        X_GEN_TAC `j:num` THEN
        FIRST_ASSUM(MP_TAC o SPEC `SUC j`) THEN BETA_TAC THEN
        REWRITE_TAC[NOT_SUC] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
        SIMP_TAC[COMPLEX_MUL_RINV; CX_INJ; REAL_OF_NUM_EQ; NOT_SUC;
                 COMPLEX_MUL_LID]]]) in
  prove
   (`!t:num->complex.
       (@h. h 0 = Cx(&1) /\
            !j. Cx(&(SUC j)) * h(SUC j) =
                vsum(1..SUC j) (\i. t i * h(SUC j - i))) 0 = Cx(&1) /\
       !j. Cx(&(SUC j)) *
           (@h. h 0 = Cx(&1) /\
                !j. Cx(&(SUC j)) * h(SUC j) =
                    vsum(1..SUC j) (\i. t i * h(SUC j - i))) (SUC j) =
           vsum(1..SUC j)
            (\i. t i *
                 (@h. h 0 = Cx(&1) /\
                      !j. Cx(&(SUC j)) * h(SUC j) =
                          vsum(1..SUC j) (\i. t i * h(SUC j - i))) (SUC j -
                              i))`,
    GEN_TAC THEN
    MP_TAC(SELECT_RULE(ISPEC `t:num->complex` artin_coeff_recursion_exists))
        THEN
    REWRITE_TAC[]);;

let ARTIN_COEFF_PRIME_POW_0 = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (p:num).
     artin_coeff_prime_pow k r p 0 = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[artin_coeff_prime_pow] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ARTIN_COEFF_RECURSION_SELECT]);;

let ARTIN_COEFF_PRIME_POW_SUC = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (p:num) (j:num).
     let vm = @(vm:(A->bool)#(A->bool)).
                ?s. valuation_lies_over k vm p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      vm p s in
     let s = @s. is_frobenius_at (subfield_generated k {},k) I
                   vm p s in
     Cx(&(SUC j)) * artin_coeff_prime_pow k r p (SUC j) =
     vsum (1..SUC j)
       (\i. ds_invariants_trace complex_ring
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k (FST vm)) (SND vm)) r
              (group_pow (galois_group(subfield_generated k {},k) I)
                 s i) *
            artin_coeff_prime_pow k r p (SUC j - i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[artin_coeff_prime_pow] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ARTIN_COEFF_RECURSION_SELECT] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[]);;

let ARTIN_COEFF_1 = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N). artin_coeff k r 1 = Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[artin_coeff; ARITH_EQ; DIVIDES_ONE] THEN
  SUBGOAL_THEN `{p:num | prime p /\ p = 1} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN MESON_TAC[PRIME_1];
    REWRITE_TAC[CPRODUCT_CLAUSES]]);;

let ARTIN_COEFF_PRIME_POW = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (p:num) (e:num).
     prime p /\ ~(e = 0)
     ==> artin_coeff k r (p EXP e) = artin_coeff_prime_pow k r p e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_coeff; EXP_EQ_0] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  SUBGOAL_THEN `{q:num | prime q /\ q divides p EXP e} = {p}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `q:num` THEN
    EQ_TAC THENL
     [ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_REXP THEN ASM_REWRITE_TAC[DIVIDES_REFL]];
    REWRITE_TAC[CPRODUCT_SING] THEN BETA_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[INDEX_EXP; INDEX_REFL] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC]);;

let ARTIN_COEFF_MUL = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (m:num) (n:num).
     coprime(m,n)
     ==> artin_coeff k r (m * n) = artin_coeff k r m * artin_coeff k r n`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[artin_coeff; MULT_CLAUSES; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[COPRIME_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[artin_coeff; MULT_CLAUSES; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[artin_coeff; MULT_EQ_0] THEN
  SUBGOAL_THEN
   `!x. ~(x = 0) ==> FINITE {p:num | prime p /\ p divides x}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d:num | d divides x}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{p:num | prime p /\ p divides m * n} =
    {p | prime p /\ p divides m} UNION {p | prime p /\ p divides n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[PRIME_DIVPROD; DIVIDES_RMUL; MULT_SYM];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     MP_TAC(PART_MATCH (lhand o rand) CPRODUCT_UNION (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[COPRIME_PRIME];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  BETA_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[INDEX_MUL] THENL
   [MATCH_MP_TAC(ARITH_RULE `b = 0 ==> a + b = a`);
    MATCH_MP_TAC(ARITH_RULE `a = 0 ==> a + b = b`)] THEN
  MATCH_MP_TAC INDEX_ZERO THEN ASM_MESON_TAC[COPRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The trace on the invariants of a finite group h acting through r is       *)
(* inv(CARD h) times the sum of the traces of r(g), g in h (CARD h a unit).  *)
(* ------------------------------------------------------------------------- *)

let TRACE_RESTRICT_INVARIANTS_EQ_INV_CARD_MUL_SUM_TRACE =
  let tr_proj_l = prove
   (`!(k:A ring) (G:B group) (e:A->B->B) (W:B->bool) (f:B->B) (p:B->B).
          field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
          submodule k (G,e) W /\
          module_homomorphism k ((G,e),(G,e)) f /\
          module_homomorphism k ((G,e),(G,e)) p /\
          (!x. x IN group_carrier G ==> p x IN W) /\
          (!w. w IN W ==> p w = w) /\
          (!w. w IN W ==> f w IN W)
          ==> module_trace k (submodule_generated k (G,e) W) f =
              module_trace k (G,e) (f o p)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
    SUBGOAL_THEN `module k (subgroup_generated (G:B group) W,(e:A->B->B)) /\
                  finitely_generated_module k (subgroup_generated G W,e)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `W:B->bool`]
        FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
      MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `W:B->bool`]
        MODULE_SUBMODULE_GENERATED) THEN
      ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; FST; SND];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; FST; SND] THEN
    MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:B group) W`;
                   `e:A->B->B`] FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `W:B->bool`;
                   `b:B->bool`] MODULE_BASIS_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
      MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `FINITE(c:B->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`]
        FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c0:B->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `c0:B->bool`;
                     `c:B->bool`] MODULE_BASIS_FINITE_CARD) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_BASIS_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?a:B->B->A. !y. y IN c
          ==> (!z. z IN b ==> a y z IN ring_carrier k) /\
              (f:B->B)((p:B->B) y) = group_sum G b (\z. (e:A->B->B) (a y z) z)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated (G:B group)
          W,(e:A->B->B))`;
                     `b:B->bool`; `(f:B->B)((p:B->B) y)`]
        MODULE_BASIS_COORDINATES) THEN
      ASM_SIMP_TAC[FST; SND; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:B->A` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(subgroup_generated (G:B group) W,(e:A->B->B))`;
                   `f:B->B`; `b:B->bool`; `a:B->B->A`] MODULE_TRACE_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`;
                       `(subgroup_generated (G:B group) W,(e:A->B->B))`;
                       `(G:B group,(e:A->B->B))`; `W:B->bool`; `f:B->B`]
          MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
        REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `(G:B group,(e:A->B->B))`;
                         `(G:B group,(e:A->B->B))`; `W:B->bool`; `f:B->B`]
            MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
          ASM_REWRITE_TAC[FST; SND];
          ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN ASM SET_TAC[]];
        ASM SET_TAC[];
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:B) IN c /\ (p:B->B) y = y` STRIP_ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[] THEN
        ASM SET_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(G:B group,(e:A->B->B))`;
                   `(f:B->B) o (p:B->B)`; `c:B->bool`;
                   `\y z:B. if z IN b then (a:B->B->A) y z else ring_0 k`]
      MODULE_TRACE_BASIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FST; SND; o_THM] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(G:B group,(e:A->B->B))` THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`G:B group`; `c:B->bool`; `b:B->bool`;
                       `\z. (e:A->B->B)
                            (if z IN b then (a:B->B->A) y z else ring_0 k) z`]
          GROUP_SUM_SUPERSET) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MODULE_0_SMUL; SUBSET];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`;
                   `\y:B. if y IN b then (a:B->B->A) y y else ring_0 k`;
                   `b:B->bool`; `c:B->bool`] RING_SUM_SUPERSET) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]) in
  prove
   (`!(a:R ring) (G:K group) (h:K->bool) (r:K->R^N^N) (g:K).
          field a /\ h subgroup_of G /\ FINITE h /\
          ~(ring_of_num a (CARD h) = ring_0 a) /\
          group_homomorphism (G,general_linear_group a) r /\
          g IN group_carrier G /\
          (!v. v IN ds_invariants a (subgroup_generated G h) r
               ==> matrix_action a r g v IN
                   ds_invariants a (subgroup_generated G h) r)
          ==> ds_invariants_trace a (subgroup_generated G h) r g =
              ring_mul a (ring_inv a (ring_of_num a (CARD h)))
                (ring_sum a h (\t. ring_matrix_trace a (r(group_mul G g t))))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_homomorphism (subgroup_generated G h,
                    general_linear_group a) (r:K->R^N^N)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `group_carrier(subgroup_generated G h) = (h:K->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`a:R ring`; `G:K group`; `r:K->R^N^N`]
      GROUP_MODULE_MATRIX_ACTION) THEN
    MP_TAC(ISPECL [`a:R ring`; `subgroup_generated G (h:K->bool)`;
                   `r:K->R^N^N`] GROUP_MODULE_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ABBREV_TAC `V = free_module (a:R ring) {i | i < dimindex(:N)}` THEN
    SUBGOAL_THEN `module (a:R ring) (V:(num->R)group#(R->(num->R)->(num->R))) /\
                  finitely_generated_module a V`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN
      SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    REWRITE_TAC[ds_invariants_trace] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:R ring`; `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
                   `SND(V:(num->R)group#(R->(num->R)->(num->R)))`;
                   `ds_invariants (a:R ring) (subgroup_generated G h)
                                  (r:K->R^N^N)`;
                   `matrix_action (a:R ring) (r:K->R^N^N) g`;
                   `group_average (a:R ring) (subgroup_generated G h) V
                                  (matrix_action a (r:K->R^N^N))`]
      tr_proj_l) THEN
    REWRITE_TAC[PAIR] THEN
    SUBGOAL_THEN `submodule (a:R ring) V
                    (ds_invariants a (subgroup_generated G h) (r:K->R^N^N))`
    ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN ASM_SIMP_TAC[DS_INVARIANTS_SUBMODULE]; ALL_TAC] THEN
    SUBGOAL_THEN `module_homomorphism (a:R ring) (V,V)
                    (matrix_action a (r:K->R^N^N) g)` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN `module_homomorphism (a:R ring) (V,V)
                   (group_average a (subgroup_generated G h) V
                                  (matrix_action a (r:K->R^N^N)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `subgroup_generated G (h:K->bool)`;
                     `V:(num->R)group#(R->(num->R)->(num->R))`;
                     `matrix_action a (r:K->R^N^N)`]
        GROUP_MODULE_HOMOMORPHISM_AVERAGE) THEN
      ASM_SIMP_TAC[group_module_homomorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN group_carrier(FST(V:(num->R)group#(R->(num->R)->(num->R))))
           ==> group_average (a:R ring) (subgroup_generated G h) V
                  (matrix_action a (r:K->R^N^N)) x IN
               ds_invariants a (subgroup_generated G h) r) /\
      (!w. w IN ds_invariants a (subgroup_generated G h) r
           ==> group_average (a:R ring) (subgroup_generated G h) V
                  (matrix_action a (r:K->R^N^N)) w = w)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ds_invariants] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC GROUP_AVERAGE_INVARIANTS;
        MATCH_MP_TAC GROUP_AVERAGE_FIXED] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `group_action (G:K group)
                   (group_carrier(FST(V:(num->R)group#(R->(num->R)->(num->R)))))
                   (matrix_action (a:R ring) (r:K->R^N^N))` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group(FST(V:(num->R)group#(R->(num->R)->(num->R))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
                     `SND(V:(num->R)group#(R->(num->R)->(num->R)))`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    ABBREV_TAC `c = ring_inv (a:R ring) (ring_of_num a (CARD(h:K->bool)))` THEN
    SUBGOAL_THEN `(c:R) IN ring_carrier a` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN SIMP_TAC[RING_INV; RING_OF_NUM]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_trace (a:R ring) V
       (\x. SND V c (group_sum (FST V) h
           (\t. matrix_action a (r:K->R^N^N) (group_mul G g t) x)))` THEN
    CONJ_TAC THENL
     [    MATCH_MP_TAC MODULE_TRACE_EQ THEN X_GEN_TAC `x:num->R` THEN DISCH_TAC
       THEN
      ASM_REWRITE_TAC[o_THM; group_average]
    THEN     MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`a:R ring`; `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `SND(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `SND(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `matrix_action (a:R ring) (r:K->R^N^N) g`] MODULE_HOMOMORPHISM_SMUL))
            THEN
      ASM_SIMP_TAC[GROUP_SUM] THEN DISCH_THEN(K ALL_TAC)
    THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
                     `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
                     `matrix_action (a:R ring) (r:K->R^N^N) g`; `h:K->bool`;
                     `\t. matrix_action (a:R ring) (r:K->R^N^N) t x`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]
    THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
           [`a:R ring`; `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
            `SND(V:(num->R)group#(R->(num->R)->(num->R)))`;
            `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
            `SND(V:(num->R)group#(R->(num->R)->(num->R)))`;
            `matrix_action (a:R ring) (r:K->R^N^N) g`]
           MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)) THEN
          ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN
          FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
            [group_action]) THEN
          ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN MATCH_MP_TAC GROUP_ACTION_MUL THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        MP_TAC(ISPECL [`a:R ring`;
            `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
                   `SND(V:(num->R)group#(R->(num->R)->(num->R)))`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(X_CHOOSE_THEN `bb:(num->R)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!t:K. t IN h ==> group_mul G g t IN group_carrier G`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `!t:K. t IN h ==> module_homomorphism (a:R ring) (V,V)
                    (matrix_action a (r:K->R^N^N) (group_mul G g t))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `group_module (a:R ring) G V (matrix_action a (r:K->R^N^N))`
        THEN
      REWRITE_TAC[group_module] THEN DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS)
        THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `module_homomorphism (a:R ring) (V,V)
       (\x. group_sum (FST V) h
              (\t. matrix_action a (r:K->R^N^N) (group_mul G g t) x))`
    ASSUME_TAC THENL
     [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`a:R ring`; `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `SND(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `FST(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `SND(V:(num->R)group#(R->(num->R)->(num->R)))`;
        `\t:K. matrix_action (a:R ring) (r:K->R^N^N) (group_mul G g t)`;
        `h:K->bool`] MODULE_HOMOMORPHISM_POINTWISE_SUM)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`a:R ring`; `V:(num->R)group#(R->(num->R)->(num->R))`;
      `\x. group_sum (FST(V:(num->R)group#(R->(num->R)->(num->R)))) h
             (\t:K. matrix_action (a:R ring) (r:K->R^N^N) (group_mul G g t) x)`;
      `c:R`; `bb:(num->R)->bool`] MODULE_TRACE_SMUL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`a:R ring`; `V:(num->R)group#(R->(num->R)->(num->R))`;
      `\t:K. matrix_action (a:R ring) (r:K->R^N^N) (group_mul G g t)`;
      `h:K->bool`; `bb:(num->R)->bool`] MODULE_TRACE_GROUP_SUM)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:R ring`; `G:K group`; `r:K->R^N^N`; `group_mul G g (t:K)`]
      GROUP_CHARACTER_MATRIX_ACTION) THEN
    ASM_SIMP_TAC[group_character; FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* Absolute convergence of the Artin L-series for Re s > 1 (r of finite      *)
(* image). Local lemmas: the Newton majorant, the trace bound on inertia     *)
(* invariants of a Frobenius power, the bound by a divisor-type product,     *)
(* Dirichlet summability and that product bound (adapted from                *)
(* Sieve/waring_major.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

let ARTIN_COEFF_LSERIES_SUMMABLE =
  let newton_maj_sum = prove
   (`!(D:num) (j:num).
       &D * sum(0..j) (\m. &(m + 1) pow D) <= &(j + 1) * &(j + 2) pow D`,
    SUBGOAL_THEN
     `!(D:num) (x:real). &0 <= x ==> (x + &D) * x pow D <= x * (x + &1) pow D`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN
      REWRITE_TAC[real_pow; REAL_ADD_RID; REAL_MUL_RID; REAL_LE_REFL] THEN
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `((x:real) + &1) * (x + &D) * x pow D` THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
        SUBGOAL_THEN `&0 <= &D * (x:real) pow D` MP_TAC THENL
         [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_POW_LE]; ALL_TAC] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `((x:real) + &1) * x * (x + &1) pow D` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
          ASM_REAL_ARITH_TAC;
          REAL_ARITH_TAC]];
      ALL_TAC] THEN
    GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC[SUM_SING_NUMSEG; ADD_CLAUSES; REAL_POW_ONE] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`D:num`; `&1:real`]) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_ONE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN
    REWRITE_TAC[ARITH_RULE `SUC j + 1 = j + 2 /\ SUC j + 2 = (j + 2) + 1`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`D:num`; `&(j + 2):real`]) THEN
    REWRITE_TAC[REAL_POS] THEN
    SUBGOAL_THEN `&0 <= (&(j + 2):real) pow D` MP_TAC THENL
     [SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REAL_ARITH_TAC) in
  let newton_majorant = prove
   (`!(t:num->complex) (h:num->complex) (D:num).
       h 0 = Cx(&1) /\
       (!j. Cx(&(SUC j)) * h(SUC j) =
            vsum(1..SUC j) (\i. t i * h(SUC j - i))) /\
       (!i. 1 <= i ==> norm(t i) <= &D)
       ==> !e. norm(h e) <= &(e + 1) pow D`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
    X_GEN_TAC `e:num` THEN
    STRUCT_CASES_TAC(SPEC `e:num` num_CASES) THEN DISCH_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_CX; ADD_CLAUSES; REAL_POW_ONE;
                      REAL_ABS_NUM; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(SUC n) * norm(h(SUC n):complex) <= &D * sum(0..n) (\m. &(m + 1) pow D)`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o AP_TERM `norm:complex->real` o SPEC `n:num`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum(1..SUC n) (\i. &D * &((SUC n - i) + 1) pow D)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG]
           THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
        CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC
          THEN
      MP_TAC(ISPECL [`\m. (&(m + 1):real) pow D`; `0`; `n:num`]
                    SUM_REFLECT) THEN
      REWRITE_TAC[LT; SUB_0] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`1`; `\i. (&((SUC n - i) + 1):real) pow D`; `0`; `n:num`]
                    SUM_OFFSET) THEN
      REWRITE_TAC[ADD_CLAUSES; GSYM ADD1] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`D:num`; `n:num`] newton_maj_sum) THEN
    REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_ADD] THEN
    REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(ISPEC `(&n:real) + &1` REAL_LE_LCANCEL_IMP) THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]) in
  let ds_invariants_image_group = prove
   (`!(a:R ring) (G:K group) (h:K->bool) (r:K->R^N^N) (g:K).
       group_homomorphism(G,general_linear_group a) r /\ h subgroup_of G
       ==> ds_invariants a (subgroup_generated G h) r =
           ds_invariants a
             (subgroup_generated (general_linear_group a) (IMAGE r h))
             (\x:R^N^N. x) /\
           ds_invariants_trace a (subgroup_generated G h) r g =
           ds_invariants_trace a
             (subgroup_generated (general_linear_group a) (IMAGE r h))
             (\x:R^N^N. x) (r g)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (r:K->R^N^N) h subgroup_of general_linear_group a`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ds_invariants a (subgroup_generated G h) (r:K->R^N^N) =
      ds_invariants a
        (subgroup_generated (general_linear_group a) (IMAGE r h))
        (\x:R^N^N. x)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ds_invariants; group_invariants;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[FORALL_IN_IMAGE; matrix_action];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ds_invariants_trace] THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; matrix_action]) in
  let ds_invariants_trace_finite_image_bound = prove
   (`!(G:K group) (h:K->bool) (r:K->complex^N^N) (g:K).
       group_homomorphism(G,general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier G)) /\ h subgroup_of G /\
       g IN group_carrier G /\
       (!v. v IN ds_invariants complex_ring (subgroup_generated G h) r
            ==> matrix_action complex_ring r g v IN
                ds_invariants complex_ring (subgroup_generated G h) r)
       ==> norm(ds_invariants_trace complex_ring (subgroup_generated G h) r g)
           <= sum (IMAGE r (group_carrier G))
                  (\X. norm(ring_matrix_trace complex_ring X))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `G:K group`; `h:K->bool`;
                   `r:K->complex^N^N`; `g:K`] ds_invariants_image_group) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (r:K->complex^N^N) h subgroup_of general_linear_group complex_ring`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:K->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(IMAGE (r:K->complex^N^N) h)` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (r:K->complex^N^N) (group_carrier G)` THEN
      ASM_SIMP_TAC[IMAGE_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(CARD(IMAGE (r:K->complex^N^N) h) = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; IMAGE_EQ_EMPTY] THEN
      ASM_SMT_TAC[subgroup_of; NOT_IN_EMPTY];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `general_linear_group complex_ring:(complex^N^N) group`;
                   `IMAGE (r:K->complex^N^N) h`; `\x:complex^N^N. x`;
                   `(r:K->complex^N^N) g`]
                  TRACE_RESTRICT_INVARIANTS_EQ_INV_CARD_MUL_SUM_TRACE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; GROUP_HOMOMORPHISM_ID;
                      COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN CONJ_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `matrix_action complex_ring (\x:complex^N^N. x) ((r:K->complex^N^N) g) =
        matrix_action complex_ring r g`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; matrix_action]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
      ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV; COMPLEX_RING_OF_NUM;
                 COMPLEX_RING_SUM] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
                REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `inv(&(CARD(IMAGE (r:K->complex^N^N) h))) *
      sum (IMAGE r h) (\t:complex^N^N.
        sum (IMAGE r (group_carrier G))
            (\X. norm(ring_matrix_trace complex_ring X)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
      MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `u:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group complex_ring)
          ((r:K->complex^N^N) g) (r u) = r(group_mul G g u)`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[group_homomorphism; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`{(r:K->complex^N^N)(group_mul G g u)}`;
        `IMAGE (r:K->complex^N^N) (group_carrier G)`;
        `\X:complex^N^N. norm(ring_matrix_trace complex_ring X)`]
       SUM_SUBSET_SIMPLE) THEN
      ASM_REWRITE_TAC[SUM_SING; NORM_POS_LE; SING_SUBSET; EMPTY_SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_SMT_TAC[GROUP_MUL; SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST; REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_OF_NUM_EQ;
                 REAL_MUL_LID; REAL_LE_REFL]) in
  let qbar_inertia_normal_dec_l = prove
   (`!(l:B ring) v m.
          ring_char l = 0 /\
          algebraic_extension(subfield_generated l {},l) I /\
          valuation_subring l v /\ maximal_ideal (subring_generated l v) m
          ==> group_carrier
               (inertia_group(subfield_generated l {},l) I
                 (subring_generated l v) m) normal_subgroup_of
              decomposition_group(subfield_generated l {},l) I
                (m INTER ring_carrier(ring_of_integers l))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
    MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]) in
  let frobenius_pow_inertia_trace_bound = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) p v m s i.
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I))) /\
       prime p /\ valuation_lies_over k (v,m) p /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) p s
       ==> norm(ds_invariants_trace complex_ring
                 (inertia_group (subfield_generated k {},k) I
                    (subring_generated k v) m) r
                 (group_pow (galois_group(subfield_generated k {},k) I)
                    s i))
           <= sum (IMAGE r (group_carrier
                     (galois_group(subfield_generated k {},k) I)))
                  (\X. norm(ring_matrix_trace complex_ring X))`,
    REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over])
        THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `s:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(s:A->A) IN group_carrier
          (decomposition_group(subfield_generated k {},k) I
             (m INTER ring_carrier(ring_of_integers k)))` THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      qbar_inertia_normal_dec_l) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_carrier(inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) subgroup_of
      galois_group(subfield_generated k {},k) (I:A->A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `inertia_group (subfield_generated k {},k) I
        (subring_generated k v) m =
      subgroup_generated (galois_group(subfield_generated k {},k) I)
        (group_carrier(inertia_group (subfield_generated k {},k)
                        (I:A->A) (subring_generated k v) m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC ds_invariants_trace_finite_image_bound THEN
    ASM_SIMP_TAC[GROUP_POW] THEN X_GEN_TAC `x:num->complex` THEN
    REWRITE_TAC[ds_invariants] THEN
    SUBGOAL_THEN
     `!H:(A->A) group.
        group_carrier
         (inertia_group (subfield_generated k {},k) I
            (subring_generated k v) m) subgroup_of H
        ==> group_invariants
              (subgroup_generated H
                (group_carrier(inertia_group (subfield_generated k {},k)
                    I (subring_generated k v) m)))
              (free_module complex_ring {i | i < dimindex(:N)})
              (matrix_action complex_ring (r:(A->A)->complex^N^N)) =
            group_invariants
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
              (free_module complex_ring {i | i < dimindex(:N)})
              (matrix_action complex_ring r)`
    ASSUME_TAC THENL
     [SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `group_carrier(inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) subgroup_of
      galois_group(subfield_generated k {},k) (I:A->A)`)]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `decomposition_group(subfield_generated k {},k) (I:A->A)
        (m INTER ring_carrier(ring_of_integers k))`) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_INVARIANTS_NORMAL THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN
      REWRITE_TAC[decomposition_group] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `group_pow (galois_group(subfield_generated k {},k) (I:A->A))
          s i =
        group_pow (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))) s i`
      SUBST1_TAC THENL
       [REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED];
        MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]]]) in
  let artin_coeff_prime_pow_bound = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N).
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I)))
       ==> ?D. !p e. prime p
                     ==> norm(artin_coeff_prime_pow k r p e) <= &(e + 1) pow D`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC
     `sum (IMAGE (r:(A->A)->complex^N^N)
            (group_carrier(galois_group(subfield_generated k {},k) I)))
          (\X. norm(ring_matrix_trace complex_ring X))` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:num` THEN DISCH_TAC THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `s:A->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`]
      ARTIN_COEFF_PRIME_POW_SUC) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ABBREV_TAC
     `VM = @(vm:(A->bool)#(A->bool)).
             ?s. valuation_lies_over k vm p /\
                 is_frobenius_at (subfield_generated k {},k) I
                   vm p s` THEN
    ABBREV_TAC
     `S0 = @s:A->A. is_frobenius_at (subfield_generated k {},k) I
                      VM p s` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `?s:A->A. valuation_lies_over k VM p /\
               is_frobenius_at (subfield_generated k {},k) I VM p s`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "VM" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `(v:A->bool,m:A->bool)` THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `is_frobenius_at (subfield_generated k {},k) I VM p (S0:A->A)`
    ASSUME_TAC THENL
     [EXPAND_TAC "S0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC newton_majorant THEN
    EXISTS_TAC
     `\i. ds_invariants_trace complex_ring
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k (FST VM)) (SND VM))
            (r:(A->A)->complex^N^N)
            (group_pow (galois_group(subfield_generated k {},k) I)
               S0 i)` THEN
    ASM_REWRITE_TAC[ARTIN_COEFF_PRIME_POW_0] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (IMAGE (r:(A->A)->complex^N^N)
            (group_carrier(galois_group(subfield_generated k {},k) I)))
          (\X. norm(ring_matrix_trace complex_ring X))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `p:num`;
                   `FST(VM:(A->bool)#(A->bool))`;
                   `SND(VM:(A->bool)#(A->bool))`; `S0:A->A`; `i:num`]
      frobenius_pow_inertia_trace_bound) THEN
    ASM_REWRITE_TAC[PAIR]) in
  let artin_coeff_norm_bound = prove
   (`!(k:A ring) (r:(A->A)->complex^N^N).
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I)))
       ==> ?D. !n. ~(n = 0)
                   ==> norm(artin_coeff k r n) <=
                       product {p | prime p /\ p divides n}
                               (\p. &(index p n + 1) pow D)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP artin_coeff_prime_pow_bound) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `D:num` THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[artin_coeff] THEN
    SUBGOAL_THEN `FINITE {p | prime p /\ p divides n}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides n}` THEN
      ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPRODUCT] THEN MATCH_MP_TAC PRODUCT_LE THEN
    ASM_SIMP_TAC[NORM_POS_LE; IN_ELIM_THM]) in
  let summable_dirichlet_rpow_bound = prove
   (`!(a:num->complex) (s:complex) (e:real) (C:real).
       e + &1 < Re s /\ (!n. 1 <= n ==> norm(a n) <= C * &n rpow e)
       ==> summable (from 1) (\n. a n / Cx(&n) cpow s)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
    EXISTS_TAC `\n. Cx(abs C) * inv(Cx(&n) cpow Cx(Re s - e))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN MATCH_MP_TAC SUMMABLE_ZETA THEN
      REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; GSYM CX_INV; GSYM CX_MUL]
          THEN
      SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_LE_INV_EQ; REAL_EXP_POS_LE];
      EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[rpow; COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_INV;
                   COMPLEX_NORM_CX; NORM_CPOW_REAL; REAL_CX; RE_CX] THEN
      SUBGOAL_THEN
       `exp(Re s * log(&n)) = exp((Re s - e) * log(&n)) * exp(e * log(&n))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(SPEC `(Re s - e) * log(&n)` REAL_EXP_POS_LT) THEN
      MP_TAC(SPEC `e * log(&n)` REAL_EXP_POS_LT) THEN
      SPEC_TAC(`exp((Re s - e) * log(&n))`,`u:real`) THEN
      SPEC_TAC(`exp(e * log(&n))`,`w:real`) THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(C * w) * (inv u * inv w):real` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        ASM_SIMP_TAC[REAL_FIELD
         `&0 < w ==> (C * w) * (inv u * inv w) = C * inv u`] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]]) in
  let tau_local_bound_pib = prove
   (`!e Pe p a.
       &0 < e /\ prime p /\ (Pe < p ==> &2 <= &p rpow e)
       ==> &(a + 1) <=
           (if p <= Pe then &1 + inv(e * log(&2)) else &1) *
           (&p rpow e) pow a`,
    REPEAT STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `&0 < (e:real) * log(&2)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LOG_POS_LT THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&1 + (e:real) * log(&2) <= &(p:num) rpow (e:real)`
          ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow (e:real)` THEN
        CONJ_TAC THENL
         [REWRITE_TAC[rpow; REAL_ARITH `&0 < &2:real`; REAL_EXP_LE_X];
          MATCH_MP_TAC RPOW_LE2 THEN REPEAT CONJ_TAC THEN
          TRY(ASM_REAL_ARITH_TAC) THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
          ASM_ARITH_TAC];
        ALL_TAC] THEN
      ABBREV_TAC `(L:real) = (e:real) * log(&2)` THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&1 + inv(L:real)) * (&1 + &(a:num) * (L:real))` THEN
          CONJ_TAC THENL
       [REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_ADD_LDISTRIB; REAL_MUL_LID] THEN
        SUBGOAL_THEN `inv(L:real) * &(a:num) * L = &a` SUBST1_TAC THENL
         [UNDISCH_TAC `&0 < (L:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
        MP_TAC(SPEC `L:real` REAL_LE_INV) THEN
        MP_TAC(SPECL [`&(a:num):real`; `L:real`] REAL_LE_MUL) THEN
        REWRITE_TAC[REAL_POS] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`) THEN
          MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 + (L:real)) pow
            (a:num)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LBOUND THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]];
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2:real) pow (a:num)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
        MP_TAC(SPEC `a:num` LT_POW2_REFL) THEN ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]) in
  let rpow_num_pow_pib = prove
   (`!x a e. &0 < x ==> (x pow a) rpow e = (x rpow e) pow a`,
    GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[real_pow; RPOW_ONE] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_MUL]) in
  let pib_induct = prove
   (`!D e Pe n.
       &0 < e /\ (!p. prime p /\ Pe < p ==> &2 <= &p rpow e) /\ 1 <= n
       ==> product {p | prime p /\ p divides n} (\p. &(index p n + 1) pow D) <=
           ((&1 + inv(e * log(&2))) pow D) pow
             (CARD {p | prime p /\ p <= Pe /\ p divides n}) * (&n rpow e) pow
                 D`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC num_WF THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `n = 1` THENL
     [ASM_REWRITE_TAC[DIVIDES_ONE; RPOW_ONE; REAL_POW_ONE; REAL_MUL_RID] THEN
      SUBGOAL_THEN `{p | prime p /\ p = 1} = {} /\
                    {p | prime p /\ p <= Pe /\ p = 1} = {}`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        MESON_TAC[PRIME_1];
        REWRITE_TAC[PRODUCT_CLAUSES; CARD_CLAUSES; real_pow; REAL_LE_REFL]];
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`n:num`; `p:num`] INDEX_DECOMPOSITION_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `a = index p n` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN DISCH_TAC THEN
      UNDISCH_TAC `p EXP a * m = n` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `1 <= a` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `1 <= a <=> ~(a = 0)`] THEN DISCH_TAC THEN
      UNDISCH_TAC `coprime(p,m:num)` THEN
      UNDISCH_TAC `p EXP a * m = n` THEN ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `m < n:num` ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = 1 * m:num`] THEN
      REWRITE_TAC[LT_MULT_RCANCEL] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p:num` THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check
      (fun th -> is_forall(concl th) &&
                 fst(dest_var(fst(dest_forall(concl th)))) = "m")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
      (fun th -> concl th = `p EXP a * m = n`)) THEN
    SUBGOAL_THEN `~(p EXP a = 0) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `{q | prime q /\ q divides p EXP a * m} =
      p INSERT {q | prime q /\ q divides m}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN
      ASM_CASES_TAC `prime q` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ;
                   ARITH_RULE `1 <= a ==> ~(a = 0)`; DIVIDES_PRIME_PRIME] THEN
      ASM_SMT_TAC[PRIME_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {q | prime q /\ q divides m}` ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..m` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p IN {q | prime q /\ q divides m})` ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `product {q | prime q /\ q divides p EXP a * m}
        (\q. &(index q (p EXP a * m) + 1) pow D) =
      &(a + 1) pow D *
      product {q | prime q /\ q divides m} (\q. &(index q m + 1) pow D)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN BINOP_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `q:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `index q p = 0` ASSUME_TAC THENL
       [REWRITE_TAC[INDEX_EQ_0] THEN
        ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_COPRIME_EQ];
        ALL_TAC] THEN
      ASM_SIMP_TAC[INDEX_MUL; INDEX_EXP; MULT_CLAUSES; ADD_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(p EXP a * m) rpow e = (&p rpow e) pow a * &m rpow e`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; RPOW_MUL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC rpow_num_pow_pib THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {q | prime q /\ q <= Pe /\ q divides m}` ASSUME_TAC
    THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `0..Pe` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p IN {q | prime q /\ q <= Pe /\ q divides m})` ASSUME_TAC
    THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{q | prime q /\ q <= Pe /\ q divides p EXP a * m} =
      if p <= Pe then p INSERT {q | prime q /\ q <= Pe /\ q divides m}
      else {q | prime q /\ q <= Pe /\ q divides m}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `q:num` THEN
      COND_CASES_TAC THEN REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN
      ASM_CASES_TAC `prime q` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ;
                   ARITH_RULE `1 <= a ==> ~(a = 0)`; DIVIDES_PRIME_PRIME] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`e:real`; `Pe:num`; `p:num`; `a:num`] tau_local_bound_pib)
        THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `(C1:real) = &1 + inv((e:real) * log(&2))` THEN
    ABBREV_TAC `c = CARD {q | prime q /\ q <= Pe /\ q divides m}` THEN
    SUBGOAL_THEN `&1 <= (C1:real)` ASSUME_TAC THENL
     [EXPAND_TAC "C1" THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &1 <= &1 + x`) THEN
      MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC LOG_POS THEN
          REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((C1:real) pow D) pow
      CARD (if p <= Pe
            then p INSERT {q | prime q /\ q <= Pe /\ q divides m}
            else {q | prime q /\ q <= Pe /\ q divides m}) =
      (if p <= Pe then C1 pow D else &1) * (C1 pow D) pow c`
    SUBST1_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[CARD_CLAUSES; real_pow; REAL_MUL_LID];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `&(a + 1) pow D <=
      (if p <= Pe then (C1:real) pow D else &1) * ((&p rpow e) pow a) pow D`
    ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `((if p <= Pe then (C1:real) else &1) * (&p rpow e) pow a) pow D` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_POS];
        REWRITE_TAC[REAL_POW_MUL] THEN COND_CASES_TAC THEN
        REWRITE_TAC[REAL_POW_ONE; REAL_LE_REFL]];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `((if p <= Pe then (C1:real) pow D else &1) * ((&p rpow e) pow a) pow D) *
      ((C1 pow D) pow c * (&m rpow e) pow D)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SIMP_TAC[REAL_POW_LE; REAL_POS];
        MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]) in
  let product_index_rpow_bound = prove
   (`!D e. &0 < e
           ==> ?C. !n. 1 <= n
                       ==> product {p | prime p /\ p divides n}
                             (\p. &(index p n + 1) pow D) <= C * &n rpow e`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `(e1:real) = (e:real) / (&(D:num) + &1)` THEN
    SUBGOAL_THEN `(e1:real) * (&(D:num) + &1) = e` ASSUME_TAC THENL
     [EXPAND_TAC "e1" THEN MATCH_MP_TAC REAL_DIV_RMUL THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (e1:real)` ASSUME_TAC THENL
     [EXPAND_TAC "e1" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(e1:real) * &(D:num) <= e` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `&2 rpow inv(e1:real)` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `Pe:num`) THEN
    ABBREV_TAC `(C1:real) = &1 + inv((e1:real) * log(&2))` THEN
    SUBGOAL_THEN `&1 <= (C1:real)` ASSUME_TAC THENL
     [EXPAND_TAC "C1" THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &1 <= &1 + x`) THEN
      MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC LOG_POS THEN
          REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `((C1:real) pow D) pow (Pe + 1)` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`D:num`; `e1:real`; `Pe:num`; `n:num`] pib_induct) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&2 rpow inv(e1:real)) rpow (e1:real)` THEN
      CONJ_TAC THENL
       [SIMP_TAC[RPOW_RPOW; REAL_ARITH `&0 <= &2:real`] THEN
        ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN
        MP_TAC(SPECL [`&2:real`; `1`] RPOW_POW) THEN REWRITE_TAC[REAL_POW_1]
            THEN
        SIMP_TAC[REAL_LE_REFL];
        MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&Pe:real` THEN
          ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `(b:real) <= c ==> (a:real) <= b ==> a <= c`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(0..Pe)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_NUMSEG] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
        REWRITE_TAC[CARD_NUMSEG] THEN ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC RPOW_POS_LE THEN
          REAL_ARITH_TAC;
      REWRITE_TAC[GSYM RPOW_POW] THEN SIMP_TAC[RPOW_RPOW; REAL_POS] THEN
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]]) in
  prove
   (`!(k:A ring) (r:(A->A)->complex^N^N) (s:complex).
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I))) /\
       &1 < Re s
       ==> summable (from 1) (\n. artin_coeff k r n / Cx(&n) cpow s)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `r:(A->A)->complex^N^N`]
      artin_coeff_norm_bound) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:num`) THEN
    MP_TAC(SPECL [`D:num`; `(Re(s:complex) - &1) / &2`]
      product_index_rpow_bound) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
    MATCH_MP_TAC summable_dirichlet_rpow_bound THEN
    MAP_EVERY EXISTS_TAC [`(Re(s:complex) - &1) / &2`; `C:real`] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `product {p | prime p /\ p divides n} (\p. &(index p n + 1) pow D)` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;
