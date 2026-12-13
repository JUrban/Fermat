(* ========================================================================= *)
(* The S-unit theorem for a number field k, and the logarithmic embedding of *)
(* the S-units that FLT/sidele_cohomology.ml needs. S is a set of primes of  *)
(* O = ring_of_integers k as in ANT/sunits.ml (elements of S that are not    *)
(* nonzero primes are ignored); write S' for the nonzero primes in S and r = *)
(* CARD(infinite_places k) - 1 for the unit rank. Any CARD S' +              *)
(* CARD(infinite_places k) S-units satisfy a nontrivial relation             *)
(* (NUMBER_FIELD_S_UNITS_DEPENDENT), there are CARD S' + r independent       *)
(* S-units (NUMBER_FIELD_S_UNITS_INDEPENDENT), and there are fundamental     *)
(* S-units: CARD S' + r independent S-units such that every S-unit is a root *)
(* of unity times a product of integer powers of them                        *)
(* (NUMBER_FIELD_FUNDAMENTAL_S_UNITS, in the form of                         *)
(* NUMBER_FIELD_FUNDAMENTAL_UNITS of ANT/unit_theorem.ml). Equivalently the  *)
(* S-unit group modulo torsion, as a module over the integers, has dimension *)
(* CARD S' + r (NUMBER_FIELD_S_UNIT_RANK). If k contains a primitive n-th    *)
(* root of unity, the quotient of the S-units by their n-th powers has n EXP *)
(* (CARD S' + r + 1) elements (NUMBER_FIELD_S_UNITS_MOD_POWERS).             *)
(*                                                                           *)
(* The places of S are W = IMAGE INL S' UNION IMAGE INR (infinite_places k), *)
(* of type (A->bool)+(A->real): the primes themselves and ANT's infinite     *)
(* places. The new constant place_log k x w is log |x|_w, with the           *)
(* normalized |x|_P = N(P) zpow --v_P(x) at a prime P and e_v log v(x) at an *)
(* infinite place v, e_v the number of complex embeddings inducing v. It is  *)
(* additive on the nonzero elements (NUMBER_FIELD_PLACE_LOG_MUL), it sums to *)
(* 0 over W on the S-units (NUMBER_FIELD_PLACE_LOG_SUM, the product          *)
(* formula), it vanishes on W exactly at the roots of unity                  *)
(* (NUMBER_FIELD_PLACE_LOG_KERNEL), and its values on the S-units span the   *)
(* sum-zero hyperplane: a real function y agrees on W with a real            *)
(* combination of the place_log k u, u S-units, exactly when its sum over W  *)
(* is 0 (NUMBER_FIELD_PLACE_LOG_SPAN). For f in the Galois group of (k,l) h, *)
(* place_log l (f x) (f.w) = place_log l x w with f.(INL Q) = INL(IMAGE f Q) *)
(* and f.(INR v) = INR(v o inverse f) (NUMBER_FIELD_PLACE_LOG_CONJUGATE; N(f *)
(* Q) = N(Q) is NUMBER_FIELD_IDEAL_NORM_CONJUGATE).                          *)
(*                                                                           *)
(* Three lemmas on finitely generated abelian groups: the free part          *)
(* (FINITELY_GENERATED_ABELIAN_GROUP_FREE_PART, the local lemma of           *)
(* NUMBER_FIELD_FUNDAMENTAL_UNITS made top-level: a finite independent set t *)
(* such that every element is an element of finite order times a product of  *)
(* integer powers of the elements of t, and no independent set is larger     *)
(* than t), the uniqueness of that representation                            *)
(* (ABELIAN_GROUP_FREE_PART_UNIQUE), and then the quotient by torsion has    *)
(* dimension CARD t (MODULE_DIMENSION_QUOTIENT_TORSION_FREE_PART).           *)
(*                                                                           *)
(* Routes. Dependence: ABELIAN_GROUP_DISCRETE_DEPENDENT with the infinite    *)
(* places other than one place v0 and the normalized absolute values |x|_P = *)
(* N(P) zpow --v_P(x), P in S', as size functions. If all of them lie in     *)
(* [1/b, b] at an S-unit x, then v_P(x) >= -M for P in S' when b <= M, so c  *)
(* x is integral for c = (prod N(P))^M; the product formula over S' bounds   *)
(* the conjugates at v0 (the local lemma bound, as in                        *)
(* NUMBER_FIELD_UNITS_DEPENDENT), and Northcott gives finiteness.            *)
(* Independence: the fundamental units with a generator w(P) of P^h for each *)
(* P in S', h the class number (NUMBER_FIELD_S_UNIT_PRIME_GENERATOR, from    *)
(* NUMBER_FIELD_PRINCIPAL_IDEAL_POW_CLASS_NUMBER); in a relation the         *)
(* valuation v_P, a homomorphism to integer_group, gives h n(w(P)) = 0, and  *)
(* the units are independent. Fundamental S-units: the free part and the two *)
(* rank bounds. Rank: the span of t and the torsion form an internal direct  *)
(* sum (MODULE_ISOMORPHISM_INTERNAL_DIRECT_SUM), then                        *)
(* ISOMORPHIC_QUOTIENT_MODULE_TORSION and                                    *)
(* MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE. Powers: the roots of unity are   *)
(* S-units of finite order (NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT); with z0 a    *)
(* generator of the roots of unity (NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC, n    *)
(* dividing its order), (j,c) |-> the coset of z0^j prod_t t^(c t), j < n    *)
(* and c < n on t, is a bijection onto the quotient: onto by division with   *)
(* remainder of the exponents, one-to-one by the uniqueness of the           *)
(* representation (ABELIAN_GROUP_FREE_PART_UNIQUE). Span: the w(P) give the  *)
(* coordinates at the primes; for each infinite place v a unit with log      *)
(* |u|_v' < 0 at every other infinite place                                  *)
(* (NUMBER_FIELD_PLACE_LOG_DOMINANT_UNIT, from                               *)
(* NUMBER_FIELD_UNIT_DOMINANT_PLACE) makes the log matrix on the infinite    *)
(* places other than v0 strictly diagonally dominant by columns, so the      *)
(* other coordinates can be solved for (COLUMN_DOMINANT_LINEAR_SYSTEM:       *)
(* eliminating one variable leaves a Schur complement that is again          *)
(* dominant), and the coordinate at v0 follows from the sums. Conjugation:   *)
(* NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE, IDEAL_NORM_RESIDUE_IMAGE, and  *)
(* g |-> g o f, a bijection between the embeddings inducing v o inverse f    *)
(* and those inducing v.                                                     *)
(*                                                                           *)
(* MODULE_DIMENSION_QUOTIENT_TORSION_FREE_PART is in Library/pidmodules.ml,  *)
(* with the free-part lemmas, and NUMBER_FIELD_IDEAL_NORM_CONJUGATE in       *)
(* ANT/nf_decomposition.ml.                                                  *)
(*                                                                           *)
(* Uses: Library/pidmodules.ml (modules over the integers),                  *)
(* ANT/nf_valuation.ml, ANT/fingen_group.ml, ANT/sunits.ml,                  *)
(* ANT/unit_theorem.ml (and with it ANT/complex_embeddings.ml,               *)
(* Multivariate/transcendentals.ml for log), ANT/product_formula.ml,         *)
(* ANT/classgroup_group.ml and ANT/nf_decomposition.ml.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 16 theorems of this file are kept.  *)

needs "Library/pidmodules.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/sunits.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/nf_decomposition.ml";;

(* ------------------------------------------------------------------------- *)
(* The free part of a finitely generated abelian group.                      *)
(* ------------------------------------------------------------------------- *)

(* The elements of infinite order among the generators of                    *)
(* FINITELY_GENERATED_ABELIAN_GROUP_EXPONENTS; the rank bound by             *)
(* ABELIAN_GROUP_DISCRETE_DEPENDENT with the exponents as size functions     *)
(* (copied from the local lemma of NUMBER_FIELD_FUNDAMENTAL_UNITS).          *)
let FINITELY_GENERATED_ABELIAN_GROUP_FREE_PART =
  let expbound = prove
   (`!a b N. inv b <= exp a /\ exp a <= b /\ b <= &N
             ==> --(&N) <= a /\ a <= &N`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `a:real` REAL_EXP_LE_X) THEN
    MP_TAC(SPEC `--a:real` REAL_EXP_LE_X) THEN REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `inv(exp a) <= b` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
      MP_TAC(SPEC `a:real` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC]) in
  prove
   (`!G:A group.
        abelian_group G /\ finitely_generated_group G
        ==> ?t. FINITE t /\ t SUBSET group_carrier G /\
                (!n. group_sum G t (\x. group_zpow G x (n x)) = group_id G
                     ==> !x. x IN t ==> n x = &0) /\
                (!y. y IN group_carrier G
                     ==> ?z n. z IN group_carrier G /\
                               ~(group_element_order G z = 0) /\
                               y = group_mul G z
                                    (group_sum G t
                                      (\x. group_zpow G x (n x)))) /\
                (!s. FINITE s /\ s SUBSET group_carrier G /\
                     (!n. group_sum G s (\x. group_zpow G x (n x)) =
                          group_id G
                          ==> !x. x IN s ==> n x = &0)
                     ==> CARD s <= CARD t)`,
    (* ANT/fingen_group.ml *)
    ACCEPT_TAC FINITELY_GENERATED_ABELIAN_GROUP_INDEPENDENT_BASIS);;

(* The representation is unique: raise to a common multiple of the two       *)
(* orders and use the independence.                                          *)
let ABELIAN_GROUP_FREE_PART_UNIQUE = prove
 (`!G t (z:A) z' a a'.
        abelian_group G /\ FINITE t /\ t SUBSET group_carrier G /\
        (!n. group_sum G t (\x. group_zpow G x (n x)) = group_id G
             ==> !x. x IN t ==> n x = &0) /\
        z IN group_carrier G /\ ~(group_element_order G z = 0) /\
        z' IN group_carrier G /\ ~(group_element_order G z' = 0) /\
        group_mul G z (group_sum G t (\x. group_zpow G x (a x))) =
        group_mul G z' (group_sum G t (\x. group_zpow G x (a' x)))
        ==> z = z' /\ !x. x IN t ==> a x = a' x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "indep")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `!x:A. x IN t ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A->int. FINITE {x | x IN t /\
                          ~(group_zpow G x (b x) = group_id G)} /\
               (!x. x IN t ==> group_zpow G x (b x) IN group_carrier G)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW]; ALL_TAC] THEN
  ABBREV_TAC
   `m = group_element_order G (z:A) * group_element_order G (z':A)` THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow G (z:A) (&m) = group_id G /\
    group_zpow G (z':A) (&m) = group_id G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID; GSYM num_divides] THEN
    EXPAND_TAC "m" THEN CONJ_TAC THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A->int.
      group_zpow G (group_sum G t (\x. group_zpow G x (b x))) (&m) =
      group_sum G t (\x. group_zpow G x (b x * &m))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_ZPOW o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[GROUP_ZPOW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b c:A->int.
      group_sum G t (\x. group_zpow G x (b x - c x)) =
      group_div G (group_sum G t (\x. group_zpow G x (b x)))
                  (group_sum G t (\x. group_zpow G x (c x)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM ABELIAN_GROUP_SUM_INV; GSYM ABELIAN_GROUP_SUM_MUL;
                 GROUP_INV; GROUP_ZPOW; FINITE_RESTRICT] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_NEG; GSYM GROUP_ZPOW_ADD; INT_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN t ==> (a:A->int) x = a' x` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_sum G t (\x. group_zpow G x ((a:A->int) x * &m)) =
      group_sum G t (\x. group_zpow G x ((a':A->int) x * &m))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(K ALL_TAC) THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [GSYM th]) THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `\y:A. group_zpow G y (&m)` o
        check (is_eq o concl o check (fun th ->
          free_in `z:A` (concl th) && free_in `z':A` (concl th)))) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_SUM; GROUP_MUL_LID;
                   GROUP_ZPOW];
      ALL_TAC] THEN
    USE_THEN "indep" (MP_TAC o SPEC
     `\x:A. (a:A->int) x * &m - a' x * &m`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN REWRITE_TAC[GROUP_SUM];
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:A` THEN
      REWRITE_TAC[GSYM INT_SUB_RDISTRIB; INT_ENTIRE; INT_OF_NUM_EQ;
                  INT_SUB_0] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `group_mul G (z:A) (group_sum G t (\x. group_zpow G x (a x))) =
    group_mul G z' (group_sum G t (\x. group_zpow G x (a' x)))` THEN
  SUBGOAL_THEN
   `group_sum G t (\x. group_zpow G x ((a:A->int) x)) =
    group_sum G t (\x. group_zpow G x ((a':A->int) x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_SUM]]);;


(* ------------------------------------------------------------------------- *)
(* Any CARD S' + CARD(infinite_places k) S-units are dependent.              *)
(* ------------------------------------------------------------------------- *)

(* Local lemmas: bound is NUMBER_FIELD_UNITS_DEPENDENT's bound with the      *)
(* product of the conjugates q in place of 1; box puts a size in [1/b, b]    *)
(* into [1/B, B] for B = max 1 b; vbound turns N(P) zpow --v <= M into v >=  *)
(* -M; finite is the finiteness that ABELIAN_GROUP_DISCRETE_DEPENDENT needs, *)
(* with c = (prod N(P))^M clearing the denominators.                         *)
let NUMBER_FIELD_S_UNITS_DEPENDENT =
  let lemma = prove
   (`!a c p q:real. &0 <= a /\ a * p = q /\ &1 <= c * p ==> a <= q * c`,
    REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `a * c * p:real` THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_MUL_AC; REAL_LE_REFL]]) in
  let bound = prove
   (`!k (g:A->complex) x B q.
        number_field k /\ g IN complex_embeddings k /\
        product (complex_embeddings k) (\h. norm(h x)) = q /\
        (!h. h IN complex_embeddings k /\ ~(h = g) ==> &1 <= B * norm(h x))
        ==> norm(g x) <= q * B pow (CARD(complex_embeddings k) - 1)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    MP_TAC(ISPECL [`\h:A->complex. norm(h(x:A))`;
                   `complex_embeddings(k:A ring)`; `g:A->complex`]
      PRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC lemma THEN
    EXISTS_TAC `product (complex_embeddings k DELETE g)
                        (\h:A->complex. norm(h(x:A)))` THEN
    ASM_REWRITE_TAC[NORM_POS_LE] THEN
    SUBGOAL_THEN
     `product (complex_embeddings k DELETE g) (\h:A->complex. &1) <=
      product (complex_embeddings k DELETE g) (\h. B * norm(h(x:A)))`
    MP_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; REAL_POS];
      ASM_SIMP_TAC[PRODUCT_ONE; PRODUCT_MUL; FINITE_DELETE; PRODUCT_CONST;
                   CARD_DELETE]]) in
  let box = prove
   (`!a b:real.
        &0 < a /\ inv b <= a /\ a <= b
        ==> inv(max (&1) b) <= a /\ a <= max (&1) b /\
            &1 <= max (&1) b * a`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `&1 <= b:real` THENL
     [SUBGOAL_THEN `max (&1) b = b:real` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
      TRANS_TAC REAL_LE_TRANS `b * inv b:real` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      MP_TAC(SPEC `b:real` REAL_INV_1_LT) THEN ASM_REAL_ARITH_TAC]) in
  let vbound = prove
   (`!N v (b:real) M.
        2 <= N /\ (&N:real) zpow --v <= b /\ b <= &M ==> --(&M:int) <= v`,
    GEN_TAC THEN REWRITE_TAC[FORALL_INT_CASES; INT_NEG_NEG; REAL_ZPOW_NUM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [INT_ARITH_TAC; REWRITE_TAC[INT_LE_NEG2; INT_OF_NUM_LE]] THEN
    TRANS_TAC LE_TRANS `N EXP n` THEN CONJ_TAC THENL
     [TRANS_TAC LE_TRANS `2 EXP n` THEN
      ASM_SIMP_TAC[LT_IMP_LE; LT_POW2_REFL; EXP_MONO_LE];
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_POW] THEN
      ASM_REAL_ARITH_TAC]) in
  let imul = prove
   (`!m x:int. &0 <= m /\ &0 < x ==> m <= m * x`,
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_RID] THEN
    MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC) in
  let norm2 = prove
   (`!k:A ring P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            2 <= ideal_norm (ring_of_integers k) P`,
    (* ANT/classgroup.ml *)
    ACCEPT_TAC NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) in
  let card = prove
   (`!(a:B->bool) v (f:C->B) s n.
        FINITE a /\ v IN a /\ FINITE s /\ CARD s + CARD a <= n
        ==> CARD((a DELETE v) UNION IMAGE f s) < n`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC LET_TRANS `CARD(a DELETE (v:B)) + CARD(IMAGE (f:C->B) s)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_UNION_LE THEN ASM_SIMP_TAC[FINITE_DELETE; FINITE_IMAGE];
      ASM_SIMP_TAC[CARD_DELETE] THEN
      MP_TAC(ISPECL [`f:C->B`; `s:C->bool`] CARD_IMAGE_LE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(CARD(a:B->bool) = 0)` MP_TAC THENL
       [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ASM_ARITH_TAC]]) in
  let finite = prove
   (`!k:A ring S' (g0:A->complex) b.
        number_field k /\ FINITE S' /\
        (!P. P IN S'
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        g0 IN complex_embeddings k
        ==> FINITE
             {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
                  (!P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\ ~(P IN S')
                       ==> dedekind_valuation (ring_of_integers k,k) I P x =
                           &0) /\
                  (!P. P IN S'
                       ==> inv b <=
                           &(ideal_norm (ring_of_integers k) P) zpow
                           --(dedekind_valuation (ring_of_integers k,k) I P
                               x) /\
                           &(ideal_norm (ring_of_integers k) P) zpow
                           --(dedekind_valuation (ring_of_integers k,k) I P
                               x) <= b) /\
                  (!g. g IN complex_embeddings k /\
                       ~((\y. norm(g y)) = (\y. norm(g0 y)))
                       ==> inv b <= norm(g x) /\ norm(g x) <= b)}`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    SUBGOAL_THEN
     `!P. P IN S'
          ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
              2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN MATCH_MP_TAC norm2 THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `B = max (&1) (b:real)` THEN
    SUBGOAL_THEN `&1 <= B /\ b <= B /\ &0 < (B:real)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    X_CHOOSE_TAC `M:num` (SPEC `B:real` REAL_ARCH_SIMPLE) THEN
    ABBREV_TAC
     `d = nproduct S' (\P. ideal_norm (ring_of_integers k) (P:A->bool))` THEN
    SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      MATCH_MP_TAC(ARITH_RULE `0 < n ==> ~(n = 0)`) THEN
      MATCH_MP_TAC NPRODUCT_POS_LT THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC(ARITH_RULE `2 <= n ==> 0 < n`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ring_of_num k n IN
                  ring_carrier(ring_of_integers k:A ring)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:num`] RING_OF_NUM) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ~(n = 0) ==> ~(ring_of_num k n = ring_0 k:A)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [number_field]) THEN
      SIMP_TAC[RING_CHAR_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?c:A. c IN ring_carrier(ring_of_integers k) /\ c IN ring_carrier k /\
            ~(c = ring_0 k) /\
            (!P. P IN S'
                 ==> &M <= dedekind_valuation (ring_of_integers k,k) I P c) /\
            (!g. g IN complex_embeddings k
                 ==> norm((g:A->complex) c) = &d pow M)`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_of_num k (d EXP M):A` THEN REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_OF_NUM];
        ASM_SIMP_TAC[EXP_EQ_0];
        X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A}) /\
          FINITE(ring_carrier(quotient_ring (ring_of_integers k) P))`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_OF_NUM_EXP; NUMBER_FIELD_VALUATION_POW;
                     RING_OF_NUM] THEN
        MATCH_MP_TAC imul THEN REWRITE_TAC[INT_POS] THEN
        SUBGOAL_THEN `~(ring_of_num k d = ring_0 k:A)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_num k d:A`]
          NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL [`\P:A->bool. ideal_norm (ring_of_integers k) P`;
                       `S':(A->bool)->bool`; `P:A->bool`] NPRODUCT_DELETE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM_MUL] THEN
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
          IDEAL_NORM_IN_IDEAL) THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`]
          IN_RING_IDEAL_RMUL) THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
        X_GEN_TAC `g:A->complex` THEN
        REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
        REWRITE_TAC[COMPLEX_RING_OF_NUM; COMPLEX_NORM_CX; REAL_ABS_NUM;
                    REAL_OF_NUM_POW]];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\y. ring_mul k (ring_inv k c) y:A)
            {y | y IN ring_carrier(ring_of_integers k) /\
                 !g. g IN complex_embeddings k
                     ==> norm((g:A->complex) y) <=
                         &d pow M *
                         B pow (CARD(S':(A->bool)->bool) +
                                CARD(complex_embeddings k))}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; RING_OF_INTEGERS_BOUNDED_CONJUGATES_FINITE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "out")
       (CONJUNCTS_THEN2 (LABEL_TAC "box") (LABEL_TAC "inf"))))) THEN
    SUBGOAL_THEN
     `!h. h IN complex_embeddings k /\
          ~((\y. norm((h:A->complex) y)) = (\y. norm((g0:A->complex) y)))
          ==> norm(h x) <= B /\ &1 <= B * norm(h x)`
    (LABEL_TAC "inf'") THENL
     [X_GEN_TAC `h:A->complex` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`norm((h:A->complex) x)`; `b:real`] box) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_POS];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN S'
          ==> inv B <= &(ideal_norm (ring_of_integers k) P) zpow
                       --(dedekind_valuation (ring_of_integers k,k) I P (x:A))`
    (LABEL_TAC "box'") THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`&(ideal_norm (ring_of_integers k) (P:A->bool)) zpow
         --(dedekind_valuation (ring_of_integers k,k) I P (x:A))`; `b:real`]
       box) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_OF_NUM_LT;
                     ARITH_RULE `2 <= n ==> 0 < n`];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `product (complex_embeddings k) (\h. norm((h:A->complex) x)) <=
      B pow CARD(S':(A->bool)->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_PRODUCT_FORMULA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN
       `product {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ~(dedekind_valuation (ring_of_integers k,k) I P x = &0)}
                (\P. &(ideal_norm (ring_of_integers k) P) zpow
                     --(dedekind_valuation (ring_of_integers k,k) I P x)) =
        product S' (\P. &(ideal_norm (ring_of_integers k) P) zpow
                        --(dedekind_valuation (ring_of_integers k,k) I P
                             (x:A)))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
         [ASM_SMT_TAC[];
          X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
          SUBGOAL_THEN
           `dedekind_valuation (ring_of_integers k,k) I P (x:A) = &0`
          SUBST1_TAC THENL
           [ASM_SMT_TAC[]; REWRITE_TAC[INT_NEG_0; REAL_ZPOW_0]]];
        ALL_TAC] THEN
      ABBREV_TAC
       `a = product S' (\P. &(ideal_norm (ring_of_integers k) P) zpow
                            --(dedekind_valuation (ring_of_integers k,k) I P
                                 (x:A)))` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `&0 < inv B pow CARD(S':(A->bool)->bool)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `inv B pow CARD(S':(A->bool)->bool) <= a` ASSUME_TAC THENL
       [EXPAND_TAC "a" THEN
        TRANS_TAC REAL_LE_TRANS `product S' (\P:A->bool. inv B)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[PRODUCT_CONST; REAL_LE_REFL];
          MATCH_MP_TAC PRODUCT_LE THEN
          ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_MUL_RINV_UNIQ) THEN
      TRANS_TAC REAL_LE_TRANS
        `inv(inv(B:real) pow CARD(S':(A->bool)->bool))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_POW_INV; REAL_INV_INV; REAL_LE_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN complex_embeddings k
          ==> norm((g:A->complex) x) <=
              B pow (CARD(S':(A->bool)->bool) + CARD(complex_embeddings k))`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `1 <= CARD(complex_embeddings(k:A ring))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[LE_1; CARD_EQ_0; COMPLEX_EMBEDDINGS_NONEMPTY];
        ALL_TAC] THEN
      ASM_CASES_TAC
       `(\y. norm((g:A->complex) y)) = (\y. norm((g0:A->complex) y))`
      THENL
       [ALL_TAC;
        TRANS_TAC REAL_LE_TRANS `(B:real) pow 1` THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_POW_1] THEN ASM_SMT_TAC[];
          MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
          ASM_ARITH_TAC]] THEN
      ASM_CASES_TAC `norm((g:A->complex) x) <= &1` THENL
       [TRANS_TAC REAL_LE_TRANS `&1:real` THEN ASM_SIMP_TAC[REAL_POW_LE_1];
        RULE_ASSUM_TAC(REWRITE_RULE[REAL_NOT_LE])] THEN
      TRANS_TAC REAL_LE_TRANS
       `product (complex_embeddings k) (\h. norm((h:A->complex) x)) *
        B pow (CARD(complex_embeddings k) - 1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC bound THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `h:A->complex` THEN STRIP_TAC THEN
        ASM_CASES_TAC
         `(\y. norm((h:A->complex) y)) = (\y. norm((g0:A->complex) y))`
        THENL
         [SUBGOAL_THEN `norm((h:A->complex) x) = norm((g:A->complex) x)`
          SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          TRANS_TAC REAL_LE_TRANS `&1:real * &1` THEN
          CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2] THEN
          ASM_REAL_ARITH_TAC;
          ASM_SMT_TAC[]];
        TRANS_TAC REAL_LE_TRANS
         `(B:real) pow CARD(S':(A->bool)->bool) *
          B pow (CARD(complex_embeddings(k:A ring)) - 1)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[GSYM REAL_POW_ADD] THEN MATCH_MP_TAC REAL_POW_MONO THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC]];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul k c x:A` THEN
    SUBGOAL_THEN
     `ring_mul k c x IN ring_carrier k /\ ~(ring_mul k c x = ring_0 k:A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
      MP_TAC(ISPECL [`k:A ring`; `ring_mul k c x:A`]
        NUMBER_FIELD_VALUATION_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL] THEN
      ASM_CASES_TAC `(P:A->bool) IN S'` THENL
       [USE_THEN "box" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        MATCH_MP_TAC(INT_ARITH
                     `&M <= a /\ --(&M) <= b ==> &0 <= a + b:int`) THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[]; MATCH_MP_TAC vbound] THEN
        MAP_EVERY EXISTS_TAC
         [`ideal_norm (ring_of_integers k) (P:A->bool)`; `B:real`] THEN
        ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `dedekind_valuation (ring_of_integers k,k) I P (x:A) = &0`
        SUBST1_TAC THENL
         [USE_THEN "out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[INT_ADD_RID] THEN
        MP_TAC(ISPECL [`k:A ring`; `c:A`] NUMBER_FIELD_VALUATION_INTEGRAL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]]) in
  prove
   (`!k:A ring S t.
        number_field k /\ FINITE S /\ FINITE t /\
        t SUBSET group_carrier(s_unit_group k S) /\
        CARD {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k})} +
        CARD(infinite_places k) <= CARD t
        ==> ?n. (?u. u IN t /\ ~(n u = &0)) /\
                group_sum (s_unit_group k S) t
                  (\u. group_zpow (s_unit_group k S) u (n u)) =
                ring_1 k`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `S' = {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k:A})}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `FINITE(S':(A->bool)->bool) /\
      (!P. P IN S'
           ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})) /\
      (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(P IN S') ==> ~(P IN S))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "S'" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN S' ==> 2 <= ideal_norm (ring_of_integers k) (P:A->bool)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] norm2) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    SUBGOAL_THEN `(\x:A. norm((g0:A->complex) x)) IN infinite_places k`
    ASSUME_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 k:A = group_id(s_unit_group k S)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[S_UNIT_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s_unit_group k S:A group`;
      `(infinite_places k DELETE (\x:A. norm((g0:A->complex) x))) UNION
       IMAGE (\P x. &(ideal_norm (ring_of_integers k) P) zpow
                    --(dedekind_valuation (ring_of_integers k,k) I P (x:A)))
             S'`;
      `\(v:A->real) (x:A). v x`; `t:A->bool`]
     ABELIAN_GROUP_DISCRETE_DEPENDENT) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_DELETE; FINITE_IMAGE;
                   FINITE_INFINITE_PLACES];
      ASM_SIMP_TAC[S_UNIT_GROUP] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNION;
                  FORALL_IN_IMAGE; IN_DELETE; infinite_places; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `g:A->complex` THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_POS];
        X_GEN_TAC `P:A->bool` THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC REAL_ZPOW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
        MATCH_MP_TAC(ARITH_RULE `2 <= n ==> 0 < n`) THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[S_UNIT_GROUP] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_UNION;
                  FORALL_IN_IMAGE; IN_DELETE; infinite_places; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `g:A->complex` THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_MUL];
        X_GEN_TAC `P:A->bool` THEN REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; INT_NEG_ADD] THEN
        MATCH_MP_TAC REAL_ZPOW_ADD THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
        MATCH_MP_TAC(ARITH_RULE `2 <= n ==> ~(n = 0)`) THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `b:real` THEN
      MP_TAC(ISPECL [`k:A ring`; `S':(A->bool)->bool`; `g0:A->complex`;
                     `b:real`] finite) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
      ASM_SIMP_TAC[S_UNIT_GROUP] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; FORALL_IN_UNION; FORALL_IN_IMAGE;
                  IN_DELETE; infinite_places; IMP_CONJ] THEN
      X_GEN_TAC `x:A` THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC card THEN ASM_SIMP_TAC[FINITE_INFINITE_PLACES]]);;


(* ------------------------------------------------------------------------- *)
(* CARD S' + r independent S-units.                                          *)
(* ------------------------------------------------------------------------- *)

(* For P in S, an S-unit generating P^h, h the class number: its valuation   *)
(* is h at P and 0 at the other nonzero primes.                              *)
let NUMBER_FIELD_S_UNIT_PRIME_GENERATOR = prove
 (`!k:A ring S P.
        number_field k /\ P IN S /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ?a. a IN group_carrier(s_unit_group k S) /\
                !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                    ==> dedekind_valuation (ring_of_integers k,k) I Q a =
                        if Q = P then &(class_number(ring_of_integers k))
                        else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `cn = class_number(ring_of_integers k:A ring)` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRINCIPAL_IDEAL_POW_CLASS_NUMBER) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` IDEAL_GENERATED_0) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `cn:num`]
      IDEAL_POW_EQ_ZERO) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> dedekind_valuation (ring_of_integers k,k) I Q (a:A) =
            if Q = P then &cn else &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_IDEAL_POW; IDEAL_VALUATION_PRIME;
                 DEDEKIND_RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL;
                 RING_OF_INTEGERS] THEN
    ASM_CASES_TAC `Q:A->bool = P` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Q:A->bool = P)` (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_MESON_TAC[]);;

let NUMBER_FIELD_S_UNITS_INDEPENDENT = prove
 (`!k:A ring S.
        number_field k /\ FINITE S
        ==> ?t. t HAS_SIZE
                (CARD {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k})} +
                 (CARD(infinite_places k) - 1)) /\
                t SUBSET group_carrier(s_unit_group k S) /\
                !n. group_sum (s_unit_group k S) t
                      (\u. group_zpow (s_unit_group k S) u (n u)) =
                    ring_1 k
                    ==> !u. u IN t ==> n u = &0`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `S' = {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
              ~(P = {ring_0 k:A})}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(S':(A->bool)->bool) /\
    (!P. P IN S'
         ==> P IN S /\ prime_ideal (ring_of_integers k) P /\
             ~(P = {ring_0 k:A}))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S'" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NUMBER_FIELD_FUNDAMENTAL_UNITS) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "units") (CONJUNCTS_THEN2 (LABEL_TAC "indep")
     (K ALL_TAC))))) THEN
  SUBGOAL_THEN `FINITE(t0:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  ABBREV_TAC `cn = class_number(ring_of_integers k:A ring)` THEN
  SUBGOAL_THEN `~(cn = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "cn" THEN
    ASM_SIMP_TAC[NUMBER_FIELD_CLASS_NUMBER_POS;
                 ARITH_RULE `1 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S'
        ==> ?a:A. a IN group_carrier(s_unit_group k S) /\
                  !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                      ==> dedekind_valuation (ring_of_integers k,k) I Q a =
                          if Q = P then &cn else &0`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `P:A->bool`]
      NUMBER_FIELD_S_UNIT_PRIME_GENERATOR) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)->A` (LABEL_TAC "w") o
    ONCE_REWRITE_RULE[SKOLEM_THM] o
      ONCE_REWRITE_RULE[RIGHT_IMP_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!P Q. P IN S' /\ prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
          ==> dedekind_valuation (ring_of_integers k,k) I Q
                ((w:(A->bool)->A) P) =
              if Q = P then &cn else &0`
  (LABEL_TAC "vw") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "w" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u P. u IN t0 /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> dedekind_valuation (ring_of_integers k,k) I P (u:A) = &0`
  (LABEL_TAC "vu") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "units" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`] NUMBER_FIELD_VALUATION_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. ring_unit (ring_of_integers k) u
          ==> u IN group_carrier(s_unit_group k S)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`; `S:(A->bool)->bool`]
      S_UNIT_GROUP_MONO) THEN
    ASM_SIMP_TAC[EMPTY_SUBSET; S_UNIT_GROUP_EMPTY; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN S'
        ==> (w:(A->bool)->A) P IN group_carrier(s_unit_group k S)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "w" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t0 UNION IMAGE (w:(A->bool)->A) S' SUBSET
    group_carrier(s_unit_group k S)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `t0 UNION IMAGE (w:(A->bool)->A) S'` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC HAS_SIZE_UNION THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
      MAP_EVERY X_GEN_TAC [`P:A->bool`; `Q:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(w:(A->bool)->A) P = w Q` THEN
      DISCH_THEN(MP_TAC o AP_TERM
       `dedekind_valuation (ring_of_integers k,k) I (P:A->bool)`) THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
      X_GEN_TAC `u:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `u:A = w(P:A->bool)` THEN
      DISCH_THEN(MP_TAC o AP_TERM
       `dedekind_valuation (ring_of_integers k,k) I (P:A->bool)`) THEN
      ASM_SIMP_TAC[INT_OF_NUM_EQ]];
    ALL_TAC] THEN
  X_GEN_TAC `n:A->int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!P. P IN S' ==> (n:A->int)((w:(A->bool)->A) P) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism (s_unit_group k S,integer_group)
        (\x:A. dedekind_valuation (ring_of_integers k,k) I P x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; INTEGER_GROUP;
                  IN_UNIV] THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC NUMBER_FIELD_VALUATION_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u m. u IN group_carrier(s_unit_group k S)
            ==> dedekind_valuation (ring_of_integers k,k) I P
                  (group_zpow (s_unit_group k S) u m) =
                m * dedekind_valuation (ring_of_integers k,k) I P (u:A)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
      DISCH_THEN(MP_TAC o SPECL [`u:A`; `m:int`]) THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s_unit_group k S:A group`; `integer_group`;
                   `\x:A. dedekind_valuation (ring_of_integers k,k) I P x`;
                   `t0 UNION IMAGE (w:(A->bool)->A) S'`;
                   `\u:A. group_zpow (s_unit_group k S) u (n u)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABELIAN_S_UNIT_GROUP; ABELIAN_INTEGER_GROUP] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN
        ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE];
        X_GEN_TAC `u:A` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
        ASM SET_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
                REWRITE_TAC[MATCH_MP NUMBER_FIELD_VALUATION_1 th]) THEN
    SUBGOAL_THEN
     `group_sum integer_group (t0 UNION IMAGE (w:(A->bool)->A) S')
        (\x. dedekind_valuation (ring_of_integers k,k) I P
               (group_zpow (s_unit_group k S) x (n x))) =
      n(w P) * &cn`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_sum integer_group {(w:(A->bool)->A) P}
          (\x. dedekind_valuation (ring_of_integers k,k) I P
                 (group_zpow (s_unit_group k S) x (n x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
        REWRITE_TAC[SING_SUBSET; IN_UNION; IN_IMAGE; IN_SING;
                    INTEGER_GROUP] THEN
        CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `u:A` THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (DISJ_CASES_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC)) ASSUME_TAC)
        THENL
         [SUBGOAL_THEN `(u:A) IN group_carrier(s_unit_group k S)`
          ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[INT_MUL_RZERO];
          SUBGOAL_THEN `~(P:A->bool = Q)` ASSUME_TAC THENL
           [ASM_SMT_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[INT_MUL_RZERO]];
        REWRITE_TAC[GROUP_SUM_SING; INTEGER_GROUP; IN_UNIV] THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[INT_ARITH `&0:int = x <=> x = &0`; INT_ENTIRE;
                  INT_OF_NUM_EQ] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u:A. u IN t0 ==> (n:A->int) u = &0` ASSUME_TAC THENL
   [USE_THEN "indep" MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism
       (unit_group(ring_of_integers k),s_unit_group k S) (\x:A. x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                  IN_ELIM_THM; RING_OF_INTEGERS] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[S_UNIT_GROUP]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`unit_group(ring_of_integers k):A group`;
                   `s_unit_group k S:A group`; `\x:A. x`; `t0:A->bool`;
                   `\u:A. group_zpow (unit_group(ring_of_integers k)) u
                                     (n u)`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; ABELIAN_S_UNIT_GROUP] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `u:A` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
        ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM]];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (s_unit_group k S) t0
        (\u:A. group_zpow (s_unit_group k S) u (n u))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`unit_group(ring_of_integers k):A group`;
                     `s_unit_group k S:A group`; `\x:A. x`]
        GROUP_HOMOMORPHISM_ZPOW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`u:A`; `(n:A->int) u`]) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (s_unit_group k S) (t0 UNION IMAGE (w:(A->bool)->A) S')
        (\u:A. group_zpow (s_unit_group k S) u (n u))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNION; IN_UNION; IN_IMAGE] THEN
      X_GEN_TAC `u:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[GROUP_ZPOW_0];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* Fundamental S-units and the rank.                                         *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT = prove
 (`!k:A ring S x m.
        number_field k /\ x IN ring_carrier k /\
        1 <= m /\ ring_pow k x m = ring_1 k
        ==> x IN group_carrier(s_unit_group k S) /\
            ~(group_element_order (s_unit_group k S) x = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k:A) m = ring_1 k` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_RULE `1 <= m ==> ~(m = 0)`] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_pow k (x:A) m = ring_1 k` THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `dedekind_valuation (ring_of_integers k,k) I (P:A->bool)`) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; NUMBER_FIELD_VALUATION_1;
                 INT_ENTIRE; INT_OF_NUM_EQ; ARITH_RULE `1 <= m ==> ~(m = 0)`];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  ASM_SIMP_TAC[S_UNIT_GROUP_POW; ARITH_RULE `1 <= m ==> ~(m = 0)`] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(SPEC_ALL(MATCH_MP S_UNIT_GROUP th))]));;

let NUMBER_FIELD_FUNDAMENTAL_S_UNITS = prove
 (`!k:A ring S.
        number_field k /\ FINITE S
        ==> ?t. t HAS_SIZE
                (CARD {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k})} +
                 (CARD(infinite_places k) - 1)) /\
                t SUBSET group_carrier(s_unit_group k S) /\
                (!n. group_sum (s_unit_group k S) t
                       (\u. group_zpow (s_unit_group k S) u (n u)) =
                     ring_1 k
                     ==> !u. u IN t ==> n u = &0) /\
                !u. u IN group_carrier(s_unit_group k S)
                    ==> ?z n. z IN ring_carrier k /\
                              (?m. 1 <= m /\ ring_pow k z m = ring_1 k) /\
                              u = ring_mul k z
                                   (group_sum (s_unit_group k S) t
                                     (\x. group_zpow (s_unit_group k S) x
                                                     (n x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `s_unit_group k S:A group`
    FINITELY_GENERATED_ABELIAN_GROUP_FREE_PART) THEN
  ASM_SIMP_TAC[ABELIAN_S_UNIT_GROUP; FINITELY_GENERATED_S_UNIT_GROUP] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(SPEC_ALL(MATCH_MP S_UNIT_GROUP th))]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "indep") (CONJUNCTS_THEN2 (LABEL_TAC "rep")
     (LABEL_TAC "rank"))))) THEN
  REWRITE_TAC[HAS_SIZE] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE
                   `1 <= p /\ ~(s + p <= t) ==> t <= s + (p - 1)`) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `~(infinite_places(k:A ring) = {})` MP_TAC THENL
         [ASM_SIMP_TAC[infinite_places; IMAGE_EQ_EMPTY;
                       COMPLEX_EMBEDDINGS_NONEMPTY];
          ASM_SIMP_TAC[GSYM CARD_EQ_0; FINITE_INFINITE_PLACES] THEN ARITH_TAC];
        DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; `t:A->bool`]
          NUMBER_FIELD_S_UNITS_DEPENDENT) THEN
        ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `n:A->int` THEN
        DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)
          ASSUME_TAC) THEN
        REMOVE_THEN "indep" (MP_TAC o SPEC `n:A->int`) THEN
        ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
        NUMBER_FIELD_S_UNITS_INDEPENDENT) THEN
      ASM_REWRITE_TAC[HAS_SIZE] THEN
      DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) STRIP_ASSUME_TAC)) THEN
      USE_THEN "rank" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "indep" ACCEPT_TAC;
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `u:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:A->int` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(z:A) IN group_carrier(s_unit_group k S)` THEN
      ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM];
      EXISTS_TAC `group_element_order (s_unit_group k S) (z:A)` THEN
      ASM_SIMP_TAC[LE_1] THEN
      MP_TAC(ISPECL [`s_unit_group k S:A group`; `z:A`;
        `group_element_order (s_unit_group k S) (z:A)`] GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[S_UNIT_GROUP_POW; DIVIDES_REFL] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[CONJUNCT2(SPEC_ALL(MATCH_MP S_UNIT_GROUP th))])]]);;


(* ------------------------------------------------------------------------- *)
(* The S-units modulo n-th powers.                                           *)
(* ------------------------------------------------------------------------- *)

(* With ANT's form ring_order k z = n of a primitive n-th root of unity.     *)
(* Local lemmas: mul4 rearranges a product of four factors, and repmul       *)
(* multiplies a representation by the n-th power of another.                 *)
let NUMBER_FIELD_S_UNITS_MOD_POWERS =
  let mul4 = prove
   (`!G a b c d:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G
        ==> group_mul G (group_mul G a b) (group_mul G c d) =
            group_mul G (group_mul G a c) (group_mul G b d)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[abelian_group]) in
  let repmul = prove
   (`!G (z0:A) t p a q b n.
        abelian_group G /\ z0 IN group_carrier G /\ FINITE t /\
        t SUBSET group_carrier G
        ==> group_mul G
             (group_mul G (group_zpow G z0 p)
                (group_sum G t (\y. group_zpow G y (a y))))
             (group_pow G
               (group_mul G (group_zpow G z0 q)
                  (group_sum G t (\y. group_zpow G y (b y)))) n) =
            group_mul G (group_zpow G z0 (p + &n * q))
              (group_sum G t (\y. group_zpow G y (a y + &n * b y)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!y:A. y IN t ==> y IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM GROUP_NPOW] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_SUM] THEN
    SUBGOAL_THEN
     `group_zpow G (group_zpow G (z0:A) q) (&n) = group_zpow G z0 (&n * q)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_zpow G (group_sum G t (\y. group_zpow G y ((b:A->int) y))) (&n) =
      group_sum G t (\y:A. group_zpow G y (&n * b y))`
    SUBST1_TAC THENL
     [W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_ZPOW o
        lhand o snd) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `group_zpow G (z0:A) p`;
      `group_sum G t (\y:A. group_zpow G y ((a:A->int) y))`;
      `group_zpow G (z0:A) (&n * q)`;
      `group_sum G t (\y:A. group_zpow G y (&n * (b:A->int) y))`] mul4) THEN
    ASM_SIMP_TAC[GROUP_ZPOW; GROUP_SUM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD]) in
  prove
   (`!k:A ring S n z.
        number_field k /\ FINITE S /\ ~(n = 0) /\
        z IN ring_carrier k /\ ring_order k z = n
        ==> group_carrier
             (quotient_group (s_unit_group k S)
               {ring_pow k x n | x | x IN group_carrier(s_unit_group k S)})
            HAS_SIZE
            n EXP (CARD {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k})} +
                   CARD(infinite_places k))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `S' = {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k:A})}` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    ABBREV_TAC `G = s_unit_group k (S:(A->bool)->bool)` THEN
    SUBGOAL_THEN `abelian_group(G:A group)` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[ABELIAN_S_UNIT_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{ring_pow k x n | x | x IN group_carrier G} =
      IMAGE (\x:A. group_pow G x n) (group_carrier G)`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[S_UNIT_GROUP_POW; SIMPLE_IMAGE];
      ALL_TAC] THEN
    ABBREV_TAC `N = IMAGE (\x:A. group_pow G x n) (group_carrier G)` THEN
    SUBGOAL_THEN `(N:A->bool) normal_subgroup_of G /\ N subgroup_of G`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN EXPAND_TAC "N" THEN
      MP_TAC(ISPECL [`G:A group`; `G:A group`; `\x:A. group_pow G x n`]
        SUBGROUP_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; group_image];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`]
      NUMBER_FIELD_FUNDAMENTAL_S_UNITS) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "card"))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "indep")
       (LABEL_TAC "rep"))))) THEN
    SUBGOAL_THEN `!y:A. y IN t ==> y IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_id G = ring_1 k:A /\ group_mul G = ring_mul k /\
      (!x m. group_pow G x m = ring_pow k x m)`
    (LABEL_TAC "gops") THENL
     [EXPAND_TAC "G" THEN ASM_SIMP_TAC[S_UNIT_GROUP; S_UNIT_GROUP_POW];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m0:num` STRIP_ASSUME_TAC)
       (LABEL_TAC "cyc")))) THEN
    SUBGOAL_THEN
     `!x:A m. x IN ring_carrier k /\ 1 <= m /\ ring_pow k x m = ring_1 k
              ==> x IN group_carrier G /\ ~(group_element_order G x = 0)`
    (LABEL_TAC "rou") THENL
     [EXPAND_TAC "G" THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT THEN
      EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "rou" (MP_TAC o SPECL [`z0:A`; `m0:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `w = group_element_order G (z0:A)` THEN
    SUBGOAL_THEN `(n:num) divides w` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_pow k (z0:A) w = ring_1 k` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `z0:A`; `w:num`] GROUP_POW_EQ_ID) THEN
        ASM_REWRITE_TAC[DIVIDES_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow k (z:A) n = ring_1 k` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_order k (z:A) = n` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
        ALL_TAC] THEN
      USE_THEN "cyc" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `j0:num`) THEN
      UNDISCH_TAC `ring_order k (z:A) = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_POW_EQ_1] THEN
      ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    USE_THEN "gops" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) THEN
    REMOVE_THEN "gops" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!u:A. u IN group_carrier G
            ==> ?m a. u = group_mul G (group_zpow G z0 (&m))
                                      (group_sum G t (\y. group_zpow
                                                      G y (a y)))`
    (LABEL_TAC "rep2") THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `u:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `zt:A` (X_CHOOSE_THEN `a:A->int`
        STRIP_ASSUME_TAC)) THEN
      USE_THEN "cyc" (MP_TAC o SPEC `zt:A`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`j:num`; `a:A->int`] THEN
      ASM_REWRITE_TAC[GROUP_NPOW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. ~(group_element_order G (group_zpow G (z0:A) p) = 0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0; GROUP_ZPOW] THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `w:num` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM GROUP_NPOW] THEN
      ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN
      ONCE_REWRITE_TAC[INT_MUL_SYM] THEN ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
      SUBGOAL_THEN `group_zpow G (z0:A) (&w) = group_id G` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID; GSYM num_divides; DIVIDES_REFL];
        REWRITE_TAC[GROUP_ZPOW_ID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p p' (a:A->int) a'.
        group_mul G (group_zpow G z0 p)
          (group_sum G t (\y. group_zpow G y (a y))) =
        group_mul G (group_zpow G z0 p')
          (group_sum G t (\y. group_zpow G y (a' y)))
        ==> (p == p') (mod &w) /\ !y. y IN t ==> a y = a' y`
    (LABEL_TAC "uniq") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `t:A->bool`; `group_zpow G (z0:A) p`;
                     `group_zpow G (z0:A) p'`; `a:A->int`; `a':A->int`]
        ABELIAN_GROUP_FREE_PART_UNIQUE) THEN
      ASM_SIMP_TAC[GROUP_ZPOW] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `group_zpow G (z0:A) p = group_zpow G z0 p'` THEN
      ASM_SIMP_TAC[GROUP_ZPOW_EQ];
      ALL_TAC] THEN
    ABBREV_TAC
     `E = {c:A->num | (!y. y IN t ==> c y IN {i | i < n}) /\
                      (!y. ~(y IN t) ==> c y = 0)}` THEN
    SUBGOAL_THEN
     `({j | j < n} CROSS (E:(A->num)->bool)) HAS_SIZE
      n * n EXP CARD(t:A->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_CROSS THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT] THEN
      EXPAND_TAC "E" THEN MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
      ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `n EXP (CARD(S':(A->bool)->bool) + CARD(infinite_places(k:A ring))) =
      n * n EXP CARD(t:A->bool)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `~(infinite_places(k:A ring) = {})` MP_TAC THENL
       [ASM_SIMP_TAC[infinite_places; IMAGE_EQ_EMPTY;
                     COMPLEX_EMBEDDINGS_NONEMPTY];
        ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM CARD_EQ_0; FINITE_INFINITE_PLACES] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM HAS_SIZE]] THEN
    SUBGOAL_THEN
     `(!r v:A. r IN group_carrier G /\ v IN group_carrier G
               ==> group_div G (group_mul G r v) r = v) /\
      (!r r':A. r IN group_carrier G /\ r' IN group_carrier G
                ==> group_mul G r' (group_div G r r') = r)`
    (CONJUNCTS_THEN2 (LABEL_TAC "divmul") (LABEL_TAC "muldiv")) THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THENL
       [SUBGOAL_THEN `group_mul G r v = group_mul G v (r:A)` SUBST1_TAC THENL
         [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        SUBGOAL_THEN
         `group_mul G r' (group_mul G r (group_inv G r')) =
          group_mul G r (group_mul G r' (group_inv G (r':A)))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV] THEN AP_THM_TAC THEN
          AP_TERM_TAC THEN ASM_SMT_TAC[abelian_group];
          ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_RID]]];
      ALL_TAC] THEN
    ABBREV_TAC
     `rho = \j (c:A->num). group_mul G (group_zpow G (z0:A) (&j))
                             (group_sum G t (\y. group_zpow G y (&(c y))))` THEN
    SUBGOAL_THEN `!j c. (rho:num->(A->num)->A) j c IN group_carrier G`
    ASSUME_TAC THENL
     [EXPAND_TAC "rho" THEN SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_SUM;
                                     ASSUME `(z0:A) IN group_carrier G`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(quotient_group G N) =
      IMAGE (\p. right_coset G N ((rho:num->(A->num)->A) (FST p) (SND p)))
            ({j | j < n} CROSS E)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `X:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS;
                  FST; SND] THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC
          SUBST1_TAC)) THEN
        USE_THEN "rep2" (MP_TAC o SPEC `x:A`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `a:A->int`
          SUBST_ALL_TAC)) THEN
        MAP_EVERY EXISTS_TAC
         [`m MOD n`;
          `\y:A. if y IN t then num_of_int((a:A->int) y rem &n) else 0`] THEN
        SUBGOAL_THEN
         `!y:A. y IN t
                ==> &0 <= (a:A->int) y rem &n /\ a y rem &n < &n /\
                    a y rem &n + &n * a y div &n = a y`
        (LABEL_TAC "dv") THENL
         [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
          MP_TAC(SPECL [`(a:A->int) y`; `&n:int`] INT_DIVISION) THEN
          ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN INT_ARITH_TAC;
          ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [ALL_TAC;
          ASM_SIMP_TAC[DIVISION];
          EXPAND_TAC "E" THEN REWRITE_TAC[IN_ELIM_THM] THEN
          SIMP_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
          USE_THEN "dv" (MP_TAC o SPEC `y:A`) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
          ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT]] THEN
        MP_TAC(ISPECL [`G:A group`; `N:A->bool`;
          `group_mul G (group_zpow G z0 (&m))
             (group_sum G t (\y:A. group_zpow G y ((a:A->int) y)))`;
          `(rho:num->(A->num)->A) (m MOD n)
             (\y:A. if y IN t then num_of_int((a:A->int) y rem &n) else 0)`]
          RIGHT_COSET_EQ) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_SUM] THEN
        DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN
         `group_mul G (group_zpow G z0 (&m))
             (group_sum G t (\y:A. group_zpow G y ((a:A->int) y))) =
          group_mul G
           ((rho:num->(A->num)->A) (m MOD n)
              (\y:A. if y IN t then num_of_int(a y rem &n) else 0))
           (group_pow G (group_mul G (group_zpow G z0 (&(m DIV n)))
                          (group_sum G t (\y. group_zpow G y (a y div &n)))) n)`
        SUBST1_TAC THENL
         [EXPAND_TAC "rho" THEN REWRITE_TAC[] THEN
          ASM_SIMP_TAC[repmul] THEN BINOP_TAC THENL
           [AP_TERM_TAC THEN
            MP_TAC(SPECL [`m:num`; `n:num`] DIVISION) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
              [CONJUNCT1 th]) THEN
            REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
            INT_ARITH_TAC;
            MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
            REWRITE_TAC[] THEN AP_TERM_TAC THEN
            USE_THEN "dv" (MP_TAC o SPEC `y:A`) THEN
            ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
            ASM_SIMP_TAC[INT_OF_NUM_OF_INT]];
          ALL_TAC] THEN
        USE_THEN "divmul" (fun th ->
          W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
        ASM_SIMP_TAC[GROUP_POW; GROUP_MUL; GROUP_ZPOW; GROUP_SUM] THEN
        DISCH_THEN SUBST1_TAC THEN
        EXPAND_TAC "N" THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC
         `group_mul G (group_zpow G z0 (&(m DIV n)))
            (group_sum G t (\y:A. group_zpow G y ((a:A->int) y div &n)))` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_SUM];
        DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `c:A->num`
          STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `(rho:num->(A->num)->A) j c` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `c:A->num`; `j':num`; `c':A->num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(!y:A. ~(y IN t) ==> (c:A->num) y = 0 /\ (c':A->num) y = 0) /\
      (!y. y IN t ==> c y < n /\ c' y < n)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A->num) IN E` THEN UNDISCH_TAC `(c':A->num) IN E` THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `N:A->bool`;
                   `(rho:num->(A->num)->A) j c`;
                   `(rho:num->(A->num)->A) j' c'`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "N" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "rep2" (MP_TAC o SPEC `v:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mv:num` (X_CHOOSE_THEN `bv:A->int`
      SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN
     `(rho:num->(A->num)->A) j c =
      group_mul G (group_zpow G z0 (&j' + &n * &mv))
        (group_sum G t (\y:A. group_zpow G y (&((c':A->num) y) + &n * bv y)))`
    MP_TAC THENL
     [REMOVE_THEN "muldiv" (MP_TAC o SPECL
       [`(rho:num->(A->num)->A) j c`; `(rho:num->(A->num)->A) j' c'`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "rho" THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[repmul];
      ALL_TAC] THEN
    EXPAND_TAC "rho" THEN REWRITE_TAC[] THEN
    USE_THEN "uniq" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[num_congruent] THEN
      UNDISCH_TAC `(&j:int == &j' + &n * &mv) (mod &w)` THEN
      UNDISCH_TAC `(n:num) divides w` THEN REWRITE_TAC[num_divides] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
      ASM_CASES_TAC `(y:A) IN t` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[num_congruent] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o check (is_forall o concl) o
        check (fun th -> free_in `bv:A->int` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE]);;


(* ------------------------------------------------------------------------- *)
(* The logarithmic embedding of the S-units.                                 *)
(* ------------------------------------------------------------------------- *)

(* place_log k x w is log |x|_w at a place w: at INL P, -v_P(x) log N(P) =   *)
(* log(N(P) zpow --v_P(x)); at INR v, e_v log v(x) with e_v the number of    *)
(* complex embeddings g with v = norm o g.                                   *)
let place_log = define
 `(place_log (k:A ring) (x:A) (INL P:(A->bool)+(A->real)) =
     --(real_of_int(dedekind_valuation (ring_of_integers k,k) I P x)) *
     log(&(ideal_norm (ring_of_integers k) P))) /\
  (place_log (k:A ring) (x:A) (INR v:(A->bool)+(A->real)) =
     &(CARD {g | g IN complex_embeddings k /\ (\y. norm(g y)) = v}) *
     log(v x))`;;

let NUMBER_FIELD_PLACE_LOG_MUL = prove
 (`!k:A ring x y.
        number_field k /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> place_log k (ring_mul k x y) (INL P) =
                     place_log k x (INL P) + place_log k y (INL P)) /\
            (!v. v IN infinite_places k
                 ==> place_log k (ring_mul k x y) (INR v) =
                     place_log k x (INR v) + place_log k y (INR v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[place_log] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; int_add_th] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_MUL] THEN
    ASM_SIMP_TAC[LOG_MUL; COMPLEX_EMBEDDINGS_NORM_POS] THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB]]);;

(* The product formula over S' (PRODUCT_SUPERSET from the support of x), its *)
(* logarithm (LOG_PRODUCT), and the fibres of the embeddings over the        *)
(* infinite places (SUM_IMAGE_GEN).                                          *)
let NUMBER_FIELD_PLACE_LOG_SUM =
  let logzpow = prove
   (`!x n. &0 < x ==> log(x zpow n) = real_of_int n * log x`,
    (* Multivariate/transcendentals.ml *)
    ACCEPT_TAC LOG_ZPOW) in
  prove
   (`!k:A ring S x.
        number_field k /\ FINITE S /\ x IN group_carrier(s_unit_group k S)
        ==> sum (IMAGE INL {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k})} UNION
                 IMAGE INR (infinite_places k))
                (place_log k x) = &0`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `S' = {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k:A})}` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    SUBGOAL_THEN
     `FINITE(S':(A->bool)->bool) /\
      (!P. P IN S'
           ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})) /\
      (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(P IN S') ==> ~(P IN S))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "S'" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(x:A) IN group_carrier(s_unit_group k S)` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `DISJOINT (IMAGE INL (S':(A->bool)->bool))
               (IMAGE INR (infinite_places(k:A ring)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
      MESON_TAC[distinctness "sum"];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_UNION; FINITE_IMAGE; FINITE_INFINITE_PLACES] THEN
    ASM_SIMP_TAC[SUM_IMAGE; injectivity "sum"; o_DEF; place_log] THEN
    SUBGOAL_THEN
     `sum (infinite_places k)
       (\v. &(CARD {g | g IN complex_embeddings k /\ (\y. norm(g y)) = v}) *
            log(v x)) =
      sum (complex_embeddings k) (\g. log(norm((g:A->complex) x)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`\g:A->complex. \y:A. norm(g y)`;
                     `\g:A->complex. log(norm(g(x:A)))`;
                     `complex_embeddings(k:A ring)`] SUM_IMAGE_GEN) THEN
      ASM_REWRITE_TAC[GSYM infinite_places] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `sum {g | g IN complex_embeddings k /\
                 (\y. norm(g y)) = (\y:A. norm((h:A->complex) y))}
            (\g:A->complex. log(norm(h(x:A))))` THEN
      CONJ_TAC THENL
       [SIMP_TAC[SUM_CONST; FINITE_RESTRICT; ASSUME
          `FINITE(complex_embeddings(k:A ring))`] THEN
        REWRITE_TAC[];
        MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `g:A->complex` THEN
        DISCH_THEN(MP_TAC o C AP_THM `x:A` o CONJUNCT2) THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`] NUMBER_FIELD_PRODUCT_FORMULA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `product {P | prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\
                   ~(dedekind_valuation (ring_of_integers k,k) I P x = &0)}
              (\P. &(ideal_norm (ring_of_integers k) P) zpow
                   --(dedekind_valuation (ring_of_integers k,k) I P x)) =
      product S' (\P. &(ideal_norm (ring_of_integers k) P) zpow
                      --(dedekind_valuation (ring_of_integers k,k) I P
                           (x:A)))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC PRODUCT_SUPERSET THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[];
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `dedekind_valuation (ring_of_integers k,k) I P (x:A) = &0`
        SUBST1_TAC THENL
         [ASM_SMT_TAC[]; REWRITE_TAC[INT_NEG_0; REAL_ZPOW_0]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN S' ==> &0 <
      (&(ideal_norm (ring_of_integers k) (P:A->bool)):real)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      MATCH_MP_TAC(ARITH_RULE `1 < n ==> 0 < n`) THEN
      MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
      SUBGOAL_THEN
       `prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A})`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
      ASM_SMT_TAC[prime_ideal; proper_ideal; PSUBSET];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `log`) THEN
    REWRITE_TAC[LOG_1] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LOG_MUL o lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT; COMPLEX_EMBEDDINGS_NORM_POS];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[LOG_PRODUCT; REAL_ZPOW_LT; COMPLEX_EMBEDDINGS_NORM_POS] THEN
    ASM_SIMP_TAC[logzpow; int_neg_th] THEN
    REWRITE_TAC[REAL_MUL_LNEG]);;

let NUMBER_FIELD_PLACE_LOG_DOMINANT_UNIT = prove
 (`!k:A ring v.
        number_field k /\ v IN infinite_places k
        ==> ?u. ring_unit (ring_of_integers k) u /\
                (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                     ==> place_log k u (INL Q) = &0) /\
                (!w. w IN infinite_places k /\ ~(w = v)
                     ==> place_log k u (INR w) < &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:A->complex` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
    REWRITE_RULE[infinite_places; IN_IMAGE])) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->complex`]
    NUMBER_FIELD_UNIT_DOMINANT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A`] NUMBER_FIELD_VALUATION_UNIT) THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[place_log] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`] NUMBER_FIELD_VALUATION_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[int_of_num_th; REAL_NEG_0; REAL_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; infinite_places;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[place_log] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < c * --a ==> c * a < &0:real`) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((h:A->complex) u) < &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC
     `~((\x:A. norm((h:A->complex) x)) = (\x. norm((g:A->complex) x)))` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    UNDISCH_TAC `(h:A->complex) IN complex_embeddings k` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NEG_GT0] THEN
  MP_TAC(ISPECL [`norm((h:A->complex) u)`; `&1:real`] LOG_MONO_LT) THEN
  ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NORM_POS; REAL_LT_01; LOG_1]);;


(* ------------------------------------------------------------------------- *)
(* Galois conjugation.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The equivariance lemma: place_log l (f x) (f.w) = place_log l x w for     *)
(* f.(INL Q) = INL(IMAGE f Q) and f.(INR v) = INR(v o inverse f).            *)
let NUMBER_FIELD_PLACE_LOG_CONJUGATE = prove
 (`!(h:A->B) k l f x.
        number_field l /\ f IN group_carrier(galois_group(k,l) h) /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
                 ==> place_log l (f x) (INL(IMAGE f Q)) =
                     place_log l x (INL Q)) /\
            (!v. place_log l (f x) (INR(v o inverse f)) =
                 place_log l x (INR v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN REWRITE_TAC[place_log] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`; `Q:B->bool`;
                   `x:B`] NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`; `Q:B->bool`]
      NUMBER_FIELD_IDEAL_NORM_CONJUGATE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:B->real` THEN REWRITE_TAC[place_log; o_THM] THEN
  MP_TAC(ISPECL [`h:A->B`; `f:B->B`; `k:A ring`; `l:B ring`]
    GALOIS_GROUP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    ring_homomorphism(l,l) (inverse(f:B->B))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `f:B->B`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. ~(y IN ring_carrier l) ==> (f:B->B) y = y) /\
    (!y. ~(y IN ring_carrier l) ==> inverse(f:B->B) y = y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:B->B`; `ring_carrier(l:B ring)`] PERMUTES_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(f:B->B) permutes ring_carrier l` THEN
    REWRITE_TAC[permutes] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  MAP_EVERY EXISTS_TAC [`\g:B->complex. g o (f:B->B)`;
                        `\g:B->complex. g o inverse(f:B->B)`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS];
    X_GEN_TAC `g:B->complex` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[o_THM]];
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `y:B` THEN
      UNDISCH_TAC `(\y. norm((g:B->complex) y)) = v o inverse(f:B->B)` THEN
      DISCH_THEN(MP_TAC o C AP_THM `(f:B->B) y`) THEN
      ASM_REWRITE_TAC[o_THM];
      ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]];
    X_GEN_TAC `g:B->complex` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(g:B->complex) IN complex_embeddings l` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[o_THM]];
      REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `y:B` THEN
      UNDISCH_TAC `(\y. norm((g:B->complex) y)) = v` THEN
      DISCH_THEN(MP_TAC o C AP_THM `inverse(f:B->B) y`) THEN
      REWRITE_TAC[];
      ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]]]);;
