(* ========================================================================= *)
(* The Hecke operators are self-adjoint for the Petersson product.           *)
(*                                                                           *)
(* For cusp forms f and g of weight k and level one and every n > 0,         *)
(*                                                                           *)
(*   petersson_product k (hecke_operator n k f) g =                          *)
(*   petersson_product k f (hecke_operator n k g)                            *)
(*                                                                           *)
(* for every integer k (HECKE_OPERATOR_SELF_ADJOINT). Below, L is            *)
(* group_carrier modular_group, D is modular_fundamental_domain, g z is      *)
(* fractional_linear g z, f | g is modular_slash k g f, <f1,f2> is           *)
(* petersson_product k f1 f2, and the adjugate of the matrix with the rows   *)
(* (a,b) and (c,d) is the matrix with the rows (d,-b) and (-c,a).            *)
(*                                                                           *)
(* Main results:                                                             *)
(*   modular_tiling m G J D: the finite family of the measurable subsets     *)
(*     D j, j in J, of the upper half-plane is a tiling of multiplicity m    *)
(*     for the set G of matrices, that is, for almost every z the numbers    *)
(*     of the g in G with z in g(D j) are finite and add up, over j in J,    *)
(*     to m.                                                                 *)
(*   MODULAR_TILING_COSETS_GEN, MODULAR_TILING_COSETS: if every element of   *)
(*     L is g (r j) with g in G and j in J, for only one j, then the         *)
(*     translates (r j)(D) of the fundamental domain form a tiling of        *)
(*     multiplicity 2 for G, whether G contains -I or not (by                *)
(*     MODULAR_FUNDAMENTAL_DOMAIN_IMAGES of Modular/modular_action.ml:       *)
(*     almost every z lies in the images of D under exactly two matrices h   *)
(*     and -h). MODULAR_TILING_COSETS is the same statement with the         *)
(*     hypothesis that G is closed under multiplication by -I, which is not  *)
(*     needed.                                                               *)
(*   MODULAR_TILING_FRACTIONAL_LINEAR_IMAGE: an integer matrix h of positive *)
(*     determinant maps a tiling for G to a tiling for G' if h G = G' h.     *)
(*   MODULAR_TILING_INTEGRAL (and _GEN for vector-valued functions): two     *)
(*     tilings of the same multiplicity m > 0 for a set G that is closed     *)
(*     under inverses give the same sum of the integrals of h(z) / Im(z)^2   *)
(*     over the tiles, for every function h that is invariant under G and    *)
(*     for which these integrals exist absolutely. The unfolding step is     *)
(*     MODULAR_TILING_INTEGRAL_SERIES: the integrals over the intersections  *)
(*     of a set s with the translates of the tiles sum to m times the        *)
(*     integral over s.                                                      *)
(*   HECKE_DOUBLE_COSET_ADJOINT: for an integer matrix g of determinant n,   *)
(*     the sum of the <f1 | m, f2> over the m in hecke_matrices n in the     *)
(*     double coset L g L is the sum of the <f1, f2 | m> over the m in the   *)
(*     double coset of the adjugate of g.                                    *)
(*   HECKE_OPERATOR_SELF_ADJOINT: as above.                                  *)
(*   HECKE_OPERATOR_EIGENVALUE_REAL, HECKE_OPERATOR_EIGENFUNCTIONS_          *)
(*     ORTHOGONAL: the eigenvalues of T_n on cusp forms are real, and        *)
(*     eigenfunctions with different eigenvalues are orthogonal.             *)
(*   HECKE_EIGENFORM_QCOEFFICIENT_REAL, HECKE_EIGENFORMS_DISTINCT_           *)
(*     ORTHOGONAL: a cusp form that is an eigenfunction of all T_n and has   *)
(*     the q-coefficient 1 at the index 1 has real q-coefficients, and two   *)
(*     such forms are orthogonal unless they agree on the upper half-plane.  *)
(*   MODULAR_TILING_REPRESENTATIVES: for a subgroup G of the modular group,  *)
(*     the translates x(D) of the fundamental domain by a finite set of      *)
(*     representatives x of the cosets G x form a tiling of multiplicity 2   *)
(*     for G.                                                                *)
(*   MODULAR_TILING_INTEGRAL_MULTIPLICITY_GEN,                               *)
(*     MODULAR_TILING_INTEGRAL_MULTIPLICITY: two tilings of the              *)
(*     multiplicities m and m' for the same set G give sums of integrals in  *)
(*     the ratio m : m' (m' times the sum over the tiles of the first is m   *)
(*     times the sum for the second; for vector-valued functions h, and for  *)
(*     complex h).                                                           *)
(*                                                                           *)
(* Method. For a matrix g of determinant n, the h in L with g h in L g form  *)
(* a set G(g) that is closed under inverses, the function f1 cnj(f2 | g) y^k *)
(* is invariant under it, and the classes L m, m in hecke_matrices n, in     *)
(* the double coset L g L correspond to the cosets G(g) r with g r in L m    *)
(* (HECKE_MATRICES_EXISTS, HECKE_MATRICES_UNIQUE), so that the translates    *)
(* r(D) form a tiling for G(g) (MODULAR_TILING_HECKE_MATRICES). With g' the  *)
(* adjugate of g, <f1 | m, f2> is the integral of F = f1 cnj(f2 | g') y^k    *)
(* over the tile g r(D), by MODULAR_SLASH_MUL_CNJ_ADJUGATE and the           *)
(* invariance of dx dy / y^2, and these tiles form a tiling for the set      *)
(* g G(g) g^-1 = G(g'); and <f1, f2 | m'> is the integral of the same F      *)
(* over the tile r'(D) of the tiling for G(g') that belongs to the double    *)
(* coset of g'. So HECKE_DOUBLE_COSET_ADJOINT follows from the tiling        *)
(* theorem. No induction over prime powers and no relation between the       *)
(* T_n is used: the sums over hecke_matrices n are compared by a double      *)
(* counting, with the weight 1 / (size of the class) for each m, which       *)
(* needs only that being in the same double coset is an equivalence          *)
(* relation and that the adjugate reverses it.                               *)
(*                                                                           *)
(* The tiling lemmas, and the counting lemma on which they rest, adapt       *)
(* FLT/mf_petersson.ml, where the tiling theorem is used for prime n         *)
(* and the general case is reduced to it by the relations between the T_n.   *)
(* The counting lemma is general measure theory and is in                    *)
(* Multivariate/measure.ml (INTEGRAL_MULTIPLICITY_SERIES): if f is           *)
(* absolutely integrable on s and almost every point of s lies in finitely   *)
(* many, at most m, of the measurable sets a i, i in k, then the integrals   *)
(* of f over the sets s INTER a i sum to the integral over s of f times the  *)
(* number of the a i that contain the point, and so to m times the integral  *)
(* of f over s if that number is m almost everywhere                         *)
(* (INTEGRAL_CONSTANT_MULTIPLICITY_SERIES).                                  *)
(* ========================================================================= *)

needs "Modular/petersson.ml";;
needs "Modular/hecke.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Tilings. The finite family of the measurable subsets D j, j in J, of the  *)
(* upper half-plane is a tiling of multiplicity m for the set G of matrices  *)
(* if for almost every z the numbers of the g in G with z in the image of    *)
(* D j under g are finite and add up, over j in J, to m.                     *)
(* ------------------------------------------------------------------------- *)

let modular_tiling = new_definition
 `modular_tiling m (G:int^2^2->bool) (J:A->bool) (D:A->complex->bool) <=>
        FINITE J /\
        (!j. j IN J
             ==> D j SUBSET upper_halfplane /\ lebesgue_measurable(D j)) /\
        ?t. negligible t /\
            !z. z IN upper_halfplane DIFF t
                ==> (!j. j IN J
                         ==> FINITE {g | g IN G /\
                                         z IN IMAGE (fractional_linear g)
                                                    (D j)}) /\
                    nsum J (\j. CARD {g | g IN G /\
                                          z IN IMAGE (fractional_linear g)
                                                     (D j)}) = m`;;

(* ------------------------------------------------------------------------- *)
(* The translates of the fundamental domain by a system of representatives r *)
(* j of the cosets G r of a set G of matrices of the modular group form a    *)
(* tiling of multiplicity 2, whether G contains -I or not: almost every z    *)
(* lies in the images of the fundamental domain under exactly two matrices h *)
(* and -h, and each of them is g (r j) for one pair g, j.                    *)
(* (MODULAR_TILING_COSETS is the same statement with the additional          *)
(* hypothesis that G is closed under multiplication by -I, which is not      *)
(* needed.)                                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_COSETS_GEN = prove
 (`!G (J:A->bool) r.
        G SUBSET group_carrier modular_group /\
        FINITE J /\
        (!j. j IN J ==> r j IN group_carrier modular_group) /\
        (!h. h IN group_carrier modular_group
             ==> ?g j. g IN G /\ j IN J /\
                       h = group_mul modular_group g (r j)) /\
        (!g g' j j'.
             g IN G /\ g' IN G /\ j IN J /\ j' IN J /\
             group_mul modular_group g (r j) =
             group_mul modular_group g' (r j')
             ==> j = j')
        ==> modular_tiling 2 G J
              (\j. IMAGE (fractional_linear (r j))
                         modular_fundamental_domain)`,
  let lemma = prove
   (`!(a:B) b p q.
          (p /\ q ==> ~(a = b))
          ==> CARD((if p then {a} else {}) UNION (if q then {b} else {})) =
              (if p then 1 else 0) + (if q then 1 else 0)`,
    REPEAT GEN_TAC THEN
    MAP_EVERY ASM_CASES_TAC [`p:bool`; `q:bool`] THEN
    ASM_REWRITE_TAC[UNION_EMPTY; CARD_SING; CARD_CLAUSES; ARITH] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[SET_RULE `{a:B} UNION {b} = {a,b}`; CARD_CLAUSES;
                 FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
                 ARITH]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (ASSUME_TAC o ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c /\ d /\ e ==> f <=>
        a /\ b /\ c /\ d /\ ~f ==> ~e`]))))) THEN
  REWRITE_TAC[modular_tiling] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r:A->int^2^2) j IN group_carrier modular_group`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_MODULAR_GROUP] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE;
      MATCH_MP_TAC LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE] THEN
    ASM_REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
                    LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  EXISTS_TAC
   `UNIONS {IMAGE (fractional_linear g)
                  (frontier modular_fundamental_domain) |
            g IN group_carrier modular_group}` THEN
  REWRITE_TAC[NEGLIGIBLE_UNIONS_MODULAR_IMAGES_FRONTIER] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DIFF] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IMAGES) THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:int^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `h1 = group_mul modular_group (ring_mat2 (-- &1) (&0) (&0) (-- &1)) h0` THEN
  SUBGOAL_THEN
   `h1 IN group_carrier modular_group /\ ~(h1:int^2^2 = h0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h1" THEN ASM_SIMP_TAC[GROUP_MUL; MODULAR_GROUP_NEG_1] THEN
    MP_TAC(ISPECL
     [`modular_group`; `ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2`;
      `group_id modular_group:int^2^2`; `h0:int^2^2`]
     GROUP_MUL_RCANCEL) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; MODULAR_GROUP_NEG_1] THEN
    REWRITE_TAC[MODULAR_GROUP_ID; MODULAR_GROUP_NEG_1_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(?g0 j0. g0 IN G /\ (j0:A) IN J /\
             h0 = group_mul modular_group g0 (r j0)) /\
    (?g1 j1. g1 IN G /\ (j1:A) IN J /\
             h1 = group_mul modular_group g1 (r j1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN G ==> g IN group_carrier modular_group`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> {g | g IN G /\
                 z IN IMAGE (fractional_linear g)
                            (IMAGE (fractional_linear ((r:A->int^2^2) j))
                                   modular_fundamental_domain)} =
            (if j = j0 then {g0} else {}) UNION
            (if j = j1 then {g1} else {})`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!g. g IN G
          ==> (z IN IMAGE (fractional_linear g)
                          (IMAGE (fractional_linear ((r:A->int^2^2) j))
                                 modular_fundamental_domain) <=>
               group_mul modular_group g (r j) = h0 \/
               group_mul modular_group g (r j) = h1)`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `g IN group_carrier modular_group /\
        (r:A->int^2^2) j IN group_carrier modular_group`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL
       [`g:int^2^2`; `(r:A->int^2^2) j`; `modular_fundamental_domain`]
       IMAGE_FRACTIONAL_LINEAR_MUL) THEN
      ANTS_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[IN_MODULAR_GROUP]) THEN
        ASM_REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
        CONV_TAC INT_REDUCE_CONV;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `group_mul modular_group g ((r:A->int^2^2) j)` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; GROUP_MUL; IN_INSERT; NOT_IN_EMPTY];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `g:int^2^2` THEN
    ASM_CASES_TAC `(g:int^2^2) IN G` THENL
     [ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY] THEN ASM_SMT_TAC[]] THEN
    SUBGOAL_THEN
     `!g' j'. g' IN G /\ (j':A) IN J
              ==> (group_mul modular_group g (r j) =
                   group_mul modular_group g' (r j') <=>
                   j = j' /\ g = g')`
     (fun th -> ASM_SIMP_TAC[th])
    THENL
     [REPEAT STRIP_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `j:A = j'` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`modular_group`; `g:int^2^2`; `g':int^2^2`; `(r:A->int^2^2) j'`]
       GROUP_MUL_RCANCEL) THEN
      ASM_SIMP_TAC[];
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j0:A) = j1 ==> ~(g0:int^2^2 = g1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[FINITE_UNION] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[FINITE_SING; FINITE_EMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `nsum (J:A->bool)
         (\j. (if j = j0 then 1 else 0) + (if j = j1 then 1 else 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC lemma THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[NSUM_ADD] THEN REWRITE_TAC[NSUM_DELTA] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let MODULAR_TILING_COSETS = prove
 (`!G (J:A->bool) r.
        G SUBSET group_carrier modular_group /\
        (!g. g IN G
             ==> group_mul modular_group
                   (ring_mat2 (-- &1) (&0) (&0) (-- &1)) g IN G) /\
        FINITE J /\
        (!j. j IN J ==> r j IN group_carrier modular_group) /\
        (!h. h IN group_carrier modular_group
             ==> ?g j. g IN G /\ j IN J /\
                       h = group_mul modular_group g (r j)) /\
        (!g g' j j'.
             g IN G /\ g' IN G /\ j IN J /\ j' IN J /\
             group_mul modular_group g (r j) =
             group_mul modular_group g' (r j')
             ==> j = j')
        ==> modular_tiling 2 G J
              (\j. IMAGE (fractional_linear (r j))
                         modular_fundamental_domain)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_TILING_COSETS_GEN THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The image of a tiling for G under an integer matrix h of positive         *)
(* determinant is a tiling for G' if h conjugates G into G', that is, if     *)
(* every g' h with g' in G' is h g with g in G, and conversely.              *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_FRACTIONAL_LINEAR_IMAGE = prove
 (`!m G G' (J:A->bool) D h.
        modular_tiling m G J D /\
        G SUBSET group_carrier modular_group /\
        G' SUBSET group_carrier modular_group /\
        &0 < ring_matrix_det integer_ring h /\
        (!g. g IN G
             ==> ?g'. g' IN G' /\
                      ring_matrix_mul integer_ring g' h =
                      ring_matrix_mul integer_ring h g) /\
        (!g'. g' IN G'
              ==> ?g. g IN G /\
                      ring_matrix_mul integer_ring g' h =
                      ring_matrix_mul integer_ring h g)
        ==> modular_tiling m G' J (\j. IMAGE (fractional_linear h) (D j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_tiling] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC)))
   STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_matrix_det integer_ring (h:int^2^2) = &0)`
  ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE;
      MATCH_MP_TAC LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (fractional_linear h) (t INTER upper_halfplane)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_FRACTIONAL_LINEAR_IMAGE THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `t:complex->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w. w IN upper_halfplane /\ z = fractional_linear h w`
   (X_CHOOSE_THEN `w:complex` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
  THENL
   [MP_TAC(SPEC `h:int^2^2` IMAGE_FRACTIONAL_LINEAR_UPPER_HALFPLANE_POS) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((w:complex) IN t)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:complex`) THEN
  ASM_REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j g' g.
        j IN J /\ g' IN G' /\ g IN G /\
        ring_matrix_mul integer_ring g' h = ring_matrix_mul integer_ring h g
        ==> (fractional_linear h w IN
             IMAGE (fractional_linear g')
                   (IMAGE (fractional_linear h) ((D:A->complex->bool) j)) <=>
             w IN IMAGE (fractional_linear g) (D j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_det integer_ring (g':int^2^2) = &1 /\
      ring_matrix_det integer_ring (g:int^2^2) = &1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (fractional_linear g')
            (IMAGE (fractional_linear h) ((D:A->complex->bool) j)) =
      IMAGE (fractional_linear h) (IMAGE (fractional_linear g) (D j))`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`g':int^2^2`; `h:int^2^2`; `(D:A->complex->bool) j`]
        IMAGE_FRACTIONAL_LINEAR_MUL) THEN
      MP_TAC(SPECL [`h:int^2^2`; `g:int^2^2`; `(D:A->complex->bool) j`]
        IMAGE_FRACTIONAL_LINEAR_MUL) THEN
      ASM_SIMP_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (fractional_linear g) ((D:A->complex->bool) j) SUBSET
      upper_halfplane`
    MP_TAC THENL
     [MATCH_MP_TAC IMAGE_FRACTIONAL_LINEAR_SUBSET_UPPER_HALFPLANE THEN
      ASM_SIMP_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(SPEC `h:int^2^2` FRACTIONAL_LINEAR_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `w IN upper_halfplane` THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \g:int^2^2. @g':int^2^2.
           g' IN G' /\
           ring_matrix_mul integer_ring g' h =
           ring_matrix_mul integer_ring h g` THEN
  SUBGOAL_THEN
   `!g. g IN G
        ==> (c:int^2^2->int^2^2) g IN G' /\
            ring_matrix_mul integer_ring (c g) h =
            ring_matrix_mul integer_ring h g`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> {g' | g' IN G' /\
                  fractional_linear h w IN
                  IMAGE (fractional_linear g')
                        (IMAGE (fractional_linear h)
                               ((D:A->complex->bool) j))} =
            IMAGE (c:int^2^2->int^2^2)
                  {g | g IN G /\ w IN IMAGE (fractional_linear g) (D j)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g':int^2^2` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?g. g IN G /\
            ring_matrix_mul integer_ring (g':int^2^2) (h:int^2^2) =
            ring_matrix_mul integer_ring h g`
      STRIP_ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:int^2^2` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`g':int^2^2`; `(c:int^2^2->int^2^2) g`; `h:int^2^2`]
         INTEGER_MATRIX_MUL_RCANCEL) THEN
        ASM_SIMP_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPECL
         [`j:A`; `g':int^2^2`; `g:int^2^2`]) THEN
        ASM_REWRITE_TAC[]];
      X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`j:A`; `(c:int^2^2->int^2^2) g`; `g:int^2^2`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  EXPAND_TAC "m" THEN MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:A` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int^2^2`; `y:int^2^2`; `h:int^2^2`]
    INTEGER_MATRIX_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unfolding along a tiling: if G is the injective image of a set k of       *)
(* natural numbers under e, then the integrals of f over the intersections   *)
(* of s with the images of the tiles under the e i, i in k, sum to m times   *)
(* the integral of f over s.                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_INTEGRAL_SERIES = prove
 (`!m (J:A->bool) D (e:num->int^2^2) k s (f:complex->real^N).
        modular_tiling m (IMAGE e k) J D /\
        (!i. i IN k ==> e i IN group_carrier modular_group) /\
        (!i i'. i IN k /\ i' IN k /\ e i = e i' ==> i = i') /\
        s SUBSET upper_halfplane /\ f absolutely_integrable_on s
        ==> ((\i. vsum J
                   (\j. integral
                         (s INTER IMAGE (fractional_linear (e i)) (D j)) f))
             sums (&m % integral s f)) k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_tiling] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (ASSUME_TAC o ONCE_REWRITE_RULE[TAUT
       `a /\ b /\ c ==> d <=> a /\ b /\ ~d ==> ~c`])
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!x j. x IN upper_halfplane DIFF t /\ j IN J
          ==> FINITE {i | i IN k /\
                          x IN IMAGE (fractional_linear ((e:num->int^2^2) i))
                                     ((D:A->complex->bool) j)} /\
              CARD {i | i IN k /\
                        x IN IMAGE (fractional_linear (e i)) (D j)} =
              CARD {g | g IN IMAGE e k /\
                        x IN IMAGE (fractional_linear g) (D j)}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{g | g IN IMAGE (e:num->int^2^2) k /\
           x IN IMAGE (fractional_linear g) ((D:A->complex->bool) j)} =
      IMAGE e {i | i IN k /\ x IN IMAGE (fractional_linear (e i)) (D j)}`
    ASSUME_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o check
       (is_conj o snd o dest_imp o snd o dest_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `j:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (\x. &(CARD {i | i IN k /\
                             x IN IMAGE (fractional_linear
                                          ((e:num->int^2^2) i))
                                        ((D:A->complex->bool) j)}) %
                 (f:complex->real^N) x) absolutely_integrable_on s /\
            ((\i. integral (s INTER IMAGE (fractional_linear (e i)) (D j)) f)
             sums
             integral s
              (\x. &(CARD {i | i IN k /\
                               x IN IMAGE (fractional_linear (e i)) (D j)}) %
                   f x)) k`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:complex->real^N`; `s:complex->bool`;
      `\i. IMAGE (fractional_linear ((e:num->int^2^2) i))
                 ((D:A->complex->bool) j)`;
      `k:num->bool`; `m:num`] INTEGRAL_MULTIPLICITY_SERIES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_matrix_det integer_ring ((e:num->int^2^2) i) = &1`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM IN_MODULAR_GROUP]; CONV_TAC INT_REDUCE_CONV];
      EXISTS_TAC `t:complex->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `x IN upper_halfplane DIFF t` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o check
       (is_conj o snd o dest_imp o snd o dest_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MP_TAC(ISPECL
       [`{j:A}`; `J:A->bool`;
        `\j. CARD {g | g IN IMAGE (e:num->int^2^2) k /\
                       x IN IMAGE (fractional_linear g)
                                  ((D:A->complex->bool) j)}`]
       NSUM_SUBSET_SIMPLE) THEN
      ASM_REWRITE_TAC[NSUM_SING; SING_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\j i. integral
            (s INTER IMAGE (fractional_linear ((e:num->int^2^2) i))
                           ((D:A->complex->bool) j))
            (f:complex->real^N)`;
    `\j. integral s
          (\x. &(CARD {i | i IN k /\
                           x IN IMAGE (fractional_linear
                                        ((e:num->int^2^2) i))
                                      ((D:A->complex->bool) j)}) %
               (f:complex->real^N) x)`;
    `k:num->bool`; `J:A->bool`] SERIES_VSUM_FINITE) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\j x. &(CARD {i | i IN k /\
                       x IN IMAGE (fractional_linear ((e:num->int^2^2) i))
                                  ((D:A->complex->bool) j)}) %
           (f:complex->real^N) x`;
    `s:complex->bool`; `J:A->bool`] INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `integral s (\x. &m % (f:complex->real^N) x)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC INTEGRAL_CMUL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]] THEN
  MATCH_MP_TAC INTEGRAL_SPIKE THEN EXISTS_TAC `t:complex->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN upper_halfplane DIFF t` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM; REAL_OF_NUM_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o check
   (is_conj o snd o dest_imp o snd o dest_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tiling theorem. For a set G of matrices of the modular group that is  *)
(* closed under inverses, and a function h on the upper half-plane that is   *)
(* invariant under G, two tilings of the same multiplicity m > 0 give the    *)
(* same sum of the integrals of h with respect to dx dy / y^2 over the       *)
(* tiles. Both sums, multiplied by m, are unfolded along the other tiling    *)
(* (with the enumerations i |-> e i and i |-> inverse of e i of G), and the  *)
(* two series are equal term by term: the integral over D' INTER g^-1(D)     *)
(* is the integral over D INTER g(D'), by the invariance of h and of the     *)
(* area element.                                                             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_INTEGRAL_GEN = prove
 (`!m G (J:A->bool) D (J':B->bool) D' (h:complex->real^N).
        G SUBSET group_carrier modular_group /\
        (!g. g IN G ==> group_inv modular_group g IN G) /\
        ~(m = 0) /\
        modular_tiling m G J D /\ modular_tiling m G J' D' /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> h(fractional_linear g z) = h z) /\
        (!j. j IN J
             ==> (\z. inv(Im z pow 2) % h z) absolutely_integrable_on D j) /\
        (!j. j IN J'
             ==> (\z. inv(Im z pow 2) % h z) absolutely_integrable_on D' j)
        ==> vsum J (\j. integral (D j) (\z. inv(Im z pow 2) % h z)) =
            vsum J' (\j. integral (D' j) (\z. inv(Im z pow 2) % h z))`,
  let lemma = prove
   (`!g (h:complex->real^N) s t.
          g IN group_carrier modular_group /\
          s SUBSET upper_halfplane /\ lebesgue_measurable s /\
          t SUBSET upper_halfplane /\ lebesgue_measurable t /\
          (!z. z IN upper_halfplane
               ==> h(fractional_linear (group_inv modular_group g) z) = h z) /\
          (\z. inv(Im z pow 2) % h z) absolutely_integrable_on s
          ==> integral
                (t INTER
                 IMAGE (fractional_linear (group_inv modular_group g)) s)
                (\z. inv(Im z pow 2) % h z) =
              integral (s INTER IMAGE (fractional_linear g) t)
                       (\z. inv(Im z pow 2) % h z)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `r = s INTER IMAGE (fractional_linear g) t` THEN
    SUBGOAL_THEN
     `ring_matrix_det integer_ring (g:int^2^2) = &1 /\
      ring_matrix_det integer_ring (group_inv modular_group g:int^2^2) = &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM IN_MODULAR_GROUP; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `r SUBSET upper_halfplane /\ lebesgue_measurable r`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `t INTER IMAGE (fractional_linear (group_inv modular_group g)) s =
      IMAGE (fractional_linear (group_inv modular_group g)) r`
    SUBST1_TAC THENL
     [EXPAND_TAC "r" THEN
      MP_TAC(SPEC `g:int^2^2` FRACTIONAL_LINEAR_MODULAR_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      CONJ_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`group_inv modular_group g:int^2^2`; `h:complex->real^N`;
      `r:complex->bool`;
      `integral r (\z. inv(Im z pow 2) % (h:complex->real^N) z)`]
     HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
    SUBGOAL_THEN
     `!z. z IN r
          ==> inv(Im z pow 2) %
              (h:complex->real^N)
                (fractional_linear (group_inv modular_group g) z) =
              inv(Im z pow 2) % h z`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
      EXISTS_TAC `\z. inv(Im z pow 2) % (h:complex->real^N) z` THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "r" THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_INTER THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_FRACTIONAL_LINEAR_IMAGE THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(J:A->bool) /\ FINITE(J':B->bool) /\
    (!j. j IN J
         ==> (D:A->complex->bool) j SUBSET upper_halfplane /\
             lebesgue_measurable(D j)) /\
    (!j. j IN J'
         ==> (D':B->complex->bool) j SUBSET upper_halfplane /\
             lebesgue_measurable(D' j))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `modular_tiling m G (J:A->bool) D`) THEN
    MP_TAC(ASSUME `modular_tiling m G (J':B->bool) D'`) THEN
    REWRITE_TAC[modular_tiling] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `COUNTABLE(G:int^2^2->bool)` MP_TAC THENL
   [ASM_MESON_TAC[COUNTABLE_SUBSET; COUNTABLE_MODULAR_GROUP]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [COUNTABLE_AS_INJECTIVE_IMAGE_SUBSET] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e:num->int^2^2`; `k:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
   (ASSUME_TAC o ONCE_REWRITE_RULE[TAUT
     `a /\ b /\ c ==> d <=> a /\ b /\ ~d ==> ~c`])) THEN
  ABBREV_TAC `f = \z. inv(Im z pow 2) % (h:complex->real^N) z` THEN
  SUBGOAL_THEN
   `(!i. i IN k ==> (e:num->int^2^2) i IN group_carrier modular_group) /\
    (!i. i IN k ==> group_inv modular_group (e i) IN IMAGE e k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\i. group_inv modular_group ((e:num->int^2^2) i)) k = IMAGE e k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `group_inv modular_group ((e:num->int^2^2) i) IN IMAGE e k`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `i':num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\i. vsum J (\j. vsum J'
            (\j'. integral
                   ((D:A->complex->bool) j INTER
                    IMAGE (fractional_linear ((e:num->int^2^2) i))
                          ((D':B->complex->bool) j'))
                   (f:complex->real^N)))) sums
     vsum J (\j. &m % integral (D j) f)) k /\
    ((\i. vsum J' (\j'. vsum J
            (\j. integral
                  (D' j' INTER
                   IMAGE (fractional_linear (group_inv modular_group (e i)))
                         (D j))
                  f))) sums
     vsum J' (\j'. &m % integral (D' j') f)) k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SERIES_VSUM_FINITE THEN
    ASM_REWRITE_TAC[] THENL
     [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULAR_TILING_INTEGRAL_SERIES THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      X_GEN_TAC `j':B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`m:num`; `J:A->bool`; `D:A->complex->bool`;
        `\i. group_inv modular_group ((e:num->int^2^2) i)`;
        `k:num->bool`; `(D':B->complex->bool) j'`; `f:complex->real^N`]
       MODULAR_TILING_INTEGRAL_SERIES) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[GROUP_INV_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i. vsum J (\j. vsum J'
            (\j'. integral
                   ((D:A->complex->bool) j INTER
                    IMAGE (fractional_linear ((e:num->int^2^2) i))
                          ((D':B->complex->bool) j'))
                   (f:complex->real^N)))`;
    `vsum J (\j. &m % integral ((D:A->complex->bool) j)
                                (f:complex->real^N))`;
    `vsum J' (\j'. &m % integral ((D':B->complex->bool) j')
                                  (f:complex->real^N))`;
    `k:num->bool`] SERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[VSUM_LMUL; VECTOR_MUL_LCANCEL; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    SUMS_EQ) o check (fun th ->
      free_in `vsum J' (\j'. &m % integral ((D':B->complex->bool) j')
                                  (f:complex->real^N))` (concl th))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j':B` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(e:num->int^2^2) i`; `h:complex->real^N`; `(D:A->complex->bool) j`;
    `(D':B->complex->bool) j'`] lemma) THEN
  ASM_SIMP_TAC[]);;

let MODULAR_TILING_INTEGRAL = prove
 (`!m G (J:A->bool) D (J':B->bool) D' h.
        G SUBSET group_carrier modular_group /\
        (!g. g IN G ==> group_inv modular_group g IN G) /\
        ~(m = 0) /\
        modular_tiling m G J D /\ modular_tiling m G J' D' /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> h(fractional_linear g z) = h z) /\
        (!j. j IN J
             ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on D j) /\
        (!j. j IN J'
             ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on D' j)
        ==> vsum J (\j. integral (D j) (\z. h z / Cx(Im z pow 2))) =
            vsum J' (\j. integral (D' j) (\z. h z / Cx(Im z pow 2)))`,
  let lemma = prove
   (`!w y. w / Cx(y pow 2) = inv(y pow 2) % w`,
    REWRITE_TAC[COMPLEX_CMUL; CX_INV; complex_div] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM) in
  REWRITE_TAC[lemma] THEN MATCH_ACCEPT_TAC MODULAR_TILING_INTEGRAL_GEN);;

(* ------------------------------------------------------------------------- *)
(* The function f1 cnj(f2 | g) y^k for an integer matrix g of positive       *)
(* determinant and functions f1 and f2 that are invariant under the slash    *)
(* operator of the modular group. If g r = h m with r and h in the modular   *)
(* group, its value at r z is the value of f1 cnj(f2 | m) y^k at z; and      *)
(* the value of (f1 | m) cnj(f2) y^k at z is the value at g r z of           *)
(* f1 cnj(f2 | g') y^k, where g' is the adjugate of g.                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_MUL_CNJ_COSET = prove
 (`!k f1 f2 g m r h z.
        (!h' w. h' IN group_carrier modular_group /\ w IN upper_halfplane
                ==> modular_slash k h' f1 w = f1 w) /\
        (!h' w. h' IN group_carrier modular_group /\ w IN upper_halfplane
                ==> modular_slash k h' f2 w = f2 w) /\
        &0 < ring_matrix_det integer_ring g /\
        &0 < ring_matrix_det integer_ring m /\
        r IN group_carrier modular_group /\
        h IN group_carrier modular_group /\
        ring_matrix_mul integer_ring g r = ring_matrix_mul integer_ring h m /\
        z IN upper_halfplane
        ==> f1(fractional_linear r z) *
            cnj(modular_slash k g f2 (fractional_linear r z)) *
            Cx(Im(fractional_linear r z) zpow k) =
            f1 z * cnj(modular_slash k m f2 z) * Cx(Im z zpow k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:int`; `r:int^2^2`; `f1:complex->complex`;
    `modular_slash k g f2`; `z:complex`] MODULAR_SLASH_MUL_CNJ_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (r:int^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `r IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP; INT_LT_01];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM MODULAR_SLASH_MUL; MODULAR_SLASH_MUL_INVARIANT]);;

let MODULAR_SLASH_MUL_CNJ_ADJUGATE_COSET = prove
 (`!k f1 f2 a b c d m r h z.
        (!h' w. h' IN group_carrier modular_group /\ w IN upper_halfplane
                ==> modular_slash k h' f1 w = f1 w) /\
        (!h' w. h' IN group_carrier modular_group /\ w IN upper_halfplane
                ==> modular_slash k h' f2 w = f2 w) /\
        &0 < a * d - b * c /\
        &0 < ring_matrix_det integer_ring m /\
        r IN group_carrier modular_group /\
        h IN group_carrier modular_group /\
        ring_matrix_mul integer_ring (ring_mat2 a b c d) r =
        ring_matrix_mul integer_ring h m /\
        z IN upper_halfplane
        ==> f1(fractional_linear
                (ring_matrix_mul integer_ring (ring_mat2 a b c d) r) z) *
            cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2
                 (fractional_linear
                   (ring_matrix_mul integer_ring (ring_mat2 a b c d) r) z)) *
            Cx(Im(fractional_linear
                   (ring_matrix_mul integer_ring (ring_mat2 a b c d) r) z)
               zpow k) =
            modular_slash k m f1 z * cnj(f2 z) * Cx(Im z zpow k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `modular_slash k m f1 z =
    modular_slash k
     (ring_matrix_mul integer_ring (ring_mat2 a b c d) (r:int^2^2)) f1 z`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULAR_SLASH_MUL_INVARIANT]; ALL_TAC] THEN
  UNDISCH_THEN
   `ring_matrix_mul integer_ring (ring_mat2 a b c d) (r:int^2^2) =
    ring_matrix_mul integer_ring (h:int^2^2) (m:int^2^2)` (K ALL_TAC) THEN
  UNDISCH_TAC `r IN group_carrier modular_group` THEN
  SPEC_TAC(`r:int^2^2`,`r:int^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2;
              INTEGER_MATRIX_MUL_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a * p + b * r) * (c * q + d * s) - (a * q + b * s) * (c * p + d * r) =
    a * d - b * c:int`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p * s - q * r:int = &1` THEN CONV_TAC INT_RING; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:int`; `a * p + b * r:int`; `a * q + b * s:int`; `c * p + d * r:int`;
    `c * q + d * s:int`; `f1:complex->complex`; `f2:complex->complex`;
    `z:complex`] MODULAR_SLASH_MUL_CNJ_ADJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (c * q + d * s) (--(a * q + b * s)) (--(c * p + d * r))
              (a * p + b * r):int^2^2 =
    ring_matrix_mul integer_ring (ring_mat2 s (--q) (--r) p)
                                 (ring_mat2 d (--b) (--c) a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULAR_SLASH_MUL_INVARIANT THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC;
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2]]);;

(* ------------------------------------------------------------------------- *)
(* Hence, for cusp forms f1 and f2 of level one, the Petersson products of   *)
(* f1 | m with f2 and of f1 with f2 | m are integrals with respect to        *)
(* dx dy / y^2 over translates of the fundamental domain.                    *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_SLASH_LEFT = prove
 (`!k f1 f2 a b c d m r h.
        f1 IN cusp_forms k (group_carrier modular_group) /\
        f2 IN cusp_forms k (group_carrier modular_group) /\
        &0 < a * d - b * c /\
        &0 < ring_matrix_det integer_ring m /\
        r IN group_carrier modular_group /\
        h IN group_carrier modular_group /\
        ring_matrix_mul integer_ring (ring_mat2 a b c d) r =
        ring_matrix_mul integer_ring h m
        ==> (\z. (f1 z *
                  cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2 z) *
                  Cx(Im z zpow k)) / Cx(Im z pow 2))
            absolutely_integrable_on
            IMAGE (fractional_linear (ring_mat2 a b c d))
                  (IMAGE (fractional_linear r) modular_fundamental_domain) /\
            integral
             (IMAGE (fractional_linear (ring_mat2 a b c d))
                    (IMAGE (fractional_linear r) modular_fundamental_domain))
             (\z. (f1 z *
                   cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2 z) *
                   Cx(Im z zpow k)) / Cx(Im z pow 2)) =
            petersson_product k (modular_slash k m f1) f2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[petersson_product] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (r:int^2^2) = &1`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`ring_mat2 a b c d:int^2^2`; `r:int^2^2`; `modular_fundamental_domain`]
   IMAGE_FRACTIONAL_LINEAR_MUL) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_IMAGE THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
              MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2] THEN
    ASM_INT_ARITH_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_SLASH_MUL_CNJ_ADJUGATE_COSET THEN
    EXISTS_TAC `h:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CUSP_FORMS]) THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
    MP_TAC(SPECL
     [`k:int`; `f1:complex->complex`; `f2:complex->complex`;
      `m:int^2^2`; `ring_matrix_1 integer_ring:int^2^2`]
     ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_ID; INTEGER_MATRIX_1_MAT2;
                    INTEGER_MATRIX_DET_MAT2] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONV_TAC INT_REDUCE_CONV]);;

let PETERSSON_PRODUCT_SLASH_RIGHT = prove
 (`!k f1 f2 g m r h.
        f1 IN cusp_forms k (group_carrier modular_group) /\
        f2 IN cusp_forms k (group_carrier modular_group) /\
        &0 < ring_matrix_det integer_ring g /\
        &0 < ring_matrix_det integer_ring m /\
        r IN group_carrier modular_group /\
        h IN group_carrier modular_group /\
        ring_matrix_mul integer_ring g r = ring_matrix_mul integer_ring h m
        ==> (\z. (f1 z * cnj(modular_slash k g f2 z) * Cx(Im z zpow k)) /
                 Cx(Im z pow 2))
            absolutely_integrable_on
            IMAGE (fractional_linear r) modular_fundamental_domain /\
            integral (IMAGE (fractional_linear r) modular_fundamental_domain)
                     (\z. (f1 z * cnj(modular_slash k g f2 z) *
                           Cx(Im z zpow k)) / Cx(Im z pow 2)) =
            petersson_product k f1 (modular_slash k m f2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[petersson_product] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_PETERSSON_INTEGRAND_IMAGE THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
              MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `r IN group_carrier modular_group` THEN
    SIMP_TAC[IN_MODULAR_GROUP] THEN DISCH_TAC THEN CONV_TAC INT_REDUCE_CONV;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULAR_SLASH_MUL_CNJ_COSET THEN
    EXISTS_TAC `h:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_CUSP_FORMS]) THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE; SUBSET];
    MP_TAC(SPECL
     [`k:int`; `f1:complex->complex`; `f2:complex->complex`;
      `ring_matrix_1 integer_ring:int^2^2`; `m:int^2^2`]
     ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_ID; INTEGER_MATRIX_1_MAT2;
                    INTEGER_MATRIX_DET_MAT2] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONV_TAC INT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The double coset of an integer matrix g of determinant n > 0. The h in    *)
(* the modular group with g h = h' g for some h' in the modular group form   *)
(* a set closed under multiplication by -1, and its cosets correspond to     *)
(* the m in hecke_matrices n with g h = h' m for some h and h' in the        *)
(* modular group: if r m is such an h for each such m, then every element    *)
(* of the modular group is h (r m) with h in the set, for a unique m. So     *)
(* the images of the fundamental domain under the r m form a tiling.         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_HECKE_MATRICES = prove
 (`!n g r.
        ~(n = 0) /\ ring_matrix_det integer_ring g = &n /\
        (!m. m IN hecke_matrices n /\
             (?h h'. h IN group_carrier modular_group /\
                     h' IN group_carrier modular_group /\
                     ring_matrix_mul integer_ring g h =
                     ring_matrix_mul integer_ring h' m)
             ==> r m IN group_carrier modular_group /\
                 ?h'. h' IN group_carrier modular_group /\
                      ring_matrix_mul integer_ring g (r m) =
                      ring_matrix_mul integer_ring h' m)
        ==> modular_tiling 2
              {h | h IN group_carrier modular_group /\
                   ?h'. h' IN group_carrier modular_group /\
                        ring_matrix_mul integer_ring g h =
                        ring_matrix_mul integer_ring h' g}
              {m | m IN hecke_matrices n /\
                   ?h h'. h IN group_carrier modular_group /\
                          h' IN group_carrier modular_group /\
                          ring_matrix_mul integer_ring g h =
                          ring_matrix_mul integer_ring h' m}
              (\m. IMAGE (fractional_linear (r m))
                         modular_fundamental_domain)`,
  let lemma1 = prove
   (`!g h h':int^2^2.
          h IN group_carrier modular_group /\
          h' IN group_carrier modular_group /\
          ring_matrix_mul integer_ring g h = ring_matrix_mul integer_ring h' g
          ==> ?h''. h'' IN group_carrier modular_group /\
                    ring_matrix_mul integer_ring g
                     (group_mul modular_group
                       (ring_mat2 (-- &1) (&0) (&0) (-- &1)) h) =
                    ring_matrix_mul integer_ring h'' g`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; MODULAR_GROUP;
                INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`; `p:int`; `q:int`; `r:int`; `s:int`;
      `p':int`; `q':int`; `r':int`; `s':int`] THEN
    STRIP_TAC THEN
    EXISTS_TAC `ring_mat2 (--p') (--q') (--r') (--s'):int^2^2` THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING)
  and lemma2 = prove
   (`!g k h1 m r h2:int^2^2.
          k IN group_carrier modular_group /\
          h1 IN group_carrier modular_group /\
          r IN group_carrier modular_group /\
          h2 IN group_carrier modular_group /\
          ring_matrix_mul integer_ring g k =
          ring_matrix_mul integer_ring h1 m /\
          ring_matrix_mul integer_ring g r = ring_matrix_mul integer_ring h2 m
          ==> ?h h'. h IN group_carrier modular_group /\
                     h' IN group_carrier modular_group /\
                     ring_matrix_mul integer_ring g h =
                     ring_matrix_mul integer_ring h' g /\
                     k = group_mul modular_group h r`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2; MODULAR_GROUP;
                INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`;
      `k11:int`; `k12:int`; `k21:int`; `k22:int`;
      `p:int`; `q:int`; `r:int`; `s:int`;
      `x:int`; `y:int`; `z:int`; `w:int`;
      `r11:int`; `r12:int`; `r21:int`; `r22:int`;
      `p':int`; `q':int`; `r':int`; `s':int`] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `ring_matrix_mul integer_ring (ring_mat2 k11 k12 k21 k22)
                                   (ring_mat2 r22 (--r12) (--r21) r11)` THEN
    EXISTS_TAC
     `ring_matrix_mul integer_ring (ring_mat2 p q r s)
                                   (ring_mat2 s' (--q') (--r') p')` THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; MODULAR_GROUP;
                INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING)
  and lemma3 = prove
   (`!(g:int^2^2) (h:int^2^2) (h':int^2^2) (r:int^2^2) (r':int^2^2)
      (k:int^2^2) (k':int^2^2) (k1:int^2^2) (k2:int^2^2) (m:int^2^2)
      (m':int^2^2).
          group_mul modular_group h r = group_mul modular_group h' r' /\
          ring_matrix_mul integer_ring g h =
          ring_matrix_mul integer_ring k g /\
          ring_matrix_mul integer_ring g h' =
          ring_matrix_mul integer_ring k' g /\
          ring_matrix_mul integer_ring g r =
          ring_matrix_mul integer_ring k1 m /\
          ring_matrix_mul integer_ring g r' =
          ring_matrix_mul integer_ring k2 m'
          ==> ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring k k1) m =
              ring_matrix_mul integer_ring
                (ring_matrix_mul integer_ring k' k2) m'`,
    REWRITE_TAC[FORALL_RING_MAT2; MODULAR_GROUP; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ] THEN
    REPEAT GEN_TAC THEN CONV_TAC INT_RING) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_TILING_COSETS THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    X_GEN_TAC `h:int^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; MODULAR_GROUP_NEG_1] THEN
    MATCH_MP_TAC lemma1 THEN ASM_MESON_TAC[];
    MATCH_MP_TAC FINITE_RESTRICT THEN ASM_SIMP_TAC[FINITE_HECKE_MATRICES];
    ASM_SIMP_TAC[];
    X_GEN_TAC `k:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`n:num`; `ring_matrix_mul integer_ring (g:int^2^2) (k:int^2^2)`]
     HECKE_MATRICES_EXISTS) THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN ANTS_TAC THENL
     [UNDISCH_TAC `k IN group_carrier modular_group` THEN
      SIMP_TAC[IN_MODULAR_GROUP; INT_MUL_RID];
      ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`h1:int^2^2`; `m:int^2^2`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:int^2^2`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h2:int^2^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL
     [`g:int^2^2`; `k:int^2^2`; `h1:int^2^2`; `m:int^2^2`;
      `(r:int^2^2->int^2^2) m`; `h2:int^2^2`] lemma2) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:int^2^2`; `h':int^2^2`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`h:int^2^2`; `m:int^2^2`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC
     [`h:int^2^2`; `h':int^2^2`; `m:int^2^2`; `m':int^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k:int^2^2` STRIP_ASSUME_TAC o CONJUNCT2)
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `k':int^2^2` STRIP_ASSUME_TAC o CONJUNCT2)
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `m':int^2^2` o check (is_forall o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:int^2^2` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k1:int^2^2` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `k2:int^2^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL
     [`n:num`; `ring_matrix_mul integer_ring (k:int^2^2) (k1:int^2^2)`;
      `ring_matrix_mul integer_ring (k':int^2^2) (k2:int^2^2)`;
      `m:int^2^2`; `m':int^2^2`] HECKE_MATRICES_UNIQUE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN ASM_SIMP_TAC[GROUP_MUL];
      REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN ASM_SIMP_TAC[GROUP_MUL];
      MATCH_MP_TAC lemma3 THEN
      MAP_EVERY EXISTS_TAC
       [`g:int^2^2`; `h:int^2^2`; `h':int^2^2`; `(r:int^2^2->int^2^2) m`;
        `(r:int^2^2->int^2^2) m'`] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The adjoint of a double coset: the sum of the Petersson products of       *)
(* f1 | m with f2 over the m of hecke_matrices n in the double coset of a    *)
(* matrix g of determinant n is the sum of the products of f1 with f2 | m    *)
(* over the m in the double coset of the adjugate g' of g. Both are sums     *)
(* of integrals of f1 cnj(f2 | g') y^k over tilings of multiplicity 2 for    *)
(* the stabilizer of the class of g' under the modular group: the image      *)
(* under g of the tiling for the stabilizer of the class of g, and the       *)
(* tiling that belongs to g' itself.                                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_DOUBLE_COSET_ADJOINT = prove
 (`!n k f1 f2 a b c d.
        ~(n = 0) /\
        f1 IN cusp_forms k (group_carrier modular_group) /\
        f2 IN cusp_forms k (group_carrier modular_group) /\
        a * d - b * c = &n
        ==> vsum {m | m IN hecke_matrices n /\
                      ?h h'. h IN group_carrier modular_group /\
                             h' IN group_carrier modular_group /\
                             ring_matrix_mul integer_ring
                               (ring_mat2 a b c d) h =
                             ring_matrix_mul integer_ring h' m}
                 (\m. petersson_product k (modular_slash k m f1) f2) =
            vsum {m | m IN hecke_matrices n /\
                      ?h h'. h IN group_carrier modular_group /\
                             h' IN group_carrier modular_group /\
                             ring_matrix_mul integer_ring
                               (ring_mat2 d (--b) (--c) a) h =
                             ring_matrix_mul integer_ring h' m}
                 (\m. petersson_product k f1 (modular_slash k m f2))`,
  let lemma1 = prove
   (`!n (g:int^2^2).
          ?r. !m. m IN hecke_matrices n /\
                  (?h h'. h IN group_carrier modular_group /\
                          h' IN group_carrier modular_group /\
                          ring_matrix_mul integer_ring g h =
                          ring_matrix_mul integer_ring h' m)
                  ==> r m IN group_carrier modular_group /\
                      ?h'. h' IN group_carrier modular_group /\
                           ring_matrix_mul integer_ring g (r m) =
                           ring_matrix_mul integer_ring h' m`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN MESON_TAC[])
  and lemma2 = prove
   (`!g h h':int^2^2.
          h IN group_carrier modular_group /\
          h' IN group_carrier modular_group /\
          ring_matrix_mul integer_ring g h = ring_matrix_mul integer_ring h' g
          ==> ?h''. h'' IN group_carrier modular_group /\
                    ring_matrix_mul integer_ring g
                      (group_inv modular_group h) =
                    ring_matrix_mul integer_ring h'' g`,
    REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
    MAP_EVERY X_GEN_TAC
     [`a:int`; `b:int`; `c:int`; `d:int`; `p:int`; `q:int`; `r:int`; `s:int`;
      `p':int`; `q':int`; `r':int`; `s':int`] THEN
    SIMP_TAC[MODULAR_GROUP] THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_mat2 s' (--q') (--r') p':int^2^2` THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING)
  and lemma3 = prove
   (`!a b c d (h:int^2^2) (h':int^2^2).
          ~(a * d - b * c = &0) /\
          ring_matrix_mul integer_ring (ring_mat2 a b c d) h =
          ring_matrix_mul integer_ring h' (ring_mat2 a b c d)
          ==> ring_matrix_mul integer_ring (ring_mat2 d (--b) (--c) a) h' =
              ring_matrix_mul integer_ring h (ring_mat2 d (--b) (--c) a)`,
    REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    REPEAT GEN_TAC THEN CONV_TAC INT_RING) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < a * d - b * c /\ ~(a * d - b * c:int = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_CHOOSE_TAC `r:int^2^2->int^2^2`
   (SPECL [`n:num`; `ring_mat2 a b c d:int^2^2`] lemma1) THEN
  X_CHOOSE_TAC `r':int^2^2->int^2^2`
   (SPECL [`n:num`; `ring_mat2 d (--b) (--c) a:int^2^2`] lemma1) THEN
  MP_TAC(SPECL
   [`n:num`; `ring_mat2 a b c d:int^2^2`; `r:int^2^2->int^2^2`]
   MODULAR_TILING_HECKE_MATRICES) THEN
  MP_TAC(SPECL
   [`n:num`; `ring_mat2 d (--b) (--c) a:int^2^2`; `r':int^2^2->int^2^2`]
   MODULAR_TILING_HECKE_MATRICES) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &n` THEN INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `G = {h | h IN group_carrier modular_group /\
             ?h'. h' IN group_carrier modular_group /\
                  ring_matrix_mul integer_ring (ring_mat2 a b c d) h =
                  ring_matrix_mul integer_ring h' (ring_mat2 a b c d)}` THEN
  ABBREV_TAC
   `G' = {h | h IN group_carrier modular_group /\
              ?h'. h' IN group_carrier modular_group /\
                   ring_matrix_mul integer_ring
                     (ring_mat2 d (--b) (--c) a) h =
                   ring_matrix_mul integer_ring h'
                     (ring_mat2 d (--b) (--c) a)}` THEN
  ABBREV_TAC
   `J = {m | m IN hecke_matrices n /\
             ?h h'. h IN group_carrier modular_group /\
                    h' IN group_carrier modular_group /\
                    ring_matrix_mul integer_ring (ring_mat2 a b c d) h =
                    ring_matrix_mul integer_ring h' m}` THEN
  ABBREV_TAC
   `J' = {m | m IN hecke_matrices n /\
              ?h h'. h IN group_carrier modular_group /\
                     h' IN group_carrier modular_group /\
                     ring_matrix_mul integer_ring
                       (ring_mat2 d (--b) (--c) a) h =
                     ring_matrix_mul integer_ring h' m}` THEN
  SUBGOAL_THEN
   `(!h. h IN G <=>
         h IN group_carrier modular_group /\
         ?h'. h' IN group_carrier modular_group /\
              ring_matrix_mul integer_ring (ring_mat2 a b c d) h =
              ring_matrix_mul integer_ring h' (ring_mat2 a b c d)) /\
    (!h. h IN G' <=>
         h IN group_carrier modular_group /\
         ?h'. h' IN group_carrier modular_group /\
              ring_matrix_mul integer_ring (ring_mat2 d (--b) (--c) a) h =
              ring_matrix_mul integer_ring h' (ring_mat2 d (--b) (--c) a))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G"; "G'"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. m IN J
         ==> (\z. (f1 z *
                   cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2 z) *
                   Cx(Im z zpow k)) / Cx(Im z pow 2))
             absolutely_integrable_on
             IMAGE (fractional_linear (ring_mat2 a b c d))
                   (IMAGE (fractional_linear (r m))
                          modular_fundamental_domain) /\
             integral
              (IMAGE (fractional_linear (ring_mat2 a b c d))
                     (IMAGE (fractional_linear (r m))
                            modular_fundamental_domain))
              (\z. (f1 z *
                    cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2 z) *
                    Cx(Im z zpow k)) / Cx(Im z pow 2)) =
             petersson_product k (modular_slash k m f1) f2) /\
    (!m. m IN J'
         ==> (\z. (f1 z *
                   cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2 z) *
                   Cx(Im z zpow k)) / Cx(Im z pow 2))
             absolutely_integrable_on
             IMAGE (fractional_linear (r' m)) modular_fundamental_domain /\
             integral
              (IMAGE (fractional_linear (r' m)) modular_fundamental_domain)
              (\z. (f1 z *
                    cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2 z) *
                    Cx(Im z zpow k)) / Cx(Im z pow 2)) =
             petersson_product k f1 (modular_slash k m f2))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["J"; "J'"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `m:int^2^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_MATRICES_DET o CONJUNCT1) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `m:int^2^2` o check
       (free_in `r:int^2^2->int^2^2` o concl));
      FIRST_X_ASSUM(MP_TAC o SPEC `m:int^2^2` o check
       (free_in `r':int^2^2->int^2^2` o concl))] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC)) THENL
     [MATCH_MP_TAC PETERSSON_PRODUCT_SLASH_LEFT;
      MATCH_MP_TAC PETERSSON_PRODUCT_SLASH_RIGHT] THEN
    EXISTS_TAC `h:int^2^2` THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_OF_NUM_LT; LT_NZ] THEN
    UNDISCH_TAC `&0 < a * d - b * c:int` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `G:int^2^2->bool`; `G':int^2^2->bool`; `J:int^2^2->bool`;
    `\m. IMAGE (fractional_linear ((r:int^2^2->int^2^2) m))
               modular_fundamental_domain`;
    `ring_mat2 a b c d:int^2^2`] MODULAR_TILING_FRACTIONAL_LINEAR_IMAGE) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET];
      ASM_SIMP_TAC[SUBSET];
      X_GEN_TAC `h:int^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `h':int^2^2` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `h:int^2^2` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      X_GEN_TAC `h:int^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPECL
       [`d:int`; `--b:int`; `--c:int`; `a:int`; `h:int^2^2`; `h':int^2^2`]
       lemma3) THEN
      ASM_REWRITE_TAC[INT_NEG_NEG] THEN ANTS_TAC THENL
       [UNDISCH_TAC `~(a * d - b * c:int = &0)` THEN INT_ARITH_TAC;
        DISCH_TAC] THEN
      EXISTS_TAC `h':int^2^2` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `h:int^2^2` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `G':int^2^2->bool`; `J:int^2^2->bool`;
    `\m. IMAGE (fractional_linear (ring_mat2 a b c d))
               (IMAGE (fractional_linear ((r:int^2^2->int^2^2) m))
                      modular_fundamental_domain)`;
    `J':int^2^2->bool`;
    `\m. IMAGE (fractional_linear ((r':int^2^2->int^2^2) m))
               modular_fundamental_domain`;
    `\z. (f1:complex->complex) z *
         cnj(modular_slash k (ring_mat2 d (--b) (--c) a) f2 z) *
         Cx(Im z zpow k)`] MODULAR_TILING_INTEGRAL) THEN
  ASM_SIMP_TAC[ARITH_EQ] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET];
      X_GEN_TAC `h:int^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC)) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN MATCH_MP_TAC lemma2 THEN
      EXISTS_TAC `h':int^2^2` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`h:int^2^2`; `z:complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `h':int^2^2` STRIP_ASSUME_TAC))
       ASSUME_TAC) THEN
      MATCH_MP_TAC MODULAR_SLASH_MUL_CNJ_COSET THEN
      EXISTS_TAC `h':int^2^2` THEN
      ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_CUSP_FORMS]) THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `&0 < a * d - b * c:int` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators are self-adjoint. The Petersson products of T_n f1    *)
(* with f2 and of f1 with T_n f2 are n^(k-1) times the sums over             *)
(* hecke_matrices n of the products with the slashed forms. The two sums     *)
(* are equal by a double counting with the weight 1 / (size of the class)    *)
(* for each matrix of hecke_matrices n, where two matrices are in the same   *)
(* class if they are in the same double coset: this is an equivalence        *)
(* relation, the adjugate reverses it, and for each class the sums are       *)
(* related by HECKE_DOUBLE_COSET_ADJOINT.                                    *)
(* ------------------------------------------------------------------------- *)

let PETERSSON_PRODUCT_HECKE_OPERATOR_LEFT = prove
 (`!n k f1 f2.
        ~(n = 0) /\
        f1 IN cusp_forms k (group_carrier modular_group) /\
        f2 IN cusp_forms k (group_carrier modular_group)
        ==> petersson_product k (hecke_operator n k f1) f2 =
            complex_zpow (Cx(&n)) (k - &1) *
            vsum (hecke_matrices n)
                 (\m. petersson_product k (modular_slash k m f1) f2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product; hecke_operator] THEN
  SUBGOAL_THEN
   `!m. m IN hecke_matrices n
        ==> (\z. modular_slash k m f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2)))
            integrable_on modular_fundamental_domain`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(SPECL
     [`k:int`; `f1:complex->complex`; `f2:complex->complex`; `m:int^2^2`;
      `ring_matrix_1 integer_ring:int^2^2`]
     ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_ID; INTEGER_MATRIX_1_MAT2;
                    INTEGER_MATRIX_DET_MAT2] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m z. modular_slash k m f1 z * cnj(f2 z) * Cx(Im z zpow (k - &2))`;
    `modular_fundamental_domain`; `hecke_matrices n`] INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`\z. vsum (hecke_matrices n)
              (\m. modular_slash k m f1 z * cnj(f2 z) *
                   Cx(Im z zpow (k - &2)))`;
    `modular_fundamental_domain`; `complex_zpow (Cx(&n)) (k - &1)`]
   INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_VSUM THEN ASM_SIMP_TAC[FINITE_HECKE_MATRICES];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_HECKE_MATRICES] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let PETERSSON_PRODUCT_HECKE_OPERATOR_RIGHT = prove
 (`!n k f1 f2.
        ~(n = 0) /\
        f1 IN cusp_forms k (group_carrier modular_group) /\
        f2 IN cusp_forms k (group_carrier modular_group)
        ==> petersson_product k f1 (hecke_operator n k f2) =
            complex_zpow (Cx(&n)) (k - &1) *
            vsum (hecke_matrices n)
                 (\m. petersson_product k f1 (modular_slash k m f2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[petersson_product; hecke_operator] THEN
  SUBGOAL_THEN
   `!m. m IN hecke_matrices n
        ==> (\z. f1 z * cnj(modular_slash k m f2 z) * Cx(Im z zpow (k - &2)))
            integrable_on modular_fundamental_domain`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MP_TAC(SPECL
     [`k:int`; `f1:complex->complex`; `f2:complex->complex`;
      `ring_matrix_1 integer_ring:int^2^2`; `m:int^2^2`]
     ABSOLUTELY_INTEGRABLE_PETERSSON_PRODUCT_SLASH) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_ID; INTEGER_MATRIX_1_MAT2;
                    INTEGER_MATRIX_DET_MAT2] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\m z. (f1:complex->complex) z * cnj(modular_slash k m f2 z) *
           Cx(Im z zpow (k - &2))`;
    `modular_fundamental_domain`; `hecke_matrices n`] INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`\z. vsum (hecke_matrices n)
              (\m. (f1:complex->complex) z * cnj(modular_slash k m f2 z) *
                   Cx(Im z zpow (k - &2)))`;
    `modular_fundamental_domain`; `complex_zpow (Cx(&n)) (k - &1)`]
   INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_VSUM THEN ASM_SIMP_TAC[FINITE_HECKE_MATRICES];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES; CNJ_VSUM; VSUM_COMPLEX_LMUL;
               VSUM_COMPLEX_RMUL; CNJ_MUL; CNJ_ZPOW; CNJ_CX] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let HECKE_OPERATOR_SELF_ADJOINT = prove
 (`!n k f g.
        ~(n = 0) /\
        f IN cusp_forms k (group_carrier modular_group) /\
        g IN cusp_forms k (group_carrier modular_group)
        ==> petersson_product k (hecke_operator n k f) g =
            petersson_product k f (hecke_operator n k g)`,
  let lemma1 = prove
   (`!(s:A->bool) R R' (w:A->real) (f:A->real^N) g.
          FINITE s /\
          (!x. x IN s
               ==> vsum {y | y IN s /\ R x y} f =
                   vsum {y | y IN s /\ R' x y} g) /\
          (!y. y IN s ==> sum {x | x IN s /\ R x y} w = &1) /\
          (!y. y IN s ==> sum {x | x IN s /\ R' x y} w = &1)
          ==> vsum s f = vsum s g`,
    let lemma = prove
     (`!(s:A->bool) R (w:A->real) (f:A->real^N).
            FINITE s /\
            (!y. y IN s ==> sum {x | x IN s /\ R x y} w = &1)
            ==> vsum s (\x. w x % vsum {y | y IN s /\ R x y} f) = vsum s f`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VSUM_LMUL; VSUM_RESTRICT_SET] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM VSUM_RESTRICT_SET; VSUM_RMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[VECTOR_MUL_LID]) in
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`s:A->bool`; `R:A->A->bool`; `w:A->real`; `f:A->real^N`] lemma) THEN
    MP_TAC(ISPECL
     [`s:A->bool`; `R':A->A->bool`; `w:A->real`; `g:A->real^N`] lemma) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[])
  and lemma2 = prove
   (`!(s:A->bool) R c.
          FINITE c /\ ~(c = {}) /\
          (!x. x IN c ==> {y | y IN s /\ R x y} = c)
          ==> sum c (\x. inv(&(CARD {y | y IN s /\ R x y}))) = &1`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `sum (c:A->bool) (\x. inv(&(CARD c)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[SUM_CONST] THEN MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]])
  and lemma3 = prove
   (`!R. (!x y. R x y <=>
                ?h h'. h IN group_carrier modular_group /\
                       h' IN group_carrier modular_group /\
                       ring_matrix_mul integer_ring x h =
                       ring_matrix_mul integer_ring h' y)
         ==> (!x:int^2^2. R x x) /\
             (!x y. R x y ==> R y x) /\
             (!x y z. R x y /\ R y z ==> R x z) /\
             (!a b c d a' b' c' d'.
                  R (ring_mat2 a b c d) (ring_mat2 a' b' c' d')
                  ==> R (ring_mat2 d' (--b') (--c') a')
                        (ring_mat2 d (--b) (--c) a))`,
    GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN
      REPEAT(EXISTS_TAC `ring_matrix_1 integer_ring:int^2^2`) THEN
      REWRITE_TAC[INTEGER_MATRIX_MUL_LID; INTEGER_MATRIX_MUL_RID;
                  GSYM MODULAR_GROUP_ID; GROUP_ID];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2;
                  IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
                  RING_MAT2_EQ] THEN
      MAP_EVERY X_GEN_TAC
       [`a:int`; `b:int`; `c:int`; `d:int`; `a':int`; `b':int`; `c':int`;
        `d':int`; `p:int`; `q:int`; `r:int`; `s:int`;
        `p':int`; `q':int`; `r':int`; `s':int`] THEN
      STRIP_TAC THEN
      EXISTS_TAC `ring_mat2 s (--q) (--r) p:int^2^2` THEN
      EXISTS_TAC `ring_mat2 s' (--q') (--r') p':int^2^2`;
      REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
      REWRITE_TAC[RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC] THEN
      MAP_EVERY X_GEN_TAC
       [`x:int^2^2`; `y:int^2^2`; `z:int^2^2`; `h:int^2^2`; `h':int^2^2`;
        `k:int^2^2`; `k':int^2^2`] THEN
      STRIP_TAC THEN
      EXISTS_TAC `ring_matrix_mul integer_ring (h:int^2^2) (k:int^2^2)` THEN
      EXISTS_TAC `ring_matrix_mul integer_ring (h':int^2^2) (k':int^2^2)` THEN
      REPEAT(POP_ASSUM MP_TAC) THEN
      MAP_EVERY (fun t -> SPEC_TAC(t,t))
       [`k':int^2^2`; `k:int^2^2`; `h':int^2^2`; `h:int^2^2`; `z:int^2^2`;
        `y:int^2^2`; `x:int^2^2`] THEN
      REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC;
      REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2;
                  IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
                  RING_MAT2_EQ] THEN
      MAP_EVERY X_GEN_TAC
       [`a:int`; `b:int`; `c:int`; `d:int`; `a':int`; `b':int`; `c':int`;
        `d':int`; `p:int`; `q:int`; `r:int`; `s:int`;
        `p':int`; `q':int`; `r':int`; `s':int`] THEN
      STRIP_TAC THEN
      EXISTS_TAC `ring_mat2 s' (--q') (--r') p':int^2^2` THEN
      EXISTS_TAC `ring_mat2 s (--q) (--r) p:int^2^2`] THEN
    REWRITE_TAC[IN_MODULAR_GROUP_MAT2; INTEGER_MATRIX_MUL_MAT2;
                RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING) in
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_HECKE_OPERATOR_LEFT;
               PETERSSON_PRODUCT_HECKE_OPERATOR_RIGHT] THEN
  AP_TERM_TAC THEN
  ABBREV_TAC
   `R = \(x:int^2^2) (y:int^2^2).
          ?h h'. h IN group_carrier modular_group /\
                 h' IN group_carrier modular_group /\
                 ring_matrix_mul integer_ring x h =
                 ring_matrix_mul integer_ring h' y` THEN
  ABBREV_TAC
   `aj = \x:int^2^2. ring_mat2 (x$2$2) (--(x$1$2)) (--(x$2$1)) (x$1$1)` THEN
  MP_TAC(SPEC `R:int^2^2->int^2^2->bool` lemma3) THEN
  ANTS_TAC THENL [EXPAND_TAC "R" THEN REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(!x:int^2^2. aj(aj x:int^2^2) = x) /\
    (!x y. R x y ==> R ((aj:int^2^2->int^2^2) y) (aj x)) /\
    (!y. y IN hecke_matrices n
         ==> ?x. x IN hecke_matrices n /\ R ((aj:int^2^2->int^2^2) y) x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "aj" THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_SIMP_TAC[RING_MAT2_COMPONENT; INT_NEG_NEG] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `ring_mat2 d (--b) (--c) a:int^2^2`]
      HECKE_MATRICES_EXISTS) THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN ANTS_TAC THENL
     [UNDISCH_TAC `a * d - b * c:int = &n` THEN INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:int^2^2`; `m:int^2^2`] THEN STRIP_TAC THEN
    EXISTS_TAC `m:int^2^2` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_matrix_1 integer_ring:int^2^2`; `h:int^2^2`] THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_RID; GSYM MODULAR_GROUP_ID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN hecke_matrices n
        ==> vsum {y | y IN hecke_matrices n /\ R x y}
                 (\m. petersson_product k (modular_slash k m f) g) =
            vsum {y | y IN hecke_matrices n /\
                      R ((aj:int^2^2->int^2^2) x) y}
                 (\m. petersson_product k f (modular_slash k m g))`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN EXPAND_TAC "aj" THEN
    REWRITE_TAC[FORALL_RING_MAT2] THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HECKE_MATRICES_DET) THEN
    REWRITE_TAC[INTEGER_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
    MATCH_MP_TAC HECKE_DOUBLE_COSET_ADJOINT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma1 THEN
  MAP_EVERY EXISTS_TAC
   [`R:int^2^2->int^2^2->bool`;
    `\x y. (R:int^2^2->int^2^2->bool) ((aj:int^2^2->int^2^2) x) y`;
    `\x. inv(&(CARD {y | y IN hecke_matrices n /\
                         (R:int^2^2->int^2^2->bool) x y}))`] THEN
  ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN
  CONJ_TAC THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC lemma2 THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_HECKE_MATRICES] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  (CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
  X_GEN_TAC `x:int^2^2` THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:int^2^2` THEN
  ASM_CASES_TAC `z IN hecke_matrices n` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Consequences: the eigenvalues of the Hecke operators on cusp forms are    *)
(* real, eigenfunctions with different eigenvalues are orthogonal, the       *)
(* q-coefficients of a normalized eigenform of all the Hecke operators are   *)
(* real, and two different normalized eigenforms are orthogonal.             *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_EIGENVALUE_REAL = prove
 (`!n k f lam.
        ~(n = 0) /\
        f IN cusp_forms k (group_carrier modular_group) /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> hecke_operator n k f z = lam * f z)
        ==> real lam`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CNJ] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `f:complex->complex`; `f:complex->complex`]
   HECKE_OPERATOR_SELF_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `petersson_product k (hecke_operator n k f) f =
    petersson_product k (\z. lam * f z) f /\
    petersson_product k f (hecke_operator n k f) =
    petersson_product k f (\z. lam * f z)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_LMUL; PETERSSON_PRODUCT_RMUL] THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`] PETERSSON_PRODUCT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

let HECKE_OPERATOR_EIGENFUNCTIONS_ORTHOGONAL = prove
 (`!n k f g lam mu.
        ~(n = 0) /\
        f IN cusp_forms k (group_carrier modular_group) /\
        g IN cusp_forms k (group_carrier modular_group) /\
        (!z. z IN upper_halfplane ==> hecke_operator n k f z = lam * f z) /\
        (!z. z IN upper_halfplane ==> hecke_operator n k g z = mu * g z) /\
        ~(lam = mu)
        ==> petersson_product k f g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!z. z IN upper_halfplane ==> (g:complex->complex) z = Cx(&0)`
  THENL
   [MP_TAC(ISPECL
     [`k:int`; `f:complex->complex`; `f:complex->complex`;
      `\z:complex. Cx(&0)`; `g:complex->complex`] PETERSSON_PRODUCT_EQ) THEN
    ASM_SIMP_TAC[PETERSSON_PRODUCT_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `cnj mu = mu` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_CNJ] THEN
    MATCH_MP_TAC HECKE_OPERATOR_EIGENVALUE_REAL THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `k:int`; `g:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n:num`; `k:int`; `f:complex->complex`; `g:complex->complex`]
   HECKE_OPERATOR_SELF_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `petersson_product k (hecke_operator n k f) g =
    petersson_product k (\z. lam * f z) g /\
    petersson_product k f (hecke_operator n k g) =
    petersson_product k f (\z. mu * g z)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PETERSSON_PRODUCT_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PETERSSON_PRODUCT_LMUL; PETERSSON_PRODUCT_RMUL;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  UNDISCH_TAC `~(lam:complex = mu)` THEN CONV_TAC COMPLEX_FIELD);;

let HECKE_EIGENFORM_QCOEFFICIENT_REAL = prove
 (`!k f lam.
        f IN cusp_forms k (group_carrier modular_group) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n k f z = lam n * f z)
        ==> !n. real(qcoefficient (&1) f n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
  ASM_CASES_TAC `n = 0` THENL
   [MP_TAC(SPECL
     [`k:int`; `group_carrier modular_group`; `f:complex->complex`]
     CUSP_FORMS_QCOEFFICIENT_0) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; REAL_CX];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `lam:num->complex`]
    HECKE_EIGENFORM_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HECKE_OPERATOR_EIGENVALUE_REAL THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `k:int`; `f:complex->complex`] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL
   [`k:int`; `group_carrier modular_group`; `f:complex->complex`]
   MODULAR_FORMS_EQ_0) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `1`) THEN ASM_REWRITE_TAC[CX_INJ] THEN
  REAL_ARITH_TAC);;

let HECKE_EIGENFORMS_DISTINCT_ORTHOGONAL = prove
 (`!k f g lam mu.
        f IN cusp_forms k (group_carrier modular_group) /\
        g IN cusp_forms k (group_carrier modular_group) /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        qcoefficient (&1) g 1 = Cx(&1) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n k f z = lam n * f z) /\
        (!n z. ~(n = 0) /\ z IN upper_halfplane
               ==> hecke_operator n k g z = mu n * g z) /\
        ~(!z. z IN upper_halfplane ==> f z = g z)
        ==> petersson_product k f g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?n. ~(n = 0) /\ ~((lam:num->complex) n = mu n)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HECKE_OPERATOR_EIGENFUNCTIONS_ORTHOGONAL THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `(lam:num->complex) n`; `(mu:num->complex) n`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = g z)` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MATCH_MP_TAC MODULAR_FORMS_EQ_QCOEFFICIENT THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `group_carrier modular_group`] THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; MODULAR_GROUP_GENERATORS] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_MESON_TAC[CUSP_FORMS_QCOEFFICIENT_0; MODULAR_GROUP_GENERATORS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:int`; `f:complex->complex`; `lam:num->complex`]
    HECKE_EIGENFORM_QCOEFFICIENT) THEN
  MP_TAC(SPECL [`k:int`; `g:complex->complex`; `mu:num->complex`]
    HECKE_EIGENFORM_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* More on tilings. A set r of representatives of the cosets G x of a        *)
(* subgroup G gives a tiling of multiplicity 2 by the translates of the      *)
(* fundamental domain. For tilings of different multiplicities m and m' for  *)
(* the same set G, m' times the sum of the integrals over the tiles of the   *)
(* first is m times the sum for the second. (Take m' copies of the first     *)
(* tiling and m copies of the second; these have the same multiplicity, and  *)
(* MODULAR_TILING_INTEGRAL_GEN applies.)                                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TILING_REPRESENTATIVES = prove
 (`!G r. G subgroup_of modular_group /\
         FINITE r /\ r SUBSET group_carrier modular_group /\
         (!g. g IN group_carrier modular_group
              ==> ?!x. x IN r /\ g IN right_coset modular_group G x)
         ==> modular_tiling 2 G r
               (\x. IMAGE (fractional_linear x) modular_fundamental_domain)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `r:int^2^2->bool`; `\x:int^2^2. x`]
   MODULAR_TILING_COSETS_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:int^2^2`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC
     [`g:int^2^2`; `g':int^2^2`; `x:int^2^2`; `x':int^2^2`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul modular_group g x`) THEN
    ANTS_TAC THENL [MATCH_MP_TAC GROUP_MUL THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `g:int^2^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `g':int^2^2` THEN ASM_REWRITE_TAC[]]]);;

let MODULAR_TILING_INTEGRAL_MULTIPLICITY_GEN = prove
 (`!m m' G (J:A->bool) D (J':B->bool) D' (h:complex->real^N).
        G SUBSET group_carrier modular_group /\
        (!g. g IN G ==> group_inv modular_group g IN G) /\
        ~(m = 0) /\ ~(m' = 0) /\
        modular_tiling m G J D /\ modular_tiling m' G J' D' /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> h(fractional_linear g z) = h z) /\
        (!j. j IN J
             ==> (\z. inv(Im z pow 2) % h z) absolutely_integrable_on D j) /\
        (!j. j IN J'
             ==> (\z. inv(Im z pow 2) % h z) absolutely_integrable_on D' j)
        ==> &m' % vsum J (\j. integral (D j) (\z. inv(Im z pow 2) % h z)) =
            &m % vsum J' (\j. integral (D' j) (\z. inv(Im z pow 2) % h z))`,
  let lemma1 = prove
   (`!n (J:C->bool) c.
          FINITE J
          ==> nsum ((1..n) CROSS J) (\p. c(SND p)) = n * nsum J c`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`1..n`; `\i:num. (J:C->bool)`; `\(i:num) (j:C). (c:C->num) j`]
     NSUM_NSUM_PRODUCT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; GSYM CROSS; ETA_AX; NSUM_CONST_NUMSEG;
                    ADD_SUB] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM])
  and lemma2 = prove
   (`!n (J:C->bool) (q:C->real^N).
          FINITE J
          ==> vsum ((1..n) CROSS J) (\p. q(SND p)) = &n % vsum J q`,
    SIMP_TAC[VSUM_CROSS; FINITE_NUMSEG; ETA_AX; VSUM_CONST_NUMSEG;
             ADD_SUB]) in
  let lemma3 = prove
   (`!m n G (J:C->bool) D.
          modular_tiling m G J D
          ==> modular_tiling (n * m) G ((1..n) CROSS J) (\p. D(SND p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[modular_tiling] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FORALL_IN_CROSS] THEN
    EXISTS_TAC `t:complex->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`n:num`; `J:C->bool`;
      `\j. CARD {g | g IN G /\
                     z IN IMAGE (fractional_linear g)
                                ((D:C->complex->bool) j)}`] lemma1) THEN
    ASM_SIMP_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(J:A->bool) /\ FINITE(J':B->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `modular_tiling m G (J:A->bool) D`) THEN
    MP_TAC(ASSUME `modular_tiling m' G (J':B->bool) D'`) THEN
    REWRITE_TAC[modular_tiling] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m' * m:num`; `G:int^2^2->bool`; `(1..m') CROSS (J:A->bool)`;
    `\p:num#A. (D:A->complex->bool)(SND p)`;
    `(1..m) CROSS (J':B->bool)`;
    `\p:num#B. (D':B->complex->bool)(SND p)`; `h:complex->real^N`]
   MODULAR_TILING_INTEGRAL_GEN) THEN
  ASM_SIMP_TAC[lemma3; MULT_EQ_0; FORALL_IN_CROSS] THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
     [MULT_SYM] THEN
    ASM_SIMP_TAC[lemma3];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m':num`; `J:A->bool`;
    `\j. integral ((D:A->complex->bool) j)
                  (\z. inv(Im z pow 2) % (h:complex->real^N) z)`]
   lemma2) THEN
  MP_TAC(ISPECL
   [`m:num`; `J':B->bool`;
    `\j. integral ((D':B->complex->bool) j)
                  (\z. inv(Im z pow 2) % (h:complex->real^N) z)`]
   lemma2) THEN
  ASM_SIMP_TAC[]);;

let MODULAR_TILING_INTEGRAL_MULTIPLICITY = prove
 (`!m m' G (J:A->bool) D (J':B->bool) D' h.
        G SUBSET group_carrier modular_group /\
        (!g. g IN G ==> group_inv modular_group g IN G) /\
        ~(m = 0) /\ ~(m' = 0) /\
        modular_tiling m G J D /\ modular_tiling m' G J' D' /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> h(fractional_linear g z) = h z) /\
        (!j. j IN J
             ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on D j) /\
        (!j. j IN J'
             ==> (\z. h z / Cx(Im z pow 2)) absolutely_integrable_on D' j)
        ==> Cx(&m') * vsum J (\j. integral (D j) (\z. h z / Cx(Im z pow 2))) =
            Cx(&m) * vsum J' (\j. integral (D' j) (\z. h z / Cx(Im z pow 2)))`,
  let lemma = prove
   (`!w y. w / Cx(y pow 2) = inv(y pow 2) % w`,
    REWRITE_TAC[COMPLEX_CMUL; CX_INV; complex_div] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM) in
  REWRITE_TAC[lemma; GSYM COMPLEX_CMUL] THEN
  MATCH_ACCEPT_TAC MODULAR_TILING_INTEGRAL_MULTIPLICITY_GEN);;
