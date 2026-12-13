(* ========================================================================= *)
(* Matching at the place C over R for GL2: the adelic form for a field k     *)
(* with one infinite place, which is real, and a field l of degree 2 over    *)
(* it without real place (Langlands-Tunnell).                                *)
(*                                                                           *)
(* The main statements of this file:                                         *)
(*   CR_ARCH_INCL_REAL, CR_ARCH_INCL_COMPLEX   GL2(R) and GL2(C) are GL2 of  *)
(*     the infinite adeles of k and of l, as topological groups, through     *)
(*     arch_inf_gl_incl_at and the evaluation at infinite_place_embedding;   *)
(*   CR_ARCH_TEST_FACTOR_COMPLEX, .._COMPLEX_INV, CR_ARCH_TEST_FACTOR_REAL   *)
(*     archimedean test factors correspond to smooth compactly supported     *)
(*     functions on GL2(C) and GL2(R) (and arch_bi_invariant to U(2));       *)
(*   CR_ARCH_BASE_CHANGE   for the maps cbd_real_arch_bc k l v w kap m and   *)
(*     some kap > 0: linearity, test factors, K-types (weight 0 for m = 0,   *)
(*     weight -1 for m = 1), are_matching_arch for the sum, the left Casimir *)
(*     operators (all shifts), convolution;                                  *)
(*   CR_ARCH_MATCH_C_OVER_R   the main statement.                            *)
(*                                                                           *)
(* Route. (E1) With one infinite place the complex embeddings are {e0},      *)
(* resp. {e1, cnj o e1}; the infinite adele ring is the real, resp. the      *)
(* complex field as a topological ring, and GL2 follows (ring_matrix_map).   *)
(* (E2) are_matching_on is carried along bicontinuous ring isomorphisms      *)
(* compatible with the maps j and s (CR_ADELIC_ARE_MATCHING_ON_TRANSPORT):   *)
(* twisted norms, regular semisimple elements, centralizers, Haar measures   *)
(* on subgroups, twisted orbital integrals and coupled measures are          *)
(* transported; the Haar measures of GL2(R) and GL2(C) are the pushforwards  *)
(* of arch_haar_gl2 and kap is cbd_real_kappa of them. (E3) A test factor    *)
(* is a member of a family of continuous functions closed under directional  *)
(* derivatives: in the coordinates real^4, real^8 this is smoothness (with   *)
(* a C^1 criterion: continuous partials give Frechet differentiability).     *)
(* (E4) A function of so2_bi_weight n is bi-finite of the type "weight -n".  *)
(* (E5) The left Casimir operators: an anti-involution that fixes the        *)
(* functions (transposition at the complex place; g |-> diag(1,-1) g^T       *)
(* diag(1,-1) at the real place) turns left derivatives into right ones,     *)
(* and the right derivatives satisfy [E,F] = H; convolutions are transported *)
(* with the integrals. The local theorems enter through cbd_real_abel.ml,    *)
(* cbd_real_twisted.ml, cbd_real_orbell.ml, cbd_real_iwasawa.ml,             *)
(* cbd_real_matching.ml and cbd_real_conv.ml.                                *)
(*                                                                           *)
(* General lemmas (in the first section of the file): the C^1 criterion      *)
(* CR_ADELIC_HAS_DERIVATIVE_CONTINUOUS_PARTIALS (continuous partial          *)
(* derivatives on an open set give the derivative),                          *)
(* CR_ADELIC_HAS_VECTOR_DERIVATIVE_LINE, CR_ADELIC_OPEN_LINE,                *)
(* CR_ADELIC_FRECHET_DERIVATIVE_ADD;                                         *)
(* CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL, .._REFLECT,                 *)
(* CR_ADELIC_DIFFERENTIABLE_COMPLEX_LMUL;                                    *)
(* CR_ADELIC_GROUP_CENTRALIZER_ISOMORPHIC_IMAGE.                             *)
(* Further general lemmas about notions of FLT are in the later              *)
(* sections: CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP, the transport        *)
(* lemmas of E2 (twistedorbital.ml, archadelic.ml), the lemmas on            *)
(* complex_function_span and on the derivative "at 0, or 0".                 *)
(*                                                                           *)
(* Names: the main statements and the lemmas on the infinite adeles          *)
(* begin with CR_ARCH_, all other names of this file with CR_ADELIC_.        *)
(*                                                                           *)
(* Loading: cbd_real_defs.ml (the common block of the files on the place C   *)
(* over R, archpwone.ml last), three further files of the tree, then these   *)
(* files; cbd_real_matching.ml comes last because it loads the chain of      *)
(* twistedsum.ml. The loads run with type_invention_error off; the value on  *)
(* entry is put back before the text of this file.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 120 of 125 theorems of this file are kept.    *)

let cbd_real_adelic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;
type_invention_error := false;;
needs "FLT/convantiinvol.ml";;
type_invention_error := false;;
needs "FLT/adele_haarinf.ml";;
type_invention_error := false;;
needs "FLT/funspanbasis.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_iwasawa.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_twisted.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_abel.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_orbell.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_conv.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_matching.ml";;
type_invention_error := cbd_real_adelic_saved_tie;;

let cbd_real_adelic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* The image of the centralizer of an element under an isomorphism of *)
(* groups. *)
let CR_ADELIC_GROUP_CENTRALIZER_ISOMORPHIC_IMAGE = prove
 (`!(G:A group) (H:B group) (f:A->B) (g:B->A) (c:A).
     group_isomorphisms (G,H) (f,g) /\ c IN group_carrier G
     ==> IMAGE f (group_centralizer G {c}) = group_centralizer H {f c}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  SUBGOAL_THEN `(f:A->B) c IN group_carrier H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_CENTRALIZER; SING_SUBSET; IN_SING;
               FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `f:A->B`)))) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `g:B->A`)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `(g:B->A) y` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function on an open set whose partial derivatives exist and are         *)
(* continuous is differentiable.                                             *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_HAS_DERIVATIVE_CONTINUOUS_PARTIALS = prove
 (`!(f:real^M->real^N) (g:num->real^M->real^N) s.
     open s /\
     (!i x. 1 <= i /\ i <= dimindex(:M) /\ x IN s
            ==> ((\t. f(x + drop t % basis i)) has_vector_derivative g i x)
                (at (vec 0))) /\
     (!i. 1 <= i /\ i <= dimindex(:M) ==> (g i) continuous_on s)
     ==> !x. x IN s
             ==> (f has_derivative
                  (\h. vsum (1..dimindex(:M)) (\i. h$i % g i x))) (at x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LINEAR_COMPOSE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\h:real^M. h`; `(g:num->real^M->real^N) a x`; `a:num`]
      LINEAR_VMUL_COMPONENT) THEN
    ASM_REWRITE_TAC[LINEAR_ID];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `N = dimindex(:M)` THEN
  SUBGOAL_THEN `1 <= N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[DIMINDEX_GE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e / &N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* a ball on which all partials are close to their values at x *)
  SUBGOAL_THEN
   `!n. n <= N
        ==> ?d. &0 < d /\ ball(x:real^M,d) SUBSET s /\
                !i y. 1 <= i /\ i <= n /\ y IN ball(x,d)
                      ==> norm((g:num->real^M->real^N) i y - g i x) <=
                          e / &N`
  (MP_TAC o SPEC `N:num`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `open(s:real^M->bool)` THEN
      REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
      DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(g:num->real^M->real^N) (SUC n) continuous (at x)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`(g:num->real^M->real^N) (SUC n)`; `s:real^M->bool`]
          CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
        ANTS_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[continuous_at] THEN
      DISCH_THEN(MP_TAC o SPEC `e / &N`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ball(x:real^M,d1)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_BALL THEN REAL_ARITH_TAC;
        REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN REPEAT STRIP_TAC THEN
        ASM_CASES_TAC `i = SUC n` THENL
         [ASM_REWRITE_TAC[GSYM dist] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[DIST_SYM];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL] THEN
          ASM_ARITH_TAC]]];
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  ABBREV_TAC `h:real^M = y - x` THEN
  ABBREV_TAC
   `p = \j. (x:real^M) + vsum(1..j) (\i. (h:real^M)$i % basis i)` THEN
  (* the components of the partial sums *)
  SUBGOAL_THEN
   `!j k. 1 <= k /\ k <= N
          ==> (vsum(1..j) (\i. (h:real^M)$i % basis i):real^M)$k =
              if k <= j then h$k else &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[VSUM_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SUBGOAL_THEN
     `!i. (h:real^M)$i * (basis i:real^M)$k = if i = k then h$k else &0`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`i:num`; `k:num`]
        (INST_TYPE [`:M`,`:N`] BASIS_COMPONENT)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_CASES_TAC `i:num = k` THENL
       [ASM_REWRITE_TAC[REAL_MUL_RID];
        SUBGOAL_THEN `~(k:num = i)` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ASM_REWRITE_TAC[REAL_MUL_RZERO]]];
      REWRITE_TAC[SUM_DELTA; IN_NUMSEG] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j t. j < N /\ abs t <= abs((h:real^M)$(SUC j))
          ==> (p:num->real^M) j + t % basis(SUC j) IN ball(x,d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "p" THEN REWRITE_TAC[IN_BALL; dist] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `norm(h:real^M)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[VECTOR_ARITH `x - ((x + a) + b):real^N = --(a + b)`;
                NORM_NEG] THEN
    MATCH_MP_TAC NORM_LE_COMPONENTWISE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    MP_TAC(ISPECL [`SUC j`; `k:num`]
      (INST_TYPE [`:M`,`:N`] BASIS_COMPONENT)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `k = SUC j` THENL
     [ASM_REWRITE_TAC[ARITH_RULE `~(SUC j <= j)`; REAL_ADD_LID; REAL_MUL_RID];
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN COND_CASES_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:num->real^M) 0 = x /\ p N = y /\
    !j. p(SUC j) = p j + (h:real^M)$(SUC j) % basis(SUC j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC j`; ARITH_EQ] THEN
    EXPAND_TAC "N" THEN REWRITE_TAC[BASIS_EXPANSION] THEN EXPAND_TAC "h" THEN
    REPEAT CONJ_TAC THEN TRY GEN_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  (* one coordinate at a time *)
  SUBGOAL_THEN
   `!j. j < N
        ==> norm((f:real^M->real^N)(p(SUC j)) - f(p j) -
                 (h:real^M)$(SUC j) % (g:num->real^M->real^N) (SUC j) x) <=
            e / &N * norm h`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `e / &N * abs((h:real^M)$(SUC j))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; COMPONENT_LE_NORM]] THEN
    MP_TAC(ISPECL
     [`\t:real^1. (f:real^M->real^N)(p (j:num) + drop t % basis(SUC j))`;
      `\(r:real^1) (u:real^1).
          drop u % (g:num->real^M->real^N) (SUC j)
                     (p (j:num) + drop r % basis(SUC j))`;
      `\u:real^1. drop u % (g:num->real^M->real^N) (SUC j) x`;
      `vec 0:real^1`; `lift((h:real^M)$(SUC j))`; `e / &N`]
      DIFFERENTIABLE_BOUND_SEGMENT_LINEAR) THEN
    REWRITE_TAC[DROP_VEC; LIFT_DROP; VECTOR_MUL_LZERO; VECTOR_ADD_RID;
                VECTOR_SUB_RZERO; NORM_LIFT] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `!r. r IN segment[vec 0,lift((h:real^M)$(SUC j))]
          ==> abs(drop r) <= abs(h$(SUC j))`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[SEGMENT_1; DROP_VEC; LIFT_DROP] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN
      ABBREV_TAC `x':real^M = p (j:num) + drop r % basis(SUC j)` THEN
      SUBGOAL_THEN `(x':real^M) IN s` ASSUME_TAC THENL
       [EXPAND_TAC "x'" THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`SUC j`; `x':real^M`] o check
       (fun th -> free_in `f:real^M->real^N` (concl th) &&
                  is_forall(concl th))) THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC j`] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\t:real^1. t - r`;
        `\t:real^1. (f:real^M->real^N)(x' + drop t % basis(SUC j))`;
        `\t:real^1. t - vec 0`;
        `\u:real^1. drop u % (g:num->real^M->real^N) (SUC j) x'`;
        `r:real^1`] DIFF_CHAIN_AT) THEN
      ASM_REWRITE_TAC[VECTOR_SUB_REFL; o_DEF] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
        REWRITE_TAC[HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST];
        ALL_TAC] THEN
      REWRITE_TAC[VECTOR_SUB_RZERO] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `t:real^1` THEN AP_TERM_TAC THEN EXPAND_TAC "x'" THEN
      REWRITE_TAC[DROP_SUB] THEN VECTOR_ARITH_TAC;
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`r:real^1`; `u:real^1`] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; NORM_MUL; GSYM NORM_1] THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check
       (fun th -> free_in `e:real` (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC j`] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:real^M->real^N) y - f x -
    vsum(1..N) (\i. (h:real^M)$i % (g:num->real^M->real^N) i x) =
    vsum(0..N-1) (\j. f(p(j + 1)) - f(p j) - h$(j + 1) % g (j + 1) x)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [VSUM_SUB_NUMSEG] THEN
    MP_TAC(PART_MATCH (lhand o snd o strip_forall) VSUM_DIFFS_ALT
     `vsum(0..N-1)
        (\k. (\j:num. (f:real^M->real^N)((p:num->real^M) j)) (k + 1) -
             (\j. f(p j)) k)`) THEN
    REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`1`; `\i. (h:real^M)$i % (g:num->real^M->real^N) i x`;
                   `0`; `N - 1`] VSUM_OFFSET) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= N ==> N - 1 + 1 = N`; ADD_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(0..N-1) (\j:num. e / &N * norm(h:real^M))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; GSYM ADD1] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[SUM_CONST_NUMSEG] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= N ==> (N - 1 + 1) - 0 = N`] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `1 <= N` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN CONV_TAC REAL_FIELD]);;

(* The derivative along a line, and a line through a point of an open set.   *)
let CR_ADELIC_HAS_VECTOR_DERIVATIVE_LINE = prove
 (`!(G:real^N->real^M) (p:real^N) (a:real^N).
     G differentiable (at p)
     ==> ((\t. G(p + drop t % a)) has_vector_derivative
          frechet_derivative G (at p) a) (at (lift(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN
  MP_TAC(ISPECL
   [`\t:real^1. (p:real^N) + drop t % a`; `G:real^N->real^M`;
    `\t:real^1. drop t % (a:real^N)`;
    `frechet_derivative (G:real^N->real^M) (at p)`; `lift(&0)`]
   DIFF_CHAIN_AT) THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LZERO; VECTOR_ADD_RID; o_DEF] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o ABS_CONV)
     [GSYM VECTOR_ADD_LID] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
    SIMP_TAC[LINEAR_CMUL]]);;

let CR_ADELIC_OPEN_LINE = prove
 (`!(s:real^N->bool) (p:real^N) (a:real^N).
     open s /\ p IN s
     ==> ?d. &0 < d /\ !t. abs t < d ==> p + t % a IN s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:real^N` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e / (norm(a:real^N) + &1)` THEN
  SUBGOAL_THEN `&0 < norm(a:real^N) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPEC `a:real^N` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_RDIV_EQ] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[NORM_ARITH `dist(p:real^N,p + x) = norm x`; NORM_MUL] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `abs t * (norm(a:real^N) + &1)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REAL_ARITH_TAC);;

(* Vector derivatives of complex multiples and of t |-> p(--t). *)
let CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL = prove
 (`!(c:complex) (p:real^1->complex) (p':complex) (a:real^1).
     (p has_vector_derivative p') (at a)
     ==> ((\t. c * p t) has_vector_derivative c * p') (at a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:real^1->complex`; `\z:complex. c * z`;
    `\x:real^1. drop x % (p':complex)`; `\z:complex. c * z`; `a:real^1`]
   DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_COMPLEX_MUL; o_DEF] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CR_ADELIC_HAS_VECTOR_DERIVATIVE_REFLECT = prove
 (`!(p:real^1->complex) (p':complex).
     (p has_vector_derivative p') (at (lift(&0)))
     ==> ((\t. p(--t)) has_vector_derivative --p') (at (lift(&0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. --t`; `p:real^1->complex`; `\t:real^1. --t`;
    `\x:real^1. drop x % (p':complex)`; `lift(&0)`] DIFF_CHAIN_AT) THEN
  REWRITE_TAC[LIFT_NUM; VECTOR_NEG_0; o_DEF] THEN
  ASM_REWRITE_TAC[GSYM LIFT_NUM] THEN
  SIMP_TAC[ETA_AX; HAS_DERIVATIVE_LINEAR; LINEAR_NEGATION] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; DROP_NEG] THEN VECTOR_ARITH_TAC);;

(* Complex multiples of differentiable functions. *)
let CR_ADELIC_DIFFERENTIABLE_COMPLEX_LMUL = prove
 (`!(c:complex) (h:real^N->complex) (z:real^N).
     h differentiable (at z) ==> (\x. c * h x) differentiable (at z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[differentiable] THEN
  DISCH_THEN(X_CHOOSE_TAC `h':real^N->complex`) THEN
  EXISTS_TAC `\v:real^N. c * (h':real^N->complex) v` THEN
  MP_TAC(ISPECL [`h:real^N->complex`; `\z:complex. c * z`;
                 `h':real^N->complex`; `\z:complex. c * z`; `z:real^N`]
    DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF]);;

(* The derivative of a sum, as a function of the direction.                  *)
let CR_ADELIC_FRECHET_DERIVATIVE_ADD = prove
 (`!(P:real^M->real^N) (Q:real^M->real^N) (y:real^M) (w:real^M).
     P differentiable (at y) /\ Q differentiable (at y)
     ==> frechet_derivative (\z. P z + Q z) (at y) w =
         frechet_derivative P (at y) w + frechet_derivative Q (at y) w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z:real^M. (P:real^M->real^N) z + Q z) has_derivative
     (\w. frechet_derivative P (at y) w + frechet_derivative Q (at y) w))
    (at y)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN
    ASM_REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS];
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* E1. A field with one infinite place: its complex embeddings.              *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_EMBEDDINGS_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> infinite_place_embedding k v IN complex_embeddings k /\
         RESTRICTION (ring_carrier k) (cnj o infinite_place_embedding k v) =
         infinite_place_embedding k v /\
         complex_embeddings k = {infinite_place_embedding k v}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `g:A->complex` THEN
  EQ_TAC THENL [DISCH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`;
                 `g:A->complex`] COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(\x. norm((g:A->complex) x)) IN infinite_places k`
  MP_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_SING]]);;

let CR_ARCH_EMBEDDINGS_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {}
     ==> infinite_place_embedding l w IN complex_embeddings l /\
         RESTRICTION (ring_carrier l) (cnj o infinite_place_embedding l w) IN
         complex_embeddings l /\
         ~(RESTRICTION (ring_carrier l) (cnj o infinite_place_embedding l w) =
           infinite_place_embedding l w) /\
         complex_embeddings l =
         {infinite_place_embedding l w,
          RESTRICTION (ring_carrier l) (cnj o infinite_place_embedding l w)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPLEX_EMBEDDINGS_CNJ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `real_embeddings (l:B ring) = {}` ASSUME_TAC THENL
   [UNDISCH_TAC `real_infinite_places (l:B ring) = {}` THEN
    REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `infinite_place_embedding (l:B ring) w`]
      REAL_EMBEDDINGS_CNJ) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INSERT; NOT_IN_EMPTY] THEN
  X_GEN_TAC `g:B->complex` THEN
  EQ_TAC THENL [DISCH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`l:B ring`; `infinite_place_embedding (l:B ring) w`;
                 `g:B->complex`] COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(\x. norm((g:B->complex) x)) IN infinite_places l`
  MP_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `g:B->complex` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_SING]]);;

(* ------------------------------------------------------------------------- *)
(* The infinite adele ring of such a field is the real, resp. the complex    *)
(* field, as a topological ring.                                             *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_RING_ISO_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> ring_homomorphism (real_ring,infinite_adele_ring k)
           (\t. RESTRICTION (complex_embeddings k) (\g:A->complex. Cx t)) /\
         ring_homomorphism (infinite_adele_ring k,real_ring)
           (\z. Re(z(infinite_place_embedding k v))) /\
         (!t. Re(RESTRICTION (complex_embeddings k) (\g:A->complex. Cx t)
                  (infinite_place_embedding k v)) = t) /\
         (!z. z IN ring_carrier(infinite_adele_ring k)
              ==> RESTRICTION (complex_embeddings k)
                    (\g:A->complex.
                        Cx(Re(z(infinite_place_embedding k v)))) = z) /\
         continuous_map (euclideanreal,infinite_adele_topology k)
           (\t. RESTRICTION (complex_embeddings k) (\g:A->complex. Cx t)) /\
         continuous_map (infinite_adele_topology k,euclideanreal)
           (\z. Re(z(infinite_place_embedding k v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_REAL) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. RESTRICTION (complex_embeddings k) (\g:A->complex. Cx t) IN
        ring_carrier(infinite_adele_ring k)`
  (LABEL_TAC "car") THENL
   [REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES; CNJ_CX]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_homomorphism; REAL_RING_CLAUSES; SUBSET;
                FORALL_IN_IMAGE; IN_UNIV] THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; CX_NEG; CX_ADD; CX_MUL];
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_REAL_EVAL THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RESTRICTION; RE_CX];
    X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[RESTRICTION; IN_SING] THEN
    REWRITE_TAC[GSYM REAL] THEN
    MATCH_MP_TAC INFINITE_ADELE_REAL_AT_REAL_EMBEDDING THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[REAL_INFINITE_PLACE_EMBEDDING];
    REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[RESTRICTION; IN_SING] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN REWRITE_TAC[CONTINUOUS_MAP_ID];
    MP_TAC(ISPECL [`k:A ring`; `infinite_place_embedding (k:A ring) v`]
      CONTINUOUS_MAP_INFINITE_ADELE_EVAL) THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2;
                GSYM RE_DEF] THEN
    SIMP_TAC[]]);;

let CR_ARCH_RING_ISO_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {}
     ==> ring_homomorphism (complex_ring,infinite_adele_ring l)
           (\c. RESTRICTION (complex_embeddings l)
                  (\g:B->complex.
                      if g = infinite_place_embedding l w then c
                      else cnj c)) /\
         ring_homomorphism (infinite_adele_ring l,complex_ring)
           (\z. z(infinite_place_embedding l w)) /\
         (!c. RESTRICTION (complex_embeddings l)
                (\g:B->complex.
                    if g = infinite_place_embedding l w then c else cnj c)
                (infinite_place_embedding l w) = c) /\
         (!z. z IN ring_carrier(infinite_adele_ring l)
              ==> RESTRICTION (complex_embeddings l)
                    (\g:B->complex.
                        if g = infinite_place_embedding l w
                        then z(infinite_place_embedding l w)
                        else cnj(z(infinite_place_embedding l w))) = z) /\
         continuous_map (euclidean,infinite_adele_topology l)
           (\c. RESTRICTION (complex_embeddings l)
                  (\g:B->complex.
                      if g = infinite_place_embedding l w then c
                      else cnj c)) /\
         continuous_map (infinite_adele_topology l,euclidean)
           (\z. z(infinite_place_embedding l w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_COMPLEX) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = infinite_place_embedding (l:B ring) w` THEN
  ABBREV_TAC `e' = RESTRICTION (ring_carrier (l:B ring))
                     (cnj o (e:B->complex))` THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier (l:B ring)) (cnj o (e':B->complex)) = e`
  ASSUME_TAC THENL
   [EXPAND_TAC "e'" THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_CNJ_CNJ THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. RESTRICTION (complex_embeddings l)
          (\g:B->complex. if g = e then c else cnj c) IN
        ring_carrier(infinite_adele_ring l)`
  (LABEL_TAC "car") THENL
   [GEN_TAC THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; CNJ_CNJ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET;
                FORALL_IN_IMAGE; IN_UNIV] THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT; CNJ_CX; CNJ_NEG; CNJ_ADD;
                    CNJ_MUL];
    MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_EVAL THEN
    ASM_REWRITE_TAC[IN_INSERT];
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT];
    X_GEN_TAC `z:(B->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
    EXPAND_TAC "e'" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFINITE_ADELE_CNJ THEN
    ASM_REWRITE_TAC[IN_INSERT];
    REWRITE_TAC[CONTINUOUS_MAP_INTO_INFINITE_ADELES] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN REWRITE_TAC[CONTINUOUS_MAP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_EVAL THEN
    ASM_REWRITE_TAC[IN_INSERT]]);;

(* ------------------------------------------------------------------------- *)
(* GL_n of two topological rings that are isomorphic by a bicontinuous ring  *)
(* isomorphism.                                                              *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) (top:A topology) (top':B topology)
    (f:A->B) (g:B->A).
     ring_homomorphism (r,r') f /\ ring_homomorphism (r',r) g /\
     (!x. x IN ring_carrier r ==> g(f x) = x) /\
     (!y. y IN ring_carrier r' ==> f(g y) = y) /\
     topspace top = ring_carrier r /\ topspace top' = ring_carrier r' /\
     continuous_map (top,top') f /\ continuous_map (top',top) g
     ==> group_isomorphisms
           (general_linear_group r:(A^N^N)group,general_linear_group r')
           (ring_matrix_map f,ring_matrix_map g) /\
         homeomorphic_maps
           (general_linear_topology r top:(A^N^N)topology,
            general_linear_topology r' top')
           (ring_matrix_map f,ring_matrix_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_isomorphisms; homeomorphic_maps;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
               CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  FIRST [EXISTS_TAC `r:A ring`; EXISTS_TAC `r':B ring`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion arch_inf_gl_incl_at as an entrywise map.                    *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_INF_GL_INCL_AT_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> !c:complex^2^2.
           arch_inf_gl_incl_at k v c =
           ring_matrix_map
             (\z. RESTRICTION (complex_embeddings k) (\g:A->complex. z)) c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_REAL) THEN
  GEN_TAC THEN
  REWRITE_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FST] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2]);;

let CR_ARCH_INF_GL_INCL_AT_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {}
     ==> !c:complex^2^2.
           arch_inf_gl_incl_at l w c =
           ring_matrix_map
             (\z. RESTRICTION (complex_embeddings l)
                    (\g:B->complex.
                        if g = infinite_place_embedding l w then z
                        else cnj z)) c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_COMPLEX) THEN
  GEN_TAC THEN
  REWRITE_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FST] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* E1: GL2(R) and GL2(C) are GL2 of the infinite adeles of a field with one  *)
(* real, resp. one complex place, as topological groups.                     *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_INCL_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> group_isomorphisms
           (general_linear_group real_ring,
            general_linear_group(infinite_adele_ring k))
           ((\y:real^2^2. arch_inf_gl_incl_at k v (ring_matrix_map Cx y)),
            (\x. (lambda i j. Re((x$i$j) (infinite_place_embedding k v)))
                 :real^2^2)) /\
         homeomorphic_maps
           (general_linear_topology real_ring euclideanreal,
            general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k))
           ((\y:real^2^2. arch_inf_gl_incl_at k v (ring_matrix_map Cx y)),
            (\x. (lambda i j. Re((x$i$j) (infinite_place_embedding k v)))
                 :real^2^2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_INF_GL_INCL_AT_REAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_RING_ISO_REAL) THEN
  SUBGOAL_THEN
   `(\y:real^2^2. arch_inf_gl_incl_at (k:A ring) v (ring_matrix_map Cx y)) =
    ring_matrix_map
      (\t. RESTRICTION (complex_embeddings k) (\g:A->complex. Cx t)) /\
    (\x:((A->complex)->complex)^2^2.
        (lambda i j. Re((x$i$j) (infinite_place_embedding k v))):real^2^2) =
    ring_matrix_map (\z. Re(z(infinite_place_embedding k v)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN REWRITE_TAC[ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA];
    MATCH_MP_TAC CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES; IN_UNIV;
                    TOPSPACE_INFINITE_ADELE_MIXED_SPACE]]);;

(* ------------------------------------------------------------------------- *)
(* E2. Transport along isomorphisms: the twisted norm, regular semisimple    *)
(* elements, centralizers and twisted centralizers, Haar measures on         *)
(* subgroups, twisted orbital integrals, coupled measures.                   *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM = prove
 (`!(G:A group) (H:B group) (f:A->B) (s:A->A) (s':B->B) (n:num) (x:A).
     group_homomorphism (G,H) f /\
     (!y. y IN group_carrier G
          ==> s y IN group_carrier G /\ f(s y) = s'(f y)) /\
     x IN group_carrier G
     ==> f(sigma_norm_pow G s n x) = sigma_norm_pow H s' n (f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[sigma_norm_pow] THEN
  SUBGOAL_THEN `sigma_norm_pow G (s:A->A) n x IN group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (x:A^2^2).
     ring_homomorphism (r,r') f /\ ring_matrix r x /\
     gl2_regular_semisimple r x
     ==> gl2_regular_semisimple r' (ring_matrix_map f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub r'
      (ring_pow r' (ring_matrix_trace r' (ring_matrix_map (f:A->B)
                                            (x:A^2^2))) 2)
      (ring_mul r' (ring_of_num r' 4)
                   (ring_matrix_det r' (ring_matrix_map f x))) =
    f(ring_sub r (ring_pow r (ring_matrix_trace r x) 2)
                 (ring_mul r (ring_of_num r 4) (ring_matrix_det r x)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
               MATCH_MP RING_HOMOMORPHISM_POW th;
               MATCH_MP RING_HOMOMORPHISM_MUL th;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
               RING_SUB; RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
               ring_matrix_trace; RING_SUM]);
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN ASM_MESON_TAC[]]);;

let CR_ADELIC_TWISTED_CENTRALIZER_ISOMORPHIC_IMAGE = prove
 (`!(G:A group) (H:B group) (f:A->B) (g:B->A) (s:A->A) (s':B->B) (d:A).
     group_isomorphisms (G,H) (f,g) /\ d IN group_carrier G /\
     (!x. x IN group_carrier G
          ==> s x IN group_carrier G /\ f(s x) = s'(f x))
     ==> IMAGE f {t | t IN group_carrier G /\
                      group_mul G (group_mul G t d) (group_inv G (s t)) = d} =
         {t | t IN group_carrier H /\
              group_mul H (group_mul H t (f d)) (group_inv H (s' t)) = f d}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  SUBGOAL_THEN `(f:A->B) d IN group_carrier H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `f:A->B`)))) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    SUBGOAL_THEN `(g:B->A) y IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->A) ((g:B->A) y) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(g:B->A) y` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC
     `group_mul G (group_mul G ((g:B->A) y) d)
                  (group_inv G ((s:A->A) (g y)))`
     (ASSUME `!x. x IN group_carrier G ==> (g:B->A)((f:A->B) x) = x`)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(g:B->A)((f:A->B) d)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ASM_SIMP_TAC[]]]);;

let CR_ADELIC_HAAR_MEASURE_PUSHFORWARD_SUBGROUP = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology)
    (f:A->B) (g:B->A) (u:A->bool) (u':B->bool) (m:A measure_space).
     group_isomorphisms (G,H) (f,g) /\
     homeomorphic_maps (top,top') (f,g) /\
     topspace top = group_carrier G /\ topspace top' = group_carrier H /\
     u SUBSET group_carrier G /\ IMAGE f u = u' /\
     haar_measure (subgroup_generated G u) (subtopology top u) m
     ==> haar_measure (subgroup_generated H u') (subtopology top' u')
           (pushforward_measure f
              (group_carrier(subgroup_generated H u')) m)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`subgroup_generated (G:A group) u`; `subtopology (top:A topology) u`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM];
    MATCH_MP_TAC HOMEOMORPHIC_MAP_SUBTOPOLOGIES THEN CONJ_TAC THENL
     [ASM_MESON_TAC[HOMEOMORPHIC_MAPS_IMP_MAP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      GEN_REWRITE_RULE I [group_isomorphisms]) THEN
    ASM SET_TAC[]]);;

let CR_ADELIC_TWISTED_ORBITAL_INTEGRAL_TRANSPORT = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology)
    (f:A->B) (g:B->A) (s:A->A) (s':B->B) (d:A)
    (mu:A measure_space) (nu:A measure_space) (u:B->bool) (u':B->bool)
    (psi:A->real^N) (psi':B->real^N) (v:real^N).
     group_isomorphisms (G,H) (f,g) /\
     homeomorphic_maps (top,top') (f,g) /\
     d IN group_carrier G /\
     (!x. x IN group_carrier G
          ==> s x IN group_carrier G /\ f(s x) = s'(f x)) /\
     measure_carrier mu SUBSET group_carrier G /\
     measure_carrier nu SUBSET group_carrier G /\
     (!x. x IN measure_carrier mu ==> f x IN u) /\
     (!x. x IN measure_carrier nu ==> f x IN u') /\
     (!x. x IN group_carrier G ==> psi'(f x) = psi x) /\
     is_twisted_orbital_integral_on G top s d mu nu psi v
     ==> is_twisted_orbital_integral_on H top' s' (f d)
           (pushforward_measure f u mu) (pushforward_measure f u' nu)
           psi' v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  EXISTS_TAC `(w:A->real) o (g:B->A)` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[o_THM];
    MATCH_MP_TAC BOREL_MEASURABLE_MAP_COMPOSE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    ASM_SMT_TAC[homeomorphic_maps];
    REWRITE_TAC[o_THM] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
    SUBGOAL_THEN
     `(!x. x IN topspace top ==> (f:A->B) x IN topspace top') /\
      (!y. y IN topspace top' ==> (g:B->A) y IN topspace top)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[continuous_map]; ALL_TAC] THEN
    SUBGOAL_THEN
     `top' closure_of {y | ~((w:A->real) ((g:B->A) y) = &0)} =
      IMAGE (f:A->B) (top closure_of {x | ~(w x = &0)})`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[CLOSURE_OF_RESTRICT] THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `top' closure_of
        (IMAGE (f:A->B) (topspace top INTER {x | ~((w:A->real) x = &0)}))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        MATCH_MP_TAC HOMEOMORPHIC_MAP_CLOSURE_OF THEN
        ASM_REWRITE_TAC[INTER_SUBSET]];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:B` THEN REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:B->A) y IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->A) ((g:B->A) y) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_PUSHFORWARD] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `measure_real_integral nu
                  (\t. (w:A->real) (group_mul G t ((g:B->A) y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_EQ_ON]
       `!m (f:A->real) g. (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_real_integral m f = measure_real_integral m g`) THEN
      X_GEN_TAC `t:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[o_THM]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(psi:A->real^N)
          (group_mul G (group_inv G ((g:B->A) y))
                       (group_mul G d ((s:A->A) (g y)))) =
        (psi':B->real^N)
          (group_mul H (group_inv H y)
                       (group_mul H ((f:A->B) d) ((s':B->B) y)))`
      SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN
       `group_mul H (group_inv H y)
                    (group_mul H ((f:A->B) d) ((s':B->B) y)) =
        f(group_mul G (group_inv G ((g:B->A) y))
                      (group_mul G d ((s:A->A) (g y))))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]];
    ASM_SIMP_TAC[MEASURE_INTEGRAL_PUSHFORWARD] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->real^N) g. (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[o_THM] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `group_mul H (group_inv H ((f:A->B) x))
                  (group_mul H (f d) ((s':B->B) (f x))) =
      f(group_mul G (group_inv G x) (group_mul G d ((s:A->A) x)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]]);;

let CR_ADELIC_TWISTED_COUPLED_TRANSPORT = prove
 (`!(G:A group) (H:B group) (K:C group) (f:A->B) (fk:C->D)
    (jm:C->A) (jm':D->B) (y:A)
    (nu1:C measure_space) (nu2:A measure_space) (u1:D->bool) (u2:B->bool).
     group_homomorphism (G,H) f /\ y IN group_carrier G /\
     measure_carrier nu2 SUBSET group_carrier G /\
     measure_carrier nu1 SUBSET group_carrier K /\
     (!x. x IN group_carrier K
          ==> jm x IN group_carrier G /\ f(jm x) = jm'(fk x)) /\
     (!x. x IN measure_carrier nu1 ==> fk x IN u1) /\
     (!x. x IN measure_carrier nu2 ==> f x IN u2) /\
     u2 SUBSET group_carrier H /\
     (!z. z IN u1 ==> jm' z IN group_carrier H) /\
     twisted_coupled G jm y nu1 nu2
     ==> twisted_coupled H jm' (f y)
           (pushforward_measure fk u1 nu1) (pushforward_measure f u2 nu2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_coupled] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `(f:A->B) y IN group_carrier H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `pushforward_measure (f:A->B) (group_carrier H)
      (pushforward_measure
         (\t. group_mul G (group_inv G y) (group_mul G t y))
         (group_carrier G) (nu2:A measure_space))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `pushforward_measure
        (\t. group_mul H (group_inv H ((f:A->B) y))
                         (group_mul H (f t) (f y)))
        (group_carrier H) (nu2:A measure_space)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `pushforward_measure (\x. (f:A->B)((jm:C->A) x)) (group_carrier H)
        (nu1:C measure_space)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN ASM_SIMP_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC PUSHFORWARD_MEASURE_COMPOSE THEN
      ASM_SIMP_TAC[]]]);;

let CR_ADELIC_HAAR_MEASURE_CARRIER = prove
 (`!(G:A group) (top:A topology) (m:A measure_space).
     haar_measure G top m ==> measure_carrier m = topspace top`,
  SIMP_TAC[haar_measure; radon_measure]);;

(* ------------------------------------------------------------------------- *)
(* are_matching_on is carried along bicontinuous isomorphisms of the two     *)
(* topological rings that are compatible with the maps j and s: the          *)
(* measures are pushed forward, the functions are composed with the maps.    *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_ARE_MATCHING_ON_TRANSPORT = prove
 (`!(rk:A ring) (topk:A topology) (rl:B ring) (topl:B topology)
    (j:A->B) (s:B->B) (n:num)
    (rk':C ring) (topk':C topology) (rl':D ring) (topl':D topology)
    (j':C->D) (s':D->D)
    (a:A->C) (a':C->A) (b:B->D) (b':D->B)
    (mul:(B^2^2)measure_space) (muk:(A^2^2)measure_space)
    (psi:B^2^2->complex) (f:A^2^2->complex)
    (psi':D^2^2->complex) (f':C^2^2->complex).
     ring_homomorphism (rk,rk') a /\ ring_homomorphism (rk',rk) a' /\
     (!x. x IN ring_carrier rk ==> a'(a x) = x) /\
     (!y. y IN ring_carrier rk' ==> a(a' y) = y) /\
     topspace topk = ring_carrier rk /\ topspace topk' = ring_carrier rk' /\
     continuous_map (topk,topk') a /\ continuous_map (topk',topk) a' /\
     ring_homomorphism (rl,rl') b /\ ring_homomorphism (rl',rl) b' /\
     (!x. x IN ring_carrier rl ==> b'(b x) = x) /\
     (!y. y IN ring_carrier rl' ==> b(b' y) = y) /\
     topspace topl = ring_carrier rl /\ topspace topl' = ring_carrier rl' /\
     continuous_map (topl,topl') b /\ continuous_map (topl',topl) b' /\
     ring_homomorphism (rk,rl) j /\ ring_homomorphism (rl,rl) s /\
     (!x. x IN ring_carrier rk ==> b(j x) = j'(a x)) /\
     (!z. z IN ring_carrier rl ==> b(s z) = s'(b z)) /\
     measure_carrier mul SUBSET group_carrier(general_linear_group rl) /\
     measure_carrier muk SUBSET group_carrier(general_linear_group rk) /\
     (!x. x IN group_carrier(general_linear_group rl)
          ==> psi'(ring_matrix_map b x) = psi x) /\
     (!x. x IN group_carrier(general_linear_group rk)
          ==> f'(ring_matrix_map a x) = f x) /\
     are_matching_on rk' topk' rl' topl' j' s' n
       (pushforward_measure (ring_matrix_map b)
          (group_carrier(general_linear_group rl')) mul)
       (pushforward_measure (ring_matrix_map a)
          (group_carrier(general_linear_group rk')) muk) psi' f'
     ==> are_matching_on rk topk rl topl j s n mul muk psi f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[are_matching_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN STRIP_TAC THEN
  (* the isomorphisms of the groups, unfolded *)
  MP_TAC(ISPECL [`rk:A ring`; `rk':C ring`; `topk:A topology`;
                 `topk':C topology`; `a:A->C`; `a':C->A`]
     (INST_TYPE [`:2`,`:N`] CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
       FORALL_IN_IMAGE] (GEN_REWRITE_RULE I [group_isomorphisms] th)))
     ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rl:B ring`; `rl':D ring`; `topl:B topology`;
                 `topl':D topology`; `b:B->D`; `b':D->B`]
     (INST_TYPE [`:2`,`:N`] CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
       FORALL_IN_IMAGE] (GEN_REWRITE_RULE I [group_isomorphisms] th)) THEN
     ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [group_isomorphisms] th)) THEN
     ASSUME_TAC(CONJUNCT1(CONJUNCT2
       (GEN_REWRITE_RULE I [group_isomorphisms] th))))
     ASSUME_TAC) THEN
  (* j and s on the groups *)
  SUBGOAL_THEN
   `(!x:A^2^2. x IN group_carrier(general_linear_group rk)
        ==> ring_matrix_map (j:A->B) x IN
            group_carrier(general_linear_group rl)) /\
    (!x:B^2^2. x IN group_carrier(general_linear_group rl)
        ==> ring_matrix_map (s:B->B) x IN
            group_carrier(general_linear_group rl))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rk:A ring`; `rl:B ring`; `j:A->B`]
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
      (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A^2^2. x IN group_carrier(general_linear_group rk)
        ==> ring_matrix_map (b:B->D) (ring_matrix_map (j:A->B) x) =
            ring_matrix_map (j':C->D) (ring_matrix_map (a:A->C) x)) /\
    (!z:B^2^2. z IN group_carrier(general_linear_group rl)
        ==> ring_matrix_map (b:B->D) (ring_matrix_map (s:B->B) z) =
            ring_matrix_map (s':D->D) (ring_matrix_map b z))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix; ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A^2^2. x IN group_carrier(general_linear_group rk)
               ==> ring_matrix rk x) /\
    (!x:B^2^2. x IN group_carrier(general_linear_group rl)
               ==> ring_matrix rl x)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:D^2^2. t IN group_carrier(general_linear_group rl')
        ==> ring_matrix_map (s':D->D) t IN
            group_carrier(general_linear_group rl') /\
            ring_matrix_map (b':D->B) (ring_matrix_map s' t) =
            ring_matrix_map (s:B->B) (ring_matrix_map b' t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:D^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (s':D->D) (t:D^2^2) =
      ring_matrix_map (b:B->D)
        (ring_matrix_map (s:B->B) (ring_matrix_map (b':D->B) t))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:C^2^2. z IN group_carrier(general_linear_group rk')
        ==> ring_matrix_map (j':C->D) z IN
            group_carrier(general_linear_group rl')`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:C^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (j':C->D) (z:C^2^2) =
      ring_matrix_map (b:B->D)
        (ring_matrix_map (j:A->B) (ring_matrix_map (a':C->A) z))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `topk:A topology`]
    (INST_TYPE [`:2`,`:N`] TOPSPACE_GENERAL_LINEAR_TOPOLOGY)) THEN
  MP_TAC(ISPECL [`rk':C ring`; `topk':C topology`]
    (INST_TYPE [`:2`,`:N`] TOPSPACE_GENERAL_LINEAR_TOPOLOGY)) THEN
  MP_TAC(ISPECL [`rl:B ring`; `topl:B topology`]
    (INST_TYPE [`:2`,`:N`] TOPSPACE_GENERAL_LINEAR_TOPOLOGY)) THEN
  MP_TAC(ISPECL [`rl':D ring`; `topl':D topology`]
    (INST_TYPE [`:2`,`:N`] TOPSPACE_GENERAL_LINEAR_TOPOLOGY)) THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `gk:(A^2^2)group = general_linear_group rk` THEN
  ABBREV_TAC `gl:(B^2^2)group = general_linear_group rl` THEN
  ABBREV_TAC `gk':(C^2^2)group = general_linear_group rk'` THEN
  ABBREV_TAC `gl':(D^2^2)group = general_linear_group rl'` THEN
  ABBREV_TAC `tk:(A^2^2)topology = general_linear_topology rk topk` THEN
  ABBREV_TAC `tl:(B^2^2)topology = general_linear_topology rl topl` THEN
  ABBREV_TAC `tk':(C^2^2)topology = general_linear_topology rk' topk'` THEN
  ABBREV_TAC `tl':(D^2^2)topology = general_linear_topology rl' topl'` THEN
  (* the side of k: Haar measures on centralizers and orbital integrals *)
  SUBGOAL_THEN
   `!(c:A^2^2) (nu1:(A^2^2)measure_space) (v:complex).
      c IN group_carrier gk /\
      haar_measure (subgroup_generated gk (group_centralizer gk {c}))
                   (subtopology tk (group_centralizer gk {c})) nu1 /\
      is_twisted_orbital_integral_on gk tk (\x. x) c muk nu1 f v
      ==> measure_carrier nu1 = group_centralizer gk {c} /\
          (!x. x IN group_centralizer gk {c}
               ==> ring_matrix_map (a:A->C) x IN
                   group_carrier(subgroup_generated gk'
                     (group_centralizer gk' {ring_matrix_map a c}))) /\
          haar_measure
            (subgroup_generated gk'
               (group_centralizer gk' {ring_matrix_map a c}))
            (subtopology tk'
               (group_centralizer gk' {ring_matrix_map a c}))
            (pushforward_measure (ring_matrix_map a)
               (group_carrier(subgroup_generated gk'
                  (group_centralizer gk' {ring_matrix_map a c}))) nu1) /\
          is_twisted_orbital_integral_on gk' tk' (\x. x)
            (ring_matrix_map a c)
            (pushforward_measure (ring_matrix_map a) (group_carrier gk') muk)
            (pushforward_measure (ring_matrix_map a)
               (group_carrier(subgroup_generated gk'
                  (group_centralizer gk' {ring_matrix_map a c}))) nu1)
            f' v`
  (LABEL_TAC "sk") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`gk:(A^2^2)group`; `gk':(C^2^2)group`;
                   `ring_matrix_map (a:A->C):A^2^2->C^2^2`;
                   `ring_matrix_map (a':C->A):C^2^2->A^2^2`; `c:A^2^2`]
      CR_ADELIC_GROUP_CENTRALIZER_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "img") THEN
    MATCH_MP_TAC(TAUT
     `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o MATCH_MP CR_ADELIC_HAAR_MEASURE_CARRIER) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
      MP_TAC(ISPECL [`gk:(A^2^2)group`; `{c:A^2^2}`]
        GROUP_CENTRALIZER_SUBSET_CARRIER) THEN SET_TAC[];
      DISCH_TAC THEN X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER] THEN
      USE_THEN "img" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CR_ADELIC_HAAR_MEASURE_PUSHFORWARD_SUBGROUP THEN
        MAP_EVERY EXISTS_TAC
         [`gk:(A^2^2)group`; `tk:(A^2^2)topology`;
          `ring_matrix_map (a':C->A):C^2^2->A^2^2`;
          `group_centralizer (gk:(A^2^2)group) {c}`] THEN
        ASM_REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER];
        MATCH_MP_TAC CR_ADELIC_TWISTED_ORBITAL_INTEGRAL_TRANSPORT THEN
        MAP_EVERY EXISTS_TAC
         [`gk:(A^2^2)group`; `tk:(A^2^2)topology`;
          `ring_matrix_map (a':C->A):C^2^2->A^2^2`;
          `\x:A^2^2. x`; `f:A^2^2->complex`] THEN
        ASM_REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER] THEN
        ASM_SIMP_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    STRIP_TAC THEN
    USE_THEN "sk" (MP_TAC o SPECL
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC
     `tc = {t:B^2^2 | t IN group_carrier gl /\
                      group_mul gl (group_mul gl t d)
                        (group_inv gl (ring_matrix_map (s:B->B) t)) = d}` THEN
    ABBREV_TAC
     `tc' = {t:D^2^2 | t IN group_carrier gl' /\
                       group_mul gl'
                         (group_mul gl' t (ring_matrix_map (b:B->D) d))
                         (group_inv gl' (ring_matrix_map (s':D->D) t)) =
                       ring_matrix_map b d}` THEN
    SUBGOAL_THEN
     `(tc:B^2^2->bool) SUBSET group_carrier gl /\
      (tc':D^2^2->bool) SUBSET group_carrier gl'`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["tc"; "tc'"] THEN
      SIMP_TAC[SUBSET; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (ring_matrix_map (b:B->D)) (tc:B^2^2->bool) = tc'`
    (LABEL_TAC "imgl") THENL
     [MAP_EVERY EXPAND_TAC ["tc"; "tc'"] THEN
      MATCH_MP_TAC CR_ADELIC_TWISTED_CENTRALIZER_ISOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_matrix_map (b':D->B):D^2^2->B^2^2` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `measure_carrier (nu2:(B^2^2)measure_space) = tc`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o MATCH_MP CR_ADELIC_HAAR_MEASURE_CARRIER o
        check (fun th -> free_in `nu2:(B^2^2)measure_space` (concl th))) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY] THEN
      UNDISCH_TAC `(tc:B^2^2->bool) SUBSET group_carrier gl` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B^2^2. x IN tc
        ==> ring_matrix_map (b:B->D) x IN
            group_carrier(subgroup_generated gl' (tc':D^2^2->bool))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "imgl" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_norm_pow gl (ring_matrix_map (s:B->B)) n (d:B^2^2) IN
      group_carrier gl`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (b:B->D)
        (sigma_norm_pow gl (ring_matrix_map (s:B->B)) n (d:B^2^2)) =
      sigma_norm_pow gl' (ring_matrix_map (s':D->D)) n (ring_matrix_map b d)`
    (LABEL_TAC "bn") THENL
     [MATCH_MP_TAC CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `gl2_regular_semisimple rl'
        (sigma_norm_pow gl' (ring_matrix_map (s':D->D)) n
           (ring_matrix_map (b:B->D) (d:B^2^2)))`
    ASSUME_TAC THENL
     [USE_THEN "bn" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
      EXISTS_TAC `rl:B ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `gl2_regular_semisimple rk' (ring_matrix_map (a:A->C) (c:A^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
      EXISTS_TAC `rk:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (j':C->D) (ring_matrix_map (a:A->C) (c:A^2^2)) =
      group_mul gl' (group_inv gl' (ring_matrix_map (b:B->D) (y:B^2^2)))
        (group_mul gl'
           (sigma_norm_pow gl' (ring_matrix_map (s':D->D)) n
              (ring_matrix_map b d))
           (ring_matrix_map b y))`
    ASSUME_TAC THENL
     [USE_THEN "bn" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_matrix_map (j':C->D) (ring_matrix_map (a:A->C) (c:A^2^2)) =
        ring_matrix_map (b:B->D) (ring_matrix_map (j:A->B) c)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `haar_measure (subgroup_generated gl' (tc':D^2^2->bool))
        (subtopology tl' tc')
        (pushforward_measure (ring_matrix_map (b:B->D))
           (group_carrier(subgroup_generated gl' tc'))
           (nu2:(B^2^2)measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CR_ADELIC_HAAR_MEASURE_PUSHFORWARD_SUBGROUP THEN
      MAP_EVERY EXISTS_TAC
       [`gl:(B^2^2)group`; `tl:(B^2^2)topology`;
        `ring_matrix_map (b':D->B):D^2^2->B^2^2`; `tc:B^2^2->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `twisted_coupled gl' (ring_matrix_map (j':C->D))
        (ring_matrix_map (b:B->D) (y:B^2^2))
        (pushforward_measure (ring_matrix_map (a:A->C))
           (group_carrier(subgroup_generated gk'
              (group_centralizer gk' {ring_matrix_map a (c:A^2^2)})))
           (nu1:(A^2^2)measure_space))
        (pushforward_measure (ring_matrix_map b)
           (group_carrier(subgroup_generated gl' (tc':D^2^2->bool)))
           (nu2:(B^2^2)measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CR_ADELIC_TWISTED_COUPLED_TRANSPORT THEN
      MAP_EVERY EXISTS_TAC
       [`gl:(B^2^2)group`; `gk:(A^2^2)group`;
        `ring_matrix_map (j:A->B):A^2^2->B^2^2`] THEN
      ASM_REWRITE_TAC[GROUP_CENTRALIZER_SUBSET_CARRIER;
                      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `z:C^2^2` THEN DISCH_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`gk':(C^2^2)group`;
        `group_centralizer gk' {ring_matrix_map (a:A->C) (c:A^2^2)}`]
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `is_twisted_orbital_integral_on gl' tl' (ring_matrix_map (s':D->D))
        (ring_matrix_map (b:B->D) (d:B^2^2))
        (pushforward_measure (ring_matrix_map b) (group_carrier gl') mul)
        (pushforward_measure (ring_matrix_map b)
           (group_carrier(subgroup_generated gl' (tc':D^2^2->bool)))
           (nu2:(B^2^2)measure_space))
        psi' (v':complex)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CR_ADELIC_TWISTED_ORBITAL_INTEGRAL_TRANSPORT THEN
      MAP_EVERY EXISTS_TAC
       [`gl:(B^2^2)group`; `tl:(B^2^2)topology`;
        `ring_matrix_map (b':D->B):D^2^2->B^2^2`;
        `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `psi:B^2^2->complex`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_matrix_map (b:B->D) (d:B^2^2)`;
      `ring_matrix_map (a:A->C) (c:A^2^2)`;
      `ring_matrix_map (b:B->D) (y:B^2^2)`;
      `pushforward_measure (ring_matrix_map (a:A->C))
         (group_carrier(subgroup_generated gk'
            (group_centralizer gk' {ring_matrix_map a (c:A^2^2)})))
         (nu1:(A^2^2)measure_space)`;
      `pushforward_measure (ring_matrix_map (b:B->D))
         (group_carrier(subgroup_generated gl' (tc':D^2^2->bool)))
         (nu2:(B^2^2)measure_space)`;
      `v:complex`; `v':complex`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "sk" (MP_TAC o SPECL
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `gl2_regular_semisimple rk' (ring_matrix_map (a:A->C) (c:A^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CR_ADELIC_GL2_REGULAR_SEMISIMPLE_RING_MATRIX_MAP THEN
      EXISTS_TAC `rk:A ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(?(d:D^2^2) (y:D^2^2).
          d IN group_carrier gl' /\ y IN group_carrier gl' /\
          ring_matrix_map (j':C->D) (ring_matrix_map (a:A->C) (c:A^2^2)) =
          group_mul gl' (group_inv gl' y)
            (group_mul gl'
               (sigma_norm_pow gl' (ring_matrix_map (s':D->D)) n d) y))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_neg(concl th) then MP_TAC th else NO_TAC) THEN
      MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN
      DISCH_THEN(X_CHOOSE_THEN `d':D^2^2`
       (X_CHOOSE_THEN `y':D^2^2` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_matrix_map (b':D->B) (d':D^2^2)`;
        `ring_matrix_map (b':D->B) (y':D^2^2)`] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `sigma_norm_pow gl (ring_matrix_map (s:B->B)) n
          (ring_matrix_map (b':D->B) (d':D^2^2)) =
        ring_matrix_map b'
          (sigma_norm_pow gl' (ring_matrix_map (s':D->D)) n d')`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC CR_ADELIC_SIGMA_NORM_POW_HOMOMORPHISM THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `sigma_norm_pow gl' (ring_matrix_map (s':D->D)) n (d':D^2^2) IN
        group_carrier gl'`
      ASSUME_TAC THENL
       [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_map (j:A->B) (c:A^2^2) =
        ring_matrix_map (b':D->B)
          (ring_matrix_map (b:B->D) (ring_matrix_map j c))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_map (b:B->D) (ring_matrix_map (j:A->B) (c:A^2^2)) =
        ring_matrix_map (j':C->D) (ring_matrix_map (a:A->C) c)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_matrix_map (a:A->C) (c:A^2^2)`;
      `pushforward_measure (ring_matrix_map (a:A->C))
         (group_carrier(subgroup_generated gk'
            (group_centralizer gk' {ring_matrix_map a (c:A^2^2)})))
         (nu1:(A^2^2)measure_space)`;
      `v:complex`]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fields of the adelic statement: k with one real place and l of        *)
(* degree 2 over k without real place. Restriction of embeddings, the base   *)
(* change map and the Galois twist of the infinite adeles.                   *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_COMPLEX_EMBEDDINGS_RESTRICT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (e:B->complex).
     ring_homomorphism (k,l) h /\ e IN complex_embeddings l
     ==> RESTRICTION (ring_carrier k) (e o h) IN complex_embeddings k`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `(e:B->complex) o (h:A->B)` THEN SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
  ASM_REWRITE_TAC[]);;

let CR_ARCH_QUADRATIC_PLACES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (v:A->real) (w:B->real).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     extension_degree (k,l) h = 2 /\
     infinite_places k = {v} /\ v IN real_infinite_places k /\
     real_infinite_places l = {} /\ w IN infinite_places l
     ==> infinite_places l = {w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(real_embeddings (k:A ring) = {})` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `infinite_place_embedding (k:A ring) v` THEN
    ASM_SIMP_TAC[REAL_INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` CARD_INFINITE_PLACES_EQ_1) THEN
  ASM_REWRITE_TAC[CARD_SING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    NUMBER_FIELD_TOWER_LAW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; MULT_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `e = infinite_place_embedding (l:B ring) w` THEN
  ABBREV_TAC `e' = RESTRICTION (ring_carrier (l:B ring))
                     (cnj o (e:B->complex))` THEN
  SUBGOAL_THEN `(e':B->complex) IN complex_embeddings l` ASSUME_TAC THENL
   [EXPAND_TAC "e'" THEN ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(e:B->complex = e')` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `e:B->complex`] REAL_EMBEDDINGS_CNJ) THEN
    SUBGOAL_THEN `real_embeddings (l:B ring) = {}` SUBST1_TAC THENL
     [UNDISCH_TAC `real_infinite_places (l:B ring) = {}` THEN
      REWRITE_TAC[real_infinite_places; IMAGE_EQ_EMPTY];
      ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_embeddings (l:B ring) = {e,e'}` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B->complex`] NORM_CONJUGATE_EMBEDDING) THEN
  ASM_REWRITE_TAC[infinite_places; IMAGE_CLAUSES] THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN DISCH_THEN SUBST1_TAC THEN SET_TAC[]);;

(* The base change of the infinite adeles along a homomorphism of fields.    *)
let CR_ADELIC_INFINITE_ADELE_BASE_CHANGE_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
     ring_homomorphism (k,l) h
     ==> ring_homomorphism (infinite_adele_ring k,infinite_adele_ring l)
           (\a. RESTRICTION (complex_embeddings l)
                  (\e. a(RESTRICTION (ring_carrier k) (e o h))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!e:B->complex. e IN complex_embeddings l
        ==> RESTRICTION (ring_carrier k) (e o (h:A->B)) IN
            complex_embeddings k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[CR_ADELIC_COMPLEX_EMBEDDINGS_RESTRICT]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:(A->complex)->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `e:B->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier k)
        (RESTRICTION (ring_carrier l) (cnj o (e:B->complex)) o (h:A->B)) =
      RESTRICTION (ring_carrier k)
        (cnj o RESTRICTION (ring_carrier k) (e o h))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM];
      MATCH_MP_TAC INFINITE_ADELE_CNJ THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION];
    REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

(* The base change and the twist in the coordinates of E1.                   *)
let CR_ARCH_BASE_CHANGE_COMPONENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->real) (w:B->real).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ extension_degree (k,l) h = 2 /\
     infinite_places k = {v} /\ v IN real_infinite_places k /\
     real_infinite_places l = {} /\ w IN infinite_places l /\
     sg IN group_carrier(galois_group (k,l) h) /\
     ~(!x. x IN ring_carrier l ==> sg x = x)
     ==> ring_homomorphism (l,l) sg /\
         (!a. a IN ring_carrier(infinite_adele_ring k)
              ==> RESTRICTION (complex_embeddings l)
                    (\e. a(RESTRICTION (ring_carrier k) (e o h)))
                    (infinite_place_embedding l w) =
                  Cx(Re(a(infinite_place_embedding k v)))) /\
         (!z. z IN ring_carrier(infinite_adele_ring l)
              ==> RESTRICTION (complex_embeddings l)
                    (\e. z(RESTRICTION (ring_carrier l) (e o sg)))
                    (infinite_place_embedding l w) =
                  cnj(z(infinite_place_embedding l w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    CR_ARCH_QUADRATIC_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_EMBEDDINGS_REAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_EMBEDDINGS_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `e = infinite_place_embedding (l:B ring) w` THEN
  ABBREV_TAC `e' = RESTRICTION (ring_carrier (l:B ring))
                     (cnj o (e:B->complex))` THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN group_carrier (galois_group (k,l) (h:A->B))` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:(A->complex)->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:B->complex`]
      CR_ADELIC_COMPLEX_EMBEDDINGS_RESTRICT) THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM REAL] THEN
    MATCH_MP_TAC INFINITE_ADELE_REAL_AT_REAL_EMBEDDING THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[REAL_INFINITE_PLACE_EMBEDDING];
    X_GEN_TAC `z:(B->complex)->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier l) ((e:B->complex) o (sg:B->B)) = e'`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`; `e:B->complex`]
        CR_ADELIC_COMPLEX_EMBEDDINGS_RESTRICT) THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN DISCH_TAC THEN
      UNDISCH_TAC `~(!x. x IN ring_carrier l ==> (sg:B->B) x = x)` THEN
      REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `e:B->complex`]
        COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; IN_INSERT] THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN
      ASM_REWRITE_TAC[RESTRICTION; o_THM];
      EXPAND_TAC "e'" THEN MATCH_MP_TAC INFINITE_ADELE_CNJ THEN
      ASM_REWRITE_TAC[IN_INSERT]]]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measures.                                                        *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_HAAR_GL2 = prove
 (`!k:A ring.
     number_field k
     ==> haar_measure (general_linear_group(infinite_adele_ring k))
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k))
           (arch_haar_gl2 k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[arch_haar_gl2] THEN
  CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD THEN
  ASM_REWRITE_TAC[]);;

let CR_ARCH_HAAR_GL2_CARRIER = prove
 (`!k:A ring.
     number_field k
     ==> measure_carrier(arch_haar_gl2 k) =
         group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP CR_ADELIC_HAAR_MEASURE_CARRIER o
    MATCH_MP CR_ARCH_HAAR_GL2) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* The coordinate maps as isomorphisms, in the direction from the adeles.    *)
let CR_ARCH_COORD_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> group_isomorphisms
           (general_linear_group(infinite_adele_ring k),
            general_linear_group real_ring)
           (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))),
            ring_matrix_map
              (\t. RESTRICTION (complex_embeddings k)
                     (\g:A->complex. Cx t))
            :real^2^2->((A->complex)->complex)^2^2) /\
         homeomorphic_maps
           (general_linear_topology (infinite_adele_ring k)
              (infinite_adele_topology k),
            general_linear_topology real_ring euclideanreal)
           (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))),
            ring_matrix_map
              (\t. RESTRICTION (complex_embeddings k)
                     (\g:A->complex. Cx t))
            :real^2^2->((A->complex)->complex)^2^2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_RING_ISO_REAL) THEN
  MATCH_MP_TAC CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; REAL_RING_CLAUSES; IN_UNIV;
                  TOPSPACE_INFINITE_ADELE_MIXED_SPACE]);;

let CR_ARCH_COORD_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {}
     ==> group_isomorphisms
           (general_linear_group(infinite_adele_ring l),
            general_linear_group complex_ring)
           (ring_matrix_map (\z. z(infinite_place_embedding l w)),
            ring_matrix_map
              (\c. RESTRICTION (complex_embeddings l)
                     (\g:B->complex.
                         if g = infinite_place_embedding l w then c
                         else cnj c))
            :complex^2^2->((B->complex)->complex)^2^2) /\
         homeomorphic_maps
           (general_linear_topology (infinite_adele_ring l)
              (infinite_adele_topology l),
            general_linear_topology complex_ring euclidean)
           (ring_matrix_map (\z. z(infinite_place_embedding l w)),
            ring_matrix_map
              (\c. RESTRICTION (complex_embeddings l)
                     (\g:B->complex.
                         if g = infinite_place_embedding l w then c
                         else cnj c))
            :complex^2^2->((B->complex)->complex)^2^2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_RING_ISO_COMPLEX) THEN
  MATCH_MP_TAC CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP THEN
  ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES; IN_UNIV;
                  TOPSPACE_INFINITE_ADELE_MIXED_SPACE]);;

let CR_ARCH_HAAR_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\
     v IN real_infinite_places k
     ==> haar_measure (general_linear_group real_ring)
           (general_linear_topology real_ring euclideanreal)
           (pushforward_measure
              (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))))
              (group_carrier(general_linear_group real_ring))
              (arch_haar_gl2 k):(real^2^2)measure_space)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_COORD_REAL) THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (k:A ring)):
     (((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`] THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2] THEN
  ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
                HOMEOMORPHIC_MAPS_IMP_MAP]);;

let CR_ARCH_HAAR_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\
     real_infinite_places l = {}
     ==> haar_measure (general_linear_group complex_ring)
           (general_linear_topology complex_ring euclidean)
           (pushforward_measure
              (ring_matrix_map (\z. z(infinite_place_embedding l w)))
              (group_carrier(general_linear_group complex_ring))
              (arch_haar_gl2 l):(complex^2^2)measure_space)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_COORD_COMPLEX) THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (l:B ring)):
     (((B->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (l:B ring))
       (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology`] THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2] THEN
  ASM_SMT_TAC[GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
                HOMEOMORPHIC_MAPS_IMP_MAP]);;

(* The constant kap of two Haar measures is positive (the complex box by *)
(* CR_GL2C_HAAR_IWASAWA, the real one by archorbsplit.ml). *)
let CR_ADELIC_KAPPA_POS = prove
 (`!(muR:(real^2^2)measure_space) (muC:(complex^2^2)measure_space).
     haar_measure (general_linear_group real_ring)
       (general_linear_topology real_ring euclideanreal) muR /\
     haar_measure (general_linear_group complex_ring)
       (general_linear_topology complex_ring euclidean) muC
     ==> &0 < cbd_real_kappa muR muC`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_kappa] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP CR_GL2C_HAAR_IWASAWA);
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MP_TAC(SPEC `muR:(real^2^2)measure_space`
    (INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_INTEGRAL_SPLIT_CHART)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cg:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`muR:(real^2^2)measure_space`; `cg:real`]
    (INST_TYPE [`:2`,`:N`] GL2_REAL_HAAR_SPLIT_BOX_MEASURE_N)) THEN
  ASM_REWRITE_TAC[cbd_real_box_r] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS]);;

(* ------------------------------------------------------------------------- *)
(* E2: matching on GL2 of the infinite adeles from matching on GL2(C) and    *)
(* GL2(R) for the transported measures and functions.                        *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_MATCHING_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->real) (w:B->real)
    (phia:((B->complex)->complex)^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex)
    (ph:complex^2^2->complex) (f:real^2^2->complex).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     galois_extension (k,l) h /\ extension_degree (k,l) h = 2 /\
     infinite_places k = {v} /\ v IN real_infinite_places k /\
     real_infinite_places l = {} /\ w IN infinite_places l /\
     sg IN group_carrier(galois_group (k,l) h) /\
     ~(!x. x IN ring_carrier l ==> sg x = x) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
          ==> ph(ring_matrix_map (\z. z(infinite_place_embedding l w)) x) =
              phia x) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> f(ring_matrix_map
                  (\z. Re(z(infinite_place_embedding k v))) x) = fa x) /\
     are_matching_on real_ring euclideanreal complex_ring euclidean Cx cnj 2
       (pushforward_measure
          (ring_matrix_map (\z. z(infinite_place_embedding l w)))
          (group_carrier(general_linear_group complex_ring))
          (arch_haar_gl2 l))
       (pushforward_measure
          (ring_matrix_map (\z. Re(z(infinite_place_embedding k v))))
          (group_carrier(general_linear_group real_ring))
          (arch_haar_gl2 k))
       ph f
     ==> are_matching_arch (k,l) h sg phia fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    CR_ARCH_QUADRATIC_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_RING_ISO_REAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_RING_ISO_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->real`;
                 `w:B->real`] CR_ARCH_BASE_CHANGE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[are_matching_arch] THEN
  MATCH_MP_TAC(INST_TYPE [`:real`,`:C`; `:complex`,`:D`]
    CR_ADELIC_ARE_MATCHING_ON_TRANSPORT) THEN
  MAP_EVERY EXISTS_TAC
   [`real_ring`; `euclideanreal`; `complex_ring`; `euclidean:complex topology`;
    `Cx`; `cnj`;
    `\z:(A->complex)->complex. Re(z(infinite_place_embedding k v))`;
    `\t. RESTRICTION (complex_embeddings k) (\g:A->complex. Cx t)`;
    `\z:(B->complex)->complex. z(infinite_place_embedding l w)`;
    `\c. RESTRICTION (complex_embeddings l)
           (\g:B->complex.
               if g = infinite_place_embedding l w then c else cnj c)`;
    `ph:complex^2^2->complex`; `f:real^2^2->complex`] THEN
  ASM_SIMP_TAC[CR_ADELIC_INFINITE_ADELE_BASE_CHANGE_HOMOMORPHISM;
               TOPSPACE_INFINITE_ADELE_MIXED_SPACE; TOPSPACE_EUCLIDEANREAL;
               TOPSPACE_EUCLIDEAN; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
               IN_UNIV; CR_ARCH_HAAR_GL2_CARRIER; SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* E5, convolution: the convolution on GL2 of the infinite adeles is the     *)
(* convolution on GL2(C), resp. GL2(R), for the transported measure.         *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_COORD_COMPLEX_FACTS = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group)
              ==> ~(ring_matrix_det complex_ring ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x) = Cx(&0)) /\
                  arch_inf_gl_incl_at l w ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x) = x) /\
         (!c:complex^2^2.
              ~(ring_matrix_det complex_ring c = Cx(&0))
              ==> arch_inf_gl_incl_at l w c IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group) /\
                  (ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) (arch_inf_gl_incl_at
            l w c) = c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_INF_GL_INCL_AT_COMPLEX) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP CR_ARCH_COORD_COMPLEX) THEN
  ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE; CR_CONV_GL2C_IN_CARRIER] THEN
  SMT_TAC[]);;

let CR_ARCH_CONVOLUTION_COMPLEX = prove
 (`!(l:B ring) (w:B->real) (ph:complex^2^2->complex) (ps:complex^2^2->complex)
    (phia:((B->complex)->complex)^2^2->complex) psia.
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group) ==> phia x =
       ph((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group) ==> psia x =
       ps((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group)
             ==> measure_integral (arch_haar_gl2 l)
                   (\y. phia y *
                        psia(ring_matrix_mul (infinite_adele_ring l)
                               (group_inv (general_linear_group
                                   (infinite_adele_ring l)) y) x)) =
                 cbd_real_gl2c_conv (pushforward_measure (ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (group_carrier(general_linear_group
            complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring))) ph ps
            ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_isomorphisms] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[cbd_real_gl2c_conv] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_PUSHFORWARD; CR_ARCH_HAAR_GL2_CARRIER] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:A->real^N) g. (!x. x IN measure_carrier m ==> f x = g x)
    ==> measure_integral m f = measure_integral m g`) THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER; o_THM] THEN
  X_GEN_TAC `y:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_inv (infinite_adele_ring (l:B ring))
      (y:((B->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group) /\
    ring_matrix_mul (infinite_adele_ring (l:B ring))
      (ring_matrix_inv (infinite_adele_ring l) y)
      (x:((B->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ASM_SIMP_TAC[]]);;

let CR_ADELIC_GL2C_CONV_SINGULAR = prove
 (`!(mu:(complex^2^2)measure_space) (ph:complex^2^2->complex)
    (ps:complex^2^2->complex).
     haar_measure (general_linear_group complex_ring:(complex^2^2)group)
       (general_linear_topology complex_ring euclidean:(complex^2^2)topology)
       mu /\
     (!c. ring_matrix_det complex_ring c = Cx(&0) ==> ps c = Cx(&0))
     ==> !c. ring_matrix_det complex_ring c = Cx(&0)
             ==> cbd_real_gl2c_conv mu ph ps c = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_real_gl2c_conv] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ZERO_ON]
   `!m (f:A->real^N). (!x. x IN measure_carrier m ==> f x = vec 0)
        ==> measure_integral m f = vec 0`) THEN
  X_GEN_TAC `y:complex^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SIMP_TAC[RING_MATRIX_DET_MUL; ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]
    THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]);;

let CR_ARCH_COORD_REAL_FACTS = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
     ==> (!x:((A->complex)->complex)^2^2. x IN
       group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==>
       invertible((ring_matrix_map (\z:(A->complex)->complex. Re(z
       (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x)) /\
         (!(x:((A->complex)->complex)^2^2) y.
                x IN group_carrier(general_linear_group(infinite_adele_ring
            (k:A ring)):(((A->complex)->complex)^2^2)group) /\ y IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
                ==> (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) (ring_matrix_mul
            (infinite_adele_ring k) x y) =
                    (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x ** (ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) y) /\
         (!x:((A->complex)->complex)^2^2.
              x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
              ==> (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) (group_inv
            (general_linear_group (infinite_adele_ring k))
                        x) = matrix_inv((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP CR_ARCH_COORD_REAL) THEN
  REWRITE_TAC[group_isomorphisms] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_REAL_RING; RING_MATRIX_INV_REAL_RING]);;

let CR_ARCH_CONVOLUTION_REAL = prove
 (`!(k:A ring) (v:A->real) (f:real^2^2->complex) (g:real^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex) ga.
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> fa x = f((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> ga x = g((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)
             ==> measure_integral (arch_haar_gl2 k)
                   (\y. fa y *
                        ga(ring_matrix_mul (infinite_adele_ring k)
                             (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x)) =
                 cbd_real_gl2r_conv (pushforward_measure (ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring))) f g ((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_COORD_REAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[cbd_real_gl2r_conv] THEN
  SUBGOAL_THEN
   `!y. y IN measure_carrier (arch_haar_gl2 (k:A ring))
        ==> (ring_matrix_map (\z:(A->complex)->complex. Re(z
          (infinite_place_embedding (k:A ring)
          v))):((A->complex)->complex)^2^2->real^2^2) y IN group_carrier
          (general_linear_group real_ring:(real^2^2)group)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER; GENERAL_LINEAR_GROUP_REAL_RING;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_PUSHFORWARD] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:A->real^N) g. (!x. x IN measure_carrier m ==> f x = g x)
    ==> measure_integral m f = measure_integral m g`) THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2_CARRIER; o_THM] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group (infinite_adele_ring (k:A ring)))
      (y:((A->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring (k:A
        ring)):(((A->complex)->complex)^2^2)group) /\
    ring_matrix_mul (infinite_adele_ring (k:A ring))
      (group_inv (general_linear_group (infinite_adele_ring k)) y)
      (x:((A->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring (k:A
        ring)):(((A->complex)->complex)^2^2)group)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* E3. Test factors of a field with one real place from smooth compactly     *)
(* supported functions on GL2(R).                                            *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_VECTOR_4_ETA = prove
 (`!p:real^4. vector[p$1; p$2; p$3; p$4] = p`,
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4]);;

let CR_ADELIC_OPEN_GL2R_COORDS = prove
 (`open {p:real^4 | ~(det(ring_mat2 (p$1) (p$2) (p$3) (p$4):real^2^2) =
                      &0)}`,
  REWRITE_TAC[DET_2; RING_MAT2_COMPONENT] THEN
  MP_TAC(ISPECL [`\x:real^4. lift(x$1 * x$4 - x$2 * x$3)`;
                 `(:real^1) DIFF {vec 0}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING; GSYM DROP_EQ; DROP_VEC; LIFT_DROP]
    THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
  GEN_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MUL THEN
  SIMP_TAC[o_DEF; CONTINUOUS_AT_LIFT_COMPONENT; DIMINDEX_4; ARITH]);;

(* The coordinates of GL2 of the infinite adeles of k.                       *)
let CR_ARCH_CHART_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
     ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)
              ==> (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x =
                  ring_mat2 (Re((x$1$1) (infinite_place_embedding (k:A ring)
            v))) (Re((x$1$2) (infinite_place_embedding (k:A ring) v)))
                            (Re((x$2$1) (infinite_place_embedding (k:A ring)
            v))) (Re((x$2$2) (infinite_place_embedding (k:A ring) v))) /\
                  ~(det((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x) = &0) /\
                  ring_matrix_map
                    (\s. RESTRICTION (complex_embeddings k)
                           (\g:A->complex. Cx s)) ((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) x) = x) /\
         (!m:real^2^2.
              ~(det m = &0)
              ==> ring_matrix_map
                    (\s. RESTRICTION (complex_embeddings k)
                           (\g:A->complex. Cx s)) m IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group) /\
                  (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) (ring_matrix_map
                        (\s. RESTRICTION (complex_embeddings k)
                               (\g:A->complex. Cx s)) m) = m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP CR_ARCH_COORD_REAL) THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM;
              INVERTIBLE_DET_NZ] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND]);;

(* A line x + t u in the infinite adeles, in the coordinates.                *)
let CR_ARCH_LINE_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
     ==> !(x:((A->complex)->complex)^2^2) (u:((A->complex)->complex)^2^2)
          (t:real).
           x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group) /\ (!i j. u$i$j IN
            ring_carrier(infinite_adele_ring k))
           ==> (lambda i j. RESTRICTION (complex_embeddings k)
                  (\e. (x$i$j) e + Cx t * (u$i$j) e))
               :((A->complex)->complex)^2^2 =
               ring_matrix_map
                 (\s. RESTRICTION (complex_embeddings k)
                        (\g:A->complex. Cx s))
                 (ring_mat2
                    (Re((x$1$1) (infinite_place_embedding (k:A ring) v)) + t *
            Re((u$1$1) (infinite_place_embedding (k:A ring) v)))
                    (Re((x$1$2) (infinite_place_embedding (k:A ring) v)) + t *
            Re((u$1$2) (infinite_place_embedding (k:A ring) v)))
                    (Re((x$2$1) (infinite_place_embedding (k:A ring) v)) + t *
            Re((u$2$1) (infinite_place_embedding (k:A ring) v)))
                    (Re((x$2$2) (infinite_place_embedding (k:A ring) v)) + t *
            Re((u$2$2) (infinite_place_embedding (k:A ring) v))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_REAL) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring (k:A ring))
        ==> Cx(Re(z (infinite_place_embedding (k:A ring) v))) = z
          (infinite_place_embedding (k:A ring) v)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL] THEN
    MATCH_MP_TAC INFINITE_ADELE_REAL_AT_REAL_EMBEDDING THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[REAL_INFINITE_PLACE_EMBEDDING];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2; CX_ADD; CX_MUL] THEN
  ASM_SIMP_TAC[ETA_AX; DIMINDEX_2; ARITH]);;

(* The derivative of a smooth compactly supported function on GL2(R) in a    *)
(* fixed direction is again one.                                             *)
let CR_ADELIC_SMOOTH_COMPACT_GL2R_DIRECTIONAL = prove
 (`!(f:real^2^2->complex) (a:real^4).
     smooth_compact_gl2r f
     ==> smooth_compact_gl2r
           (\m. frechet_derivative
                  (\p:real^4. f(ring_mat2 (p$1) (p$2) (p$3) (p$4)))
                  (at (vector[m$1$1; m$1$2; m$2$1; m$2$2])) a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [smooth_compact_gl2r]) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real^4->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC
   `G = \p:real^4. (f:real^2^2->complex)
                     (ring_mat2 (p$1) (p$2) (p$3) (p$4))` THEN
  REWRITE_TAC[smooth_compact_gl2r; RING_MAT2_COMPONENT; CR_ADELIC_VECTOR_4_ETA]
    THEN
  SUBGOAL_THEN
   `!p:real^4. frechet_derivative (G:real^4->complex) (at p) a =
               vsum(1..4) (\i. a$i % higher_partial [i] G p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM DIMINDEX_4] THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_4];
    EXISTS_TAC `K:real^4->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:real^4` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:real^4. ~(x IN K) ==> (G:real^4->complex) x = vec 0`
    ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN ASM_SIMP_TAC[COMPLEX_VEC_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:real^4->complex`; `(:real^4) DIFF K`]
      HIGHER_PARTIAL_EQ_0_ON_OPEN) THEN
    ASM_SIMP_TAC[GSYM closed; COMPACT_IMP_CLOSED; IN_DIFF; IN_UNIV] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[VECTOR_MUL_RZERO; VSUM_0] THEN REWRITE_TAC[COMPLEX_VEC_0]]);;

let CR_ARCH_TEST_FACTOR_OF_GL2R = prove
 (`!(k:A ring) (v:A->real) (f:real^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ smooth_compact_gl2r f /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> fa x = f((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x))
     ==> is_arch_test_factor k fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_COORD_REAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_CHART_REAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_LINE_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "line") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (STRIP_ASSUME_TAC o REWRITE_RULE[homeomorphic_maps])) THEN
  REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
   [EXISTS_TAC
     `{q | ?f'. smooth_compact_gl2r f' /\
                !x. x IN group_carrier(general_linear_group(infinite_adele_ring
            (k:A ring)):(((A->complex)->complex)^2^2)group) ==> q x =
            (f':real^2^2->complex)((ring_matrix_map (\z:(A->complex)->complex.
            Re(z (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `f:real^2^2->complex` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `q:((A->complex)->complex)^2^2->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `f':real^2^2->complex` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC `(f':real^2^2->complex) o (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)` THEN
      ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
        `(general_linear_topology real_ring euclideanreal:(real^2^2)topology)`
        THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[CR_SMOOTH_COMPACT_GL2R_CONTINUOUS_MAP];
      ALL_TAC] THEN
    X_GEN_TAC `u:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV o
      check (fun th -> free_in `f':real^2^2->complex` (concl th))) THEN
    ABBREV_TAC
     `G = \p:real^4. (f':real^2^2->complex)
                       (ring_mat2 (p$1) (p$2) (p$3) (p$4))` THEN
    ABBREV_TAC
     `a:real^4 = vector[Re(((u:((A->complex)->complex)^2^2)$1$1)
       (infinite_place_embedding (k:A ring) v));
                        Re((u$1$2) (infinite_place_embedding (k:A ring) v));
            Re((u$2$1) (infinite_place_embedding (k:A ring) v)); Re((u$2$2)
            (infinite_place_embedding (k:A ring) v))]` THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)
          ==> ((\t:real^1.
                  (q:((A->complex)->complex)^2^2->complex)
                  ((lambda i j. RESTRICTION (complex_embeddings (k:A ring))
                      (\e. (x$i$j) e +
                           Cx(drop t) *
                           ((u:((A->complex)->complex)^2^2)$i$j) e))
                   :((A->complex)->complex)^2^2))
               has_vector_derivative
               frechet_derivative (G:real^4->complex)
                 (at (vector[((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)$1$1;
            ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)$1$2;
            ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)$2$1;
            ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)$2$2]))
                 a) (at (lift(&0)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
      ABBREV_TAC
       `p:real^4 = vector[Re(((x:((A->complex)->complex)^2^2)$1$1)
         (infinite_place_embedding (k:A ring) v));
                          Re((x$1$2) (infinite_place_embedding (k:A ring) v));
            Re((x$2$1) (infinite_place_embedding (k:A ring) v)); Re((x$2$2)
            (infinite_place_embedding (k:A ring) v))]` THEN
      SUBGOAL_THEN
       `vector[((ring_matrix_map (\z:(A->complex)->complex. Re(z
         (infinite_place_embedding (k:A ring)
         v))):((A->complex)->complex)^2^2->real^2^2)
         (x:((A->complex)->complex)^2^2))$1$1; ((ring_matrix_map
         (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
         v))):((A->complex)->complex)^2^2->real^2^2) x)$1$2;
               ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)$2$1;
            ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)$2$2]:real^4 = p`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MAT2_COMPONENT]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`{p:real^4 | ~(det(ring_mat2 (p$1) (p$2) (p$3) (p$4):real^2^2) =
                       &0)}`; `p:real^4`; `a:real^4`] CR_ADELIC_OPEN_LINE) THEN
      REWRITE_TAC[CR_ADELIC_OPEN_GL2R_COORDS; IN_ELIM_THM] THEN ANTS_TAC THENL
       [EXPAND_TAC "p" THEN REWRITE_TAC[VECTOR_4] THEN
        USE_THEN "c1" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
          (MP_TAC o CONJUNCT1)) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
      MAP_EVERY EXISTS_TAC
       [`\t:real^1. (G:real^4->complex)(p + drop t % a)`; `d:real`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO] THEN
        DISCH_TAC THEN
        USE_THEN "line" (MP_TAC o SPECL
         [`x:((A->complex)->complex)^2^2`;
          `u:((A->complex)->complex)^2^2`; `drop t`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXPAND_TAC ["p"; "a"; "G"] THEN
        REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_4] THEN
        DISCH_TAC THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_LINE THEN
        MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE]; ALL_TAC] THEN
    EXISTS_TAC
     `\m:real^2^2. frechet_derivative (G:real^4->complex)
                     (at (vector[m$1$1; m$1$2; m$2$1; m$2$2])) a` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "G" THEN MATCH_MP_TAC
       CR_ADELIC_SMOOTH_COMPACT_GL2R_DIRECTIONAL THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[]];
    EXISTS_TAC
     `IMAGE (ring_matrix_map
               (\s. RESTRICTION (complex_embeddings (k:A ring))
                      (\g:A->complex. Cx s)))
            ((general_linear_topology real_ring
            euclideanreal:(real^2^2)topology) closure_of {y |
            ~((f:real^2^2->complex) y = vec 0)})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
       real_ring euclideanreal:(real^2^2)topology)` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[CR_SMOOTH_COMPACT_GL2R_CONTINUOUS_MAP];
      X_GEN_TAC `g:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(ring_matrix_map (\z:(A->complex)->complex. Re(z
        (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (g:((A->complex)->complex)^2^2)` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; COMPLEX_VEC_0;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                  GENERAL_LINEAR_GROUP_REAL_RING; INVERTIBLE_DET_NZ] THEN
      USE_THEN "c1" (MP_TAC o SPEC `g:((A->complex)->complex)^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> SUBST1_TAC(SYM(CONJUNCT1 th)) THEN
                           REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)] THEN
                           REWRITE_TAC[CONJUNCT1 th]) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* E3 for a field with one complex place: the coordinates real^8 of GL2(C)   *)
(* and of GL2 of the infinite adeles.                                        *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_OPEN_GL2C_COORDS = prove
 (`open {x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2
   (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
   (complex(x$7,x$8)):complex^2^2) = Cx(&0))}`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
           IN_UNIV] THEN
  SUBGOAL_THEN `!i j. (\x:real^8. complex(x$i,x$j)) continuous_on (:real^8)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[linear; COMPLEX_EQ; RE; IM; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; RE_ADD; IM_ADD; COMPLEX_CMUL; RE_MUL_CX;
                IM_MUL_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^8. complex(x$1,x$2) * complex(x$7,x$8) -
                              complex(x$3,x$4) * complex(x$5,x$6)`;
                 `(:complex) DIFF {Cx(&0)}`] CONTINUOUS_OPEN_PREIMAGE_UNIV)
            THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN CONJ_TAC THEN
  ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

let CR_ADELIC_C8_COORDS = prove
 (`(!m:complex^2^2. (ring_mat2 (complex(((vector[Re((m:complex^2^2)$1$1);
   Im((m:complex^2^2)$1$1); Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2);
   Re((m:complex^2^2)$2$1); Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$1,((vector[Re((m:complex^2^2)$1$1);
   Im((m:complex^2^2)$1$1); Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2);
   Re((m:complex^2^2)$2$1); Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$2))
   (complex(((vector[Re((m:complex^2^2)$1$1); Im((m:complex^2^2)$1$1);
   Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2); Re((m:complex^2^2)$2$1);
   Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$3,((vector[Re((m:complex^2^2)$1$1);
   Im((m:complex^2^2)$1$1); Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2);
   Re((m:complex^2^2)$2$1); Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$4))
   (complex(((vector[Re((m:complex^2^2)$1$1); Im((m:complex^2^2)$1$1);
   Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2); Re((m:complex^2^2)$2$1);
   Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$5,((vector[Re((m:complex^2^2)$1$1);
   Im((m:complex^2^2)$1$1); Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2);
   Re((m:complex^2^2)$2$1); Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$6))
   (complex(((vector[Re((m:complex^2^2)$1$1); Im((m:complex^2^2)$1$1);
   Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2); Re((m:complex^2^2)$2$1);
   Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$7,((vector[Re((m:complex^2^2)$1$1);
   Im((m:complex^2^2)$1$1); Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2);
   Re((m:complex^2^2)$2$1); Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
   Im((m:complex^2^2)$2$2)]:real^8):real^8)$8)):complex^2^2) = m) /\
   (!p:real^8. (vector[Re(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$1$1);
     Im(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$1$1);
     Re(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$1$2);
     Im(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$1$2);
     Re(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$2$1);
     Im(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$2$1);
     Re(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$2$2);
     Im(((ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
     (complex((p:real^8)$3,(p:real^8)$4)) (complex((p:real^8)$5,(p:real^8)$6))
     (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):complex^2^2)$2$2)
     ]:real^8) = p)`,
  CONJ_TAC THEN GEN_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[VECTOR_8_LOCAL; RING_MAT2_EQ; COMPLEX];
    SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
             RING_MAT2_COMPONENT; RE; IM]]);;

(* The chart is continuous into GL2(C).                                      *)
let CR_ADELIC_GL2C_CHART_CONTINUOUS = prove
 (`continuous_map (subtopology euclidean {x:real^8 | ~(ring_matrix_det
   complex_ring (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
   (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) =
   Cx(&0))},(general_linear_topology complex_ring
   euclidean:(complex^2^2)topology)) (\p:real^8. (ring_mat2
   (complex((p:real^8)$1,(p:real^8)$2)) (complex((p:real^8)$3,(p:real^8)$4))
   (complex((p:real^8)$5,(p:real^8)$6))
   (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2))`,
  SUBGOAL_THEN
   `!i j. continuous_map (subtopology euclidean {x:real^8 | ~(ring_matrix_det
     complex_ring (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
     (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) = Cx(&0))},euclidean)
            (\x:real^8. complex(x$i,x$j))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_EUCLIDEAN] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[linear; COMPLEX_EQ; RE; IM; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; RE_ADD; IM_ADD; COMPLEX_CMUL; RE_MUL_CX;
                IM_MUL_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY; TOPSPACE_EUCLIDEAN;
           COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM;
    CR_CONV_GL2C_IN_CARRIER;
              DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[RING_MATRIX_INV_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           RING_MAT2_COMPONENT; COMPLEX_RING_SUB; COMPLEX_RING_INV] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology euclidean {x:real^8 | ~(ring_matrix_det
     complex_ring (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
     (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) = Cx(&0))},euclidean)
      (\x:real^8. inv(complex(x$1,x$2) * complex(x$7,x$8) -
                      complex(x$3,x$4) * complex(x$5,x$6)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_INV THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TOPSPACE_EUCLIDEAN_SUBTOPOLOGY; IN_ELIM_THM] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
               IN_UNIV]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_NEG_EUCLIDEAN THEN ASM_REWRITE_TAC[]);;

let CR_ARCH_CHART_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> continuous_map (subtopology euclidean {x:real^8 | ~(ring_matrix_det
       complex_ring (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
       (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) =
       Cx(&0))},(general_linear_topology (infinite_adele_ring (l:B ring))
       (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology))
           (\p:real^8. (ring_matrix_map (\c. RESTRICTION (complex_embeddings
            (l:B ring)) (\g:B->complex. if g = (infinite_place_embedding (l:B
            ring) w) then c else cnj
            c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((p:real^8)$1,(p:real^8)$2))
            (complex((p:real^8)$3,(p:real^8)$4))
            (complex((p:real^8)$5,(p:real^8)$6))
            (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)) /\
         continuous_map ((general_linear_topology (infinite_adele_ring (l:B
           ring)) (infinite_adele_topology
           l):(((B->complex)->complex)^2^2)topology),euclidean) (\x.
           (vector[Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$2);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           x:complex^2^2)$2$2)]:real^8)) /\
         (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) ==>
           (vector[Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$2);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           x:complex^2^2)$2$2)]:real^8) IN {x:real^8 | ~(ring_matrix_det
           complex_ring (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
           (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) = Cx(&0))} /\
           (ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
           (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then
           c else cnj c)):complex^2^2->((B->complex)->complex)^2^2)
           ((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) x) = x) /\
         (!p:real^8. p IN {x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2
           (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
           (complex(x$7,x$8)):complex^2^2) = Cx(&0))} ==> (ring_matrix_map (\c.
           RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
           (infinite_place_embedding (l:B ring) w) then c else cnj
           c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
           (complex((p:real^8)$1,(p:real^8)$2))
           (complex((p:real^8)$3,(p:real^8)$4))
           (complex((p:real^8)$5,(p:real^8)$6))
           (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2) IN
           group_carrier(general_linear_group(infinite_adele_ring (l:B
           ring)):(((B->complex)->complex)^2^2)group) /\ (ring_matrix_map
           (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2) ((ring_matrix_map (\c.
           RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
           (infinite_place_embedding (l:B ring) w) then c else cnj
           c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
           (complex((p:real^8)$1,(p:real^8)$2))
           (complex((p:real^8)$3,(p:real^8)$4))
           (complex((p:real^8)$5,(p:real^8)$6))
           (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)) = (ring_mat2
           (complex((p:real^8)$1,(p:real^8)$2))
           (complex((p:real^8)$3,(p:real^8)$4))
           (complex((p:real^8)$5,(p:real^8)$6))
           (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CR_ARCH_COORD_COMPLEX) THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; CR_CONV_GL2C_IN_CARRIER; homeomorphic_maps] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM; CR_ADELIC_C8_COORDS] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subtopology euclidean {x:real^8 | ~(ring_matrix_det complex_ring
       (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
       (complex(x$7,x$8)):complex^2^2) = Cx(&0))}`; `(general_linear_topology
       complex_ring euclidean:(complex^2^2)topology)`;
       `(general_linear_topology (infinite_adele_ring (l:B ring))
       (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
       `\p:real^8. (ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
       (complex((p:real^8)$3,(p:real^8)$4))
       (complex((p:real^8)$5,(p:real^8)$6))
       (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)`;
      `(ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
        (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then c
        else cnj c)):complex^2^2->((B->complex)->complex)^2^2)`]
        CONTINUOUS_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[CR_ADELIC_GL2C_CHART_CONTINUOUS; o_DEF];
    ALL_TAC] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_8_LOCAL;
              FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> continuous_map ((general_linear_topology (infinite_adele_ring
            (l:B ring)) (infinite_adele_topology
            l):(((B->complex)->complex)^2^2)topology),euclidean)
                (\x:((B->complex)->complex)^2^2. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x)$i$j)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(general_linear_topology (infinite_adele_ring (l:B ring))
       (infinite_adele_topology l):(((B->complex)->complex)^2^2)topology)`;
       `complex_ring`; `euclidean:complex topology`;
      `(ring_matrix_map (\z:(B->complex)->complex. z (infinite_place_embedding
        (l:B ring) w)):((B->complex)->complex)^2^2->complex^2^2)`; `i:num`;
        `j:num`]
     CONTINUOUS_MAP_GENERAL_LINEAR_COMPONENTS) THEN
    ASM_REWRITE_TAC[TOPSPACE_EUCLIDEAN; COMPLEX_RING_CLAUSES; DIMINDEX_2;
                    ETA_AX] THEN
    SIMP_TAC[];
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2;
                GSYM RE_DEF; GSYM IM_DEF] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`1`; `1`] th) THEN MP_TAC(SPECL [`1`; `2`] th) THEN
      MP_TAC(SPECL [`2`; `1`] th) THEN MP_TAC(SPECL [`2`; `2`] th)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]]);;

(* A line of the infinite adeles in the coordinates.                         *)
let CR_ARCH_LINE_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> !(p:real^8) (a:real^8) (t:real).
           ((lambda i0 j0. RESTRICTION (complex_embeddings (l:B ring)) (\e0.
            (((ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
            (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then
            c else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((p:real^8)$1,(p:real^8)$2))
            (complex((p:real^8)$3,(p:real^8)$4))
            (complex((p:real^8)$5,(p:real^8)$6))
            (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):((B->complex)
            ->complex)^2^2)$i0$j0) e0 + Cx(t) * (((ring_matrix_map (\c.
            RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
            (infinite_place_embedding (l:B ring) w) then c else cnj
            c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((a:real^8)$1,(a:real^8)$2))
            (complex((a:real^8)$3,(a:real^8)$4))
            (complex((a:real^8)$5,(a:real^8)$6))
            (complex((a:real^8)$7,(a:real^8)$8)):complex^2^2):((B->complex)
            ->complex)^2^2)$i0$j0) e0)):((B->complex)->complex)^2^2) =
            (ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
            (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then
            c else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((p + t % a:real^8)$1,(p + t % a:real^8)$2)) (complex((p +
            t % a:real^8)$3,(p + t % a:real^8)$4)) (complex((p + t %
            a:real^8)$5,(p + t % a:real^8)$6)) (complex((p + t % a:real^8)$7,(p
            + t % a:real^8)$8)):complex^2^2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_COMPLEX) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_INSERT] THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX;
              RE_CNJ; IM_CNJ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* E3: a test factor of l is a smooth compactly supported function on        *)
(* GL2(C); bi-invariance.                                                    *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_COMPLEX_ROW_ISOMETRY_CNJ = prove
 (`!m:complex^2^2.
     complex_row_isometry m
     ==> complex_row_isometry ((lambda i j. cnj(m$i$j)):complex^2^2)`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  SUBGOAL_THEN
   `((lambda i j. cnj((m:complex^2^2)$i$j)):complex^2^2) =
    ring_mat2 (cnj(m$1$1)) (cnj(m$1$2)) (cnj(m$2$1)) (cnj(m$2$2))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; COMPLEX_NORM_CNJ] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`cnj x`; `cnj y`]) THEN
    REWRITE_TAC[COMPLEX_NORM_CNJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!u v p q:complex.
        norm(u * cnj p + v * cnj q) = norm(cnj u * p + cnj v * q)`
     (fun th -> REWRITE_TAC[th]) THEN
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_NORM_CNJ] THEN
    REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CNJ]]);;

(* The inclusion of a matrix of U(2) lies in the compact subgroup that      *)
(* defines arch_bi_invariant.                                                *)
let CR_ARCH_INCL_ROW_ISOMETRY = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> !u:complex^2^2.
           complex_row_isometry u
           ==> arch_inf_gl_incl_at l w u IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group) /\
               !e. e IN complex_embeddings l
                   ==> complex_row_isometry
                         ((lambda i j. ((arch_inf_gl_incl_at l w u)$i$j) e)
                          :complex^2^2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_EMBEDDINGS_COMPLEX) THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2") o
    MATCH_MP CR_ARCH_COORD_COMPLEX_FACTS) THEN
  X_GEN_TAC `u:complex^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_matrix_det complex_ring (u:complex^2^2) = Cx(&0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `complex_row_isometry (u:complex^2^2)` THEN
    REWRITE_TAC[complex_row_isometry] THEN
    MESON_TAC[COMPLEX_NORM_0; REAL_ARITH `~(&0 = &1)`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "f2" (MP_TAC o SPEC `u:complex^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPONENT; IN_INSERT] THEN
  ASM_SIMP_TAC[CR_ADELIC_COMPLEX_ROW_ISOMETRY_CNJ]);;

(* A matrix over the infinite adeles of l in the coordinates.                *)
let CR_ARCH_MATRIX_COORDS_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> !u:((B->complex)->complex)^2^2.
           (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
           ==> (ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B
            ring)) (\g:B->complex. if g = (infinite_place_embedding (l:B ring)
            w) then c else cnj c)):complex^2^2->((B->complex)->complex)^2^2)
            ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) u) = u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_RING_ISO_COMPLEX) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[CR_ADELIC_C8_COORDS] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
  EXISTS_TAC `infinite_adele_ring (l:B ring)` THEN
  ASM_SIMP_TAC[ring_matrix]);;

let CR_ADELIC_SMOOTH_COMPACT_GL2C_DIRECTIONAL = prove
 (`!(ph:complex^2^2->complex) (a:real^8).
     smooth_compact_gl2c ph
     ==> smooth_compact_gl2c
           (\m. frechet_derivative (\p:real^8. ph (ring_mat2
            (complex((p:real^8)$1,(p:real^8)$2))
            (complex((p:real^8)$3,(p:real^8)$4))
            (complex((p:real^8)$5,(p:real^8)$6))
            (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)) (at
            (vector[Re((m:complex^2^2)$1$1); Im((m:complex^2^2)$1$1);
            Re((m:complex^2^2)$1$2); Im((m:complex^2^2)$1$2);
            Re((m:complex^2^2)$2$1); Im((m:complex^2^2)$2$1);
            Re((m:complex^2^2)$2$2); Im((m:complex^2^2)$2$2)]:real^8)) a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [smooth_compact_gl2c]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real^8->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC `G = \p:real^8. (ph:complex^2^2->complex) (ring_mat2
    (complex((p:real^8)$1,(p:real^8)$2)) (complex((p:real^8)$3,(p:real^8)$4))
    (complex((p:real^8)$5,(p:real^8)$6))
    (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)` THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[CR_ADELIC_C8_COORDS] THEN
  SUBGOAL_THEN
   `!p:real^8. frechet_derivative (G:real^8->complex) (at p) a =
               vsum(1..8) (\i. a$i % higher_partial [i] G p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM DIMINDEX_8_LOCAL] THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_ON_VSUM_UNIV THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_CMUL_UNIV THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_ON_HIGHER_PARTIAL THEN
    ASM_REWRITE_TAC[ALL; DIMINDEX_8_LOCAL];
    EXISTS_TAC `K:real^8->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:real^8` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:real^8. ~(x IN K) ==> (G:real^8->complex) x = vec 0`
    ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN ASM_SIMP_TAC[COMPLEX_VEC_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:real^8->complex`; `(:real^8) DIFF K`]
      HIGHER_PARTIAL_EQ_0_ON_OPEN) THEN
    ASM_SIMP_TAC[GSYM closed; COMPACT_IMP_CLOSED; IN_DIFF; IN_UNIV] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[VECTOR_MUL_RZERO; VSUM_0] THEN REWRITE_TAC[COMPLEX_VEC_0]]);;

let CR_ARCH_TEST_FACTOR_OF_GL2C = prove
 (`!(l:B ring) (w:B->real) (ph:complex^2^2->complex)
    (fa:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\ smooth_compact_gl2c ph /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group) ==> fa x =
       ph((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x))
     ==> is_arch_test_factor l fa /\
         (cbd_real_u2_bi_invariant ph ==> arch_bi_invariant l fa)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_CHART_COMPLEX) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_LINE_COMPLEX) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_MATRIX_COORDS_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "coords") THEN
  DISCH_THEN(LABEL_TAC "line") THEN STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[group_homomorphism; SUBSET;
      FORALL_IN_IMAGE; CONJUNCT2 GENERAL_LINEAR_GROUP] o CONJUNCT1 o
    REWRITE_RULE[group_isomorphisms])
   (STRIP_ASSUME_TAC o REWRITE_RULE[homeomorphic_maps])) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[is_arch_test_factor] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
     [EXISTS_TAC
       `{q | ?ph'. smooth_compact_gl2c ph' /\
                   !x. x IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group)
                       ==> q x = (ph':complex^2^2->complex)((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x)}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `ph:complex^2^2->complex` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `q:((B->complex)->complex)^2^2->complex` THEN
      DISCH_THEN(X_CHOOSE_THEN `ph':complex^2^2->complex`
        STRIP_ASSUME_TAC) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
        EXISTS_TAC `(ph':complex^2^2->complex) o (ring_matrix_map
          (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
          w)):((B->complex)->complex)^2^2->complex^2^2)` THEN
        ASM_SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
          `(general_linear_topology complex_ring
          euclidean:(complex^2^2)topology)` THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_MAP];
        ALL_TAC] THEN
      X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV o
        check (fun th -> free_in `ph':complex^2^2->complex` (concl th))) THEN
      ABBREV_TAC `G = \p:real^8. (ph':complex^2^2->complex) (ring_mat2
        (complex((p:real^8)$1,(p:real^8)$2))
        (complex((p:real^8)$3,(p:real^8)$4))
        (complex((p:real^8)$5,(p:real^8)$6))
        (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)` THEN
      ABBREV_TAC `a:real^8 = (vector[Re(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$1$1); Im(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$1$1); Re(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$1$2); Im(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$1$2); Re(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$2$1); Im(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$2$1); Re(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$2$2); Im(((ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (u:((B->complex)->complex)^2^2):complex^2^2)$2$2)]:real^8)` THEN
      SUBGOAL_THEN
       `!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
         ring)):(((B->complex)->complex)^2^2)group)
            ==> ((\t:real^1.
                    (q:((B->complex)->complex)^2^2->complex)
                    ((lambda i0 j0. RESTRICTION (complex_embeddings (l:B ring))
            (\e0. ((x:((B->complex)->complex)^2^2)$i0$j0) e0 + Cx(drop t) *
            ((u:((B->complex)->complex)^2^2)$i0$j0)
            e0)):((B->complex)->complex)^2^2))
                 has_vector_derivative
                 frechet_derivative (G:real^8->complex) (at
            (vector[Re(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
            Re(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
            Re(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
            Re(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$2);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            x:complex^2^2)$2$2)]:real^8)) a)
                (at (lift(&0)))`
      ASSUME_TAC THENL
       [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
        ABBREV_TAC
         `p:real^8 = (vector[Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$1$1);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$1$1);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$1$2);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$1$2);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$2$1);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$2$1);
           Re(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$2$2);
           Im(((ring_matrix_map (\z:(B->complex)->complex. z
           (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (x:((B->complex)->complex)^2^2):complex^2^2)$2$2)]:real^8)` THEN
        SUBGOAL_THEN
         `(x:((B->complex)->complex)^2^2) = (ring_matrix_map (\c. RESTRICTION
           (complex_embeddings (l:B ring)) (\g:B->complex. if g =
           (infinite_place_embedding (l:B ring) w) then c else cnj
           c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
           (complex((p:real^8)$1,(p:real^8)$2))
           (complex((p:real^8)$3,(p:real^8)$4))
           (complex((p:real^8)$5,(p:real^8)$6))
           (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2) /\
          (u:((B->complex)->complex)^2^2) = (ring_matrix_map (\c. RESTRICTION
            (complex_embeddings (l:B ring)) (\g:B->complex. if g =
            (infinite_place_embedding (l:B ring) w) then c else cnj
            c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((a:real^8)$1,(a:real^8)$2))
            (complex((a:real^8)$3,(a:real^8)$4))
            (complex((a:real^8)$5,(a:real^8)$6))
            (complex((a:real^8)$7,(a:real^8)$8)):complex^2^2)`
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [MAP_EVERY EXPAND_TAC ["p"; "a"] THEN
          REWRITE_TAC[CR_ADELIC_C8_COORDS] THEN CONJ_TAC THEN
          CONV_TAC SYM_CONV THEN USE_THEN "coords" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `(x:((B->complex)->complex)^2^2) IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group)` THEN
          SIMP_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix; DIMINDEX_2] THEN
          DISCH_THEN(MP_TAC o CONJUNCT1) THEN
          REWRITE_TAC[FORALL_2] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
          MP_TAC(ISPEC `i:num` (INST_TYPE [`:2`,`:N`;
            `:((B->complex)->complex)^2`,`:A`] FINITE_INDEX_INRANGE)) THEN
          MP_TAC(ISPEC `j:num` (INST_TYPE [`:2`,`:N`;
            `:(B->complex)->complex`,`:A`] FINITE_INDEX_INRANGE)) THEN
          REWRITE_TAC[DIMINDEX_2] THEN
          ASM_MESON_TAC[ARITH_RULE
           `1 <= k /\ k <= 2 ==> k = 1 \/ k = 2`];
          ALL_TAC] THEN
        USE_THEN "line" (fun th -> REWRITE_TAC[th]) THEN
        MP_TAC(ISPECL [`{x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2
          (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
          (complex(x$7,x$8)):complex^2^2) = Cx(&0))}`; `p:real^8`; `a:real^8`]
          CR_ADELIC_OPEN_LINE) THEN
        REWRITE_TAC[CR_ADELIC_OPEN_GL2C_COORDS] THEN ANTS_TAC THENL
         [EXPAND_TAC "p" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
        MAP_EVERY EXISTS_TAC
         [`\t:real^1. (G:real^8->complex)(p + drop t % a)`; `d:real`] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [X_GEN_TAC `t:real^1` THEN
          REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO] THEN
          DISCH_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN ASM_REWRITE_TAC[] THEN
          DISCH_TAC THEN EXPAND_TAC "G" THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_LINE THEN
          MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
          EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE]; ALL_TAC] THEN
      EXISTS_TAC
       `\m:complex^2^2. frechet_derivative (G:real^8->complex)
                          (at (vector[Re((m:complex^2^2)$1$1);
            Im((m:complex^2^2)$1$1); Re((m:complex^2^2)$1$2);
            Im((m:complex^2^2)$1$2); Re((m:complex^2^2)$2$1);
            Im((m:complex^2^2)$2$1); Re((m:complex^2^2)$2$2);
            Im((m:complex^2^2)$2$2)]:real^8)) a` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "G" THEN
        MATCH_MP_TAC CR_ADELIC_SMOOTH_COMPACT_GL2C_DIRECTIONAL THEN
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[]];
      EXISTS_TAC
       `IMAGE (ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
         (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then c
         else cnj c)):complex^2^2->((B->complex)->complex)^2^2)
         ((general_linear_topology complex_ring
         euclidean:(complex^2^2)topology) closure_of {y |
         ~((ph:complex^2^2->complex) y = vec 0)})`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
         complex_ring euclidean:(complex^2^2)topology)` THEN
        ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[CR_SMOOTH_COMPACT_GL2C_CONTINUOUS_MAP];
        X_GEN_TAC `g:((B->complex)->complex)^2^2` THEN STRIP_TAC THEN
        ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
        DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        EXISTS_TAC `(ring_matrix_map (\z:(B->complex)->complex. z
          (infinite_place_embedding (l:B ring)
          w)):((B->complex)->complex)^2^2->complex^2^2)
          (g:((B->complex)->complex)^2^2)` THEN
        ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_OF_SUBSET_INTER) THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM; COMPLEX_VEC_0;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
        ASM_SIMP_TAC[]]];
    REWRITE_TAC[cbd_real_u2_bi_invariant; arch_bi_invariant] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`g:((B->complex)->complex)^2^2`; `m1:((B->complex)->complex)^2^2`;
      `m2:((B->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_EMBEDDINGS_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)]) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM INFINITE_ADELE_MATRIX_LAMBDA_EVAL] THEN
    ASM_SIMP_TAC[IN_INSERT]]);;

(* The partial derivatives, in the coordinates real^8, of a member of a     *)
(* family of functions on GL2 of the infinite adeles of l that is closed     *)
(* under the directional derivatives of is_arch_test_factor.                 *)
let CR_ARCH_FAMILY_PARTIALS = prove
 (`!(l:B ring) (w:B->real)
    (d:(((B->complex)->complex)^2^2->complex)->bool)
    (q:((B->complex)->complex)^2^2->complex) (g:real^8->complex).
     (number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {})
       /\
     (!q. q IN d
          ==> continuous_map ((general_linear_topology (infinite_adele_ring
            (l:B ring)) (infinite_adele_topology
            l):(((B->complex)->complex)^2^2)topology),euclidean) q /\
              !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                  ==> (!x. x IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group)
                           ==> (\t:real^1. q ((lambda i0 j0. RESTRICTION
            (complex_embeddings (l:B ring)) (\e0.
            ((x:((B->complex)->complex)^2^2)$i0$j0) e0 + Cx(drop t) *
            ((u:((B->complex)->complex)^2^2)$i0$j0)
            e0)):((B->complex)->complex)^2^2))
                               differentiable (at (lift(&0)))) /\
                      (\x. vector_derivative
                             (\t:real^1. q ((lambda i0 j0. RESTRICTION
            (complex_embeddings (l:B ring)) (\e0.
            ((x:((B->complex)->complex)^2^2)$i0$j0) e0 + Cx(drop t) *
            ((u:((B->complex)->complex)^2^2)$i0$j0)
            e0)):((B->complex)->complex)^2^2))
                             (at (lift(&0)))) IN d) /\
     q IN d /\ (!p. p IN {x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2
       (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
       (complex(x$7,x$8)):complex^2^2) = Cx(&0))} ==> g p = q((ring_matrix_map
       (\c. RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
       (infinite_place_embedding (l:B ring) w) then c else cnj
       c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
       (complex((p:real^8)$1,(p:real^8)$2))
       (complex((p:real^8)$3,(p:real^8)$4))
       (complex((p:real^8)$5,(p:real^8)$6))
       (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)))
     ==> ?gi:num->real^8->complex.
           (!i. 1 <= i /\ i <= 8
                ==> ?qi. qi IN d /\
                         !p. p IN {x:real^8 | ~(ring_matrix_det complex_ring
            (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
            (complex(x$7,x$8)):complex^2^2) = Cx(&0))} ==> gi i p =
            qi((ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B
            ring)) (\g:B->complex. if g = (infinite_place_embedding (l:B ring)
            w) then c else cnj c)):complex^2^2->((B->complex)->complex)^2^2)
            (ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
            (complex((p:real^8)$3,(p:real^8)$4))
            (complex((p:real^8)$5,(p:real^8)$6))
            (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2))) /\
           (!p. p IN {x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2
            (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
            (complex(x$7,x$8)):complex^2^2) = Cx(&0))}
                ==> (g has_derivative
                     (\h. vsum (1..8) (\i. h$i % gi i p))) (at p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fam")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g")))) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_CHART_COMPLEX) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_LINE_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "line") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch1") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ch4")))) THEN
  (* the entries of the matrices of the chart *)
  SUBGOAL_THEN
   `!(a:real^8) i j.
      ((ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
        (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then c
        else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
        (complex((a:real^8)$1,(a:real^8)$2))
        (complex((a:real^8)$3,(a:real^8)$4))
        (complex((a:real^8)$5,(a:real^8)$6))
        (complex((a:real^8)$7,(a:real^8)$8)):complex^2^2))$i$j IN
        ring_carrier(infinite_adele_ring (l:B ring))`
  (LABEL_TAC "ent") THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->real`]
      CR_ARCH_RING_ISO_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN REPEAT GEN_TAC THEN
    MP_TAC(ISPEC `i:num` (INST_TYPE [`:2`,`:N`;
      `:((B->complex)->complex)^2`,`:A`] FINITE_INDEX_INRANGE)) THEN
    MP_TAC(ISPEC `j:num` (INST_TYPE [`:2`,`:N`;
      `:(B->complex)->complex`,`:A`] FINITE_INDEX_INRANGE)) THEN
    REWRITE_TAC[DIMINDEX_2] THEN
    DISCH_THEN(X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(i' = 1 \/ i' = 2) /\ (j' = 1 \/ j' = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  (* the derivatives of q along the coordinate directions *)
  ABBREV_TAC
   `qd = \i:num. \z:((B->complex)->complex)^2^2.
            vector_derivative
              (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
                 ((lambda i0 j0. RESTRICTION (complex_embeddings (l:B ring))
            (\e0. ((z:((B->complex)->complex)^2^2)$i0$j0) e0 + Cx(drop t) *
            (((ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
            (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then
            c else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((basis i:real^8)$1,(basis i:real^8)$2)) (complex((basis
            i:real^8)$3,(basis i:real^8)$4)) (complex((basis i:real^8)$5,(basis
            i:real^8)$6)) (complex((basis i:real^8)$7,(basis
            i:real^8)$8)):complex^2^2):((B->complex)->complex)^2^2)$i0$j0)
            e0)):((B->complex)->complex)^2^2))
              (at (lift(&0)))` THEN
  SUBGOAL_THEN
   `!i:num.
      (qd i:((B->complex)->complex)^2^2->complex) IN d /\
      !x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group)
          ==> ((\t:real^1. (q:((B->complex)->complex)^2^2->complex)
                  ((lambda i0 j0. RESTRICTION (complex_embeddings (l:B ring))
            (\e0. ((x:((B->complex)->complex)^2^2)$i0$j0) e0 + Cx(drop t) *
            (((ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
            (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then
            c else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((basis i:real^8)$1,(basis i:real^8)$2)) (complex((basis
            i:real^8)$3,(basis i:real^8)$4)) (complex((basis i:real^8)$5,(basis
            i:real^8)$6)) (complex((basis i:real^8)$7,(basis
            i:real^8)$8)):complex^2^2):((B->complex)->complex)^2^2)$i0$j0)
            e0)):((B->complex)->complex)^2^2))
               has_vector_derivative qd i x) (at (lift(&0)))`
  (LABEL_TAC "qd") THENL
   [GEN_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC
     `q:((B->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(ring_matrix_map (\c. RESTRICTION
      (complex_embeddings (l:B ring)) (\g:B->complex. if g =
      (infinite_place_embedding (l:B ring) w) then c else cnj
      c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2 (complex((basis
      i:real^8)$1,(basis i:real^8)$2)) (complex((basis i:real^8)$3,(basis
      i:real^8)$4)) (complex((basis i:real^8)$5,(basis i:real^8)$6))
      (complex((basis i:real^8)$7,(basis i:real^8)$8)):complex^2^2)` o
      CONJUNCT2) THEN
    ANTS_TAC THENL
     [USE_THEN "ent" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    EXPAND_TAC "qd" THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\i:num. \p:real^8.
       (qd:num->((B->complex)->complex)^2^2->complex) i ((ring_matrix_map (\c.
         RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
         (infinite_place_embedding (l:B ring) w) then c else cnj
         c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
         (complex((p:real^8)$1,(p:real^8)$2))
         (complex((p:real^8)$3,(p:real^8)$4))
         (complex((p:real^8)$5,(p:real^8)$6))
         (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    EXISTS_TAC `(qd:num->((B->complex)->complex)^2^2->complex) i` THEN
    USE_THEN "qd" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:real^8->complex`;
    `\i:num. \p:real^8.
       (qd:num->((B->complex)->complex)^2^2->complex) i ((ring_matrix_map (\c.
         RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
         (infinite_place_embedding (l:B ring) w) then c else cnj
         c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
         (complex((p:real^8)$1,(p:real^8)$2))
         (complex((p:real^8)$3,(p:real^8)$4))
         (complex((p:real^8)$5,(p:real^8)$6))
         (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2))`;
    `{x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2 (complex(x$1,x$2))
      (complex(x$3,x$4)) (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2) =
      Cx(&0))}`] CR_ADELIC_HAS_DERIVATIVE_CONTINUOUS_PARTIALS) THEN
  REWRITE_TAC[DIMINDEX_8_LOCAL; CR_ADELIC_OPEN_GL2C_COORDS] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `p:real^8`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`{x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2
      (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
      (complex(x$7,x$8)):complex^2^2) = Cx(&0))}`; `p:real^8`; `basis
      i:real^8`]
      CR_ADELIC_OPEN_LINE) THEN
    ASM_REWRITE_TAC[CR_ADELIC_OPEN_GL2C_COORDS] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[GSYM LIFT_NUM] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC
     [`\t:real^1. (q:((B->complex)->complex)^2^2->complex)
          ((lambda i0 j0. RESTRICTION (complex_embeddings (l:B ring)) (\e0.
            (((ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
            (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then
            c else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((p:real^8)$1,(p:real^8)$2))
            (complex((p:real^8)$3,(p:real^8)$4))
            (complex((p:real^8)$5,(p:real^8)$6))
            (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2):((B->complex)
            ->complex)^2^2)$i0$j0) e0 + Cx(drop t) * (((ring_matrix_map (\c.
            RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
            (infinite_place_embedding (l:B ring) w) then c else cnj
            c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((basis i:real^8)$1,(basis i:real^8)$2)) (complex((basis
            i:real^8)$3,(basis i:real^8)$4)) (complex((basis i:real^8)$5,(basis
            i:real^8)$6)) (complex((basis i:real^8)$7,(basis
            i:real^8)$8)):complex^2^2):((B->complex)->complex)^2^2)$i0$j0)
            e0)):((B->complex)->complex)^2^2)`; `e:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN
      REWRITE_TAC[dist; NORM_1; DROP_SUB; LIFT_DROP; REAL_SUB_RZERO] THEN
      DISCH_TAC THEN
      USE_THEN "line" (fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "g" MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "qd" (MP_TAC o SPEC `(ring_matrix_map (\c. RESTRICTION
        (complex_embeddings (l:B ring)) (\g:B->complex. if g =
        (infinite_place_embedding (l:B ring) w) then c else cnj
        c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
        (complex((p:real^8)$1,(p:real^8)$2))
        (complex((p:real^8)$3,(p:real^8)$4))
        (complex((p:real^8)$5,(p:real^8)$6))
        (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)` o CONJUNCT2 o SPEC
        `i:num`) THEN
      USE_THEN "ch4" (MP_TAC o SPEC `p:real^8`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "line" (fun th -> REWRITE_TAC[th])];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN] THEN
    MP_TAC(ISPECL
     [`subtopology euclidean {x:real^8 | ~(ring_matrix_det complex_ring
       (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
       (complex(x$7,x$8)):complex^2^2) = Cx(&0))}`; `(general_linear_topology
       (infinite_adele_ring (l:B ring)) (infinite_adele_topology
       l):(((B->complex)->complex)^2^2)topology)`; `euclidean:complex
       topology`;
      `\p:real^8. (ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B
        ring)) (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w)
        then c else cnj c)):complex^2^2->((B->complex)->complex)^2^2)
        (ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
        (complex((p:real^8)$3,(p:real^8)$4))
        (complex((p:real^8)$5,(p:real^8)$6))
        (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)`;
      `(qd:num->((B->complex)->complex)^2^2->complex) i`]
     CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ch1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fam" (MP_TAC o SPEC
     `(qd:num->((B->complex)->complex)^2^2->complex) i`) THEN
    ANTS_TAC THENL
     [USE_THEN "qd" (fun th -> REWRITE_TAC[th]); SIMP_TAC[]]]);;

(* E3: from a test factor of l to a smooth compactly supported function on   *)
(* GL2(C) (the family of the test factor gives continuous partials).         *)
let CR_ARCH_TEST_FACTOR_COMPLEX = prove
 (`!(l:B ring) (w:B->real) (phia:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\ is_arch_test_factor l phia
     ==> smooth_compact_gl2c (\c:complex^2^2. if ring_matrix_det complex_ring c
       = Cx(&0) then Cx(&0) else phia(arch_inf_gl_incl_at (l:B ring) w c)) /\
         (arch_bi_invariant l phia ==> cbd_real_u2_bi_invariant
           (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then
           Cx(&0) else phia(arch_inf_gl_incl_at (l:B ring) w c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_CHART_COMPLEX) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_LINE_COMPLEX) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX_FACTS) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_INF_GL_INCL_AT_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "incl") THEN
  USE_THEN "incl" (fun incl ->
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (LABEL_TAC "f2") o
               REWRITE_RULE[incl])) THEN
  DISCH_THEN(LABEL_TAC "line") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ch1") (CONJUNCTS_THEN2
   (LABEL_TAC "ch2") (CONJUNCTS_THEN2 (LABEL_TAC "ch3")
     (LABEL_TAC "ch4")))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* bi-invariance *)
    REWRITE_TAC[cbd_real_u2_bi_invariant; arch_bi_invariant] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`k1:complex^2^2`; `k2:complex^2^2`; `x:complex^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_INCL_ROW_ISOMETRY) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `k1:complex^2^2` th) THEN
                         MP_TAC(SPEC `k2:complex^2^2` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_det complex_ring
        (ring_matrix_mul complex_ring
           (ring_matrix_mul complex_ring (k1:complex^2^2) (x:complex^2^2))
           (k2:complex^2^2)) =
      ring_matrix_det complex_ring k1 * ring_matrix_det complex_ring x *
      ring_matrix_det complex_ring k2`
    ASSUME_TAC THENL
     [SIMP_TAC[RING_MATRIX_DET_MUL; ring_matrix; COMPLEX_RING_CLAUSES;
               IN_UNIV; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_matrix_det complex_ring (k1:complex^2^2) = Cx(&0)) /\
      ~(ring_matrix_det complex_ring (k2:complex^2^2) = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `complex_row_isometry (k1:complex^2^2)` THEN
      UNDISCH_TAC `complex_row_isometry (k2:complex^2^2)` THEN
      REWRITE_TAC[complex_row_isometry] THEN
      MESON_TAC[COMPLEX_NORM_0; REAL_ARITH `~(&0 = &1)`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
       (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then c
       else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_matrix_mul
       complex_ring
            (ring_matrix_mul complex_ring (k1:complex^2^2) (x:complex^2^2))
            (k2:complex^2^2)) =
      ring_matrix_mul (infinite_adele_ring l)
        (ring_matrix_mul (infinite_adele_ring l) ((ring_matrix_map (\c.
          RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
          (infinite_place_embedding (l:B ring) w) then c else cnj
          c)):complex^2^2->((B->complex)->complex)^2^2) k1) ((ring_matrix_map
          (\c. RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g
          = (infinite_place_embedding (l:B ring) w) then c else cnj
          c)):complex^2^2->((B->complex)->complex)^2^2) x)) ((ring_matrix_map
          (\c. RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g
          = (infinite_place_embedding (l:B ring) w) then c else cnj
          c)):complex^2^2->((B->complex)->complex)^2^2) k2)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_RING_ISO_COMPLEX) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun th ->
        SIMP_TAC[MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_MAP_MUL)
                   th;
                 ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]);
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "f2" (MP_TAC o SPEC `x:complex^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]] THEN
  (* smoothness and support *)
  UNDISCH_TAC `is_arch_test_factor (l:B ring) phia` THEN
  REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:(((B->complex)->complex)^2^2->complex)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fam")))
   (X_CHOOSE_THEN `c0:((B->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC))
     THEN
  REWRITE_TAC[smooth_compact_gl2c] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  USE_THEN "incl" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
    EXISTS_TAC
     `\p:real^8. (phia:((B->complex)->complex)^2^2->complex) ((ring_matrix_map
       (\c. RESTRICTION (complex_embeddings (l:B ring)) (\g:B->complex. if g =
       (infinite_place_embedding (l:B ring) w) then c else cnj
       c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
       (complex((p:real^8)$1,(p:real^8)$2))
       (complex((p:real^8)$3,(p:real^8)$4))
       (complex((p:real^8)$5,(p:real^8)$6))
       (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2))` THEN
    REWRITE_TAC[CR_ADELIC_OPEN_GL2C_COORDS; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_OPEN THEN
    EXISTS_TAC
     `\g:real^8->complex.
        ?q. q IN (d:(((B->complex)->complex)^2^2->complex)->bool) /\
            !p. p IN {x:real^8 | ~(ring_matrix_det complex_ring (ring_mat2
            (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
            (complex(x$7,x$8)):complex^2^2) = Cx(&0))} ==> g p =
            q((ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B ring))
            (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w) then
            c else cnj c)):complex^2^2->((B->complex)->complex)^2^2) (ring_mat2
            (complex((p:real^8)$1,(p:real^8)$2))
            (complex((p:real^8)$3,(p:real^8)$4))
            (complex((p:real^8)$5,(p:real^8)$6))
            (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2))` THEN
    REWRITE_TAC[CR_ADELIC_OPEN_GL2C_COORDS; DIMINDEX_8_LOCAL] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `phia:((B->complex)->complex)^2^2->complex` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `g:real^8->complex` THEN
      DISCH_THEN(X_CHOOSE_THEN `q:((B->complex)->complex)^2^2->complex`
        STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`l:B ring`; `w:B->real`;
        `d:(((B->complex)->complex)^2^2->complex)->bool`;
        `q:((B->complex)->complex)^2^2->complex`; `g:real^8->complex`]
       CR_ARCH_FAMILY_PARTIALS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_REWRITE_TAC[]);
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `gi:num->real^8->complex`
        (ASSUME_TAC o CONJUNCT2)) THEN
      MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON THEN
      X_GEN_TAC `p:real^8` THEN DISCH_TAC THEN
      REWRITE_TAC[differentiable] THEN
      EXISTS_TAC
       `\h:real^8. vsum (1..8)
                     (\i. h$i % (gi:num->real^8->complex) i p)` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`g:real^8->complex`; `i:num`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `q:((B->complex)->complex)^2^2->complex`
          STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`l:B ring`; `w:B->real`;
        `d:(((B->complex)->complex)^2^2->complex)->bool`;
        `q:((B->complex)->complex)^2^2->complex`; `g:real^8->complex`]
       CR_ARCH_FAMILY_PARTIALS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_REWRITE_TAC[]);
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `gi:num->real^8->complex`
        (CONJUNCTS_THEN2 (MP_TAC o SPEC `i:num`) (LABEL_TAC "der"))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `qi:((B->complex)->complex)^2^2->complex`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(gi:num->real^8->complex) i` THEN CONJ_TAC THENL
       [EXISTS_TAC `qi:((B->complex)->complex)^2^2->complex` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `p:real^8` THEN DISCH_TAC THEN
      USE_THEN "der" (MP_TAC o SPEC `p:real^8`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `vsum (1..8)
          (\j. if j = i then (gi:num->real^8->complex) i p else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN
        STRIP_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`i:num`; `j:num`]
          (INST_TYPE [`:8`,`:N`] BASIS_COMPONENT)) THEN
        ASM_REWRITE_TAC[DIMINDEX_8_LOCAL] THEN DISCH_THEN SUBST1_TAC THEN
        COND_CASES_TAC THEN
        ASM_REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LZERO];
        REWRITE_TAC[VSUM_DELTA; IN_NUMSEG] THEN ASM_REWRITE_TAC[]]];
    (* the support *)
    EXISTS_TAC
     `IMAGE (\x:((B->complex)->complex)^2^2. (vector[Re(((ring_matrix_map
       (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
       Im(((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
       Re(((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
       Im(((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
       Re(((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
       Im(((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
       Re(((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$2);
       Im(((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2)
       x:complex^2^2)$2$2)]:real^8)) c0` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM COMPACT_IN_EUCLIDEAN] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `(general_linear_topology
        (infinite_adele_ring (l:B ring)) (infinite_adele_topology
        l):(((B->complex)->complex)^2^2)topology)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `z:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(z:((B->complex)->complex)^2^2) IN
        group_carrier(general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group)` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
        REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ch3" (MP_TAC o SPEC `z:((B->complex)->complex)^2^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `p:real^8` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `(p:real^8) IN {x:real^8 | ~(ring_matrix_det complex_ring
        (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4)) (complex(x$5,x$6))
        (complex(x$7,x$8)):complex^2^2) = Cx(&0))}` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      USE_THEN "ch4" (MP_TAC o SPEC `p:real^8`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~((p:real^8) IN
          IMAGE (\x:((B->complex)->complex)^2^2. (vector[Re(((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$1);
            Re(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$1$2);
            Re(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$1);
            Re(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x:complex^2^2)$2$2);
            Im(((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            x:complex^2^2)$2$2)]:real^8)) c0)` THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(ring_matrix_map (\c. RESTRICTION (complex_embeddings (l:B
        ring)) (\g:B->complex. if g = (infinite_place_embedding (l:B ring) w)
        then c else cnj c)):complex^2^2->((B->complex)->complex)^2^2)
        (ring_mat2 (complex((p:real^8)$1,(p:real^8)$2))
        (complex((p:real^8)$3,(p:real^8)$4))
        (complex((p:real^8)$5,(p:real^8)$6))
        (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)` THEN
      ASM_REWRITE_TAC[CR_ADELIC_C8_COORDS]]]);;

(* ------------------------------------------------------------------------- *)
(* E4. K-types: a function of so2_bi_weight n on GL2(R), read on GL2 of the  *)
(* infinite adeles of a field with one real place, is bi-finite of the type  *)
(* "weight -n at the real places"; sums; sets of weights.                    *)
(* ------------------------------------------------------------------------- *)

(* The matrices of arch_row_isometry0 at a real place are the rotations.     *)
let CR_ADELIC_REAL_ROW_ISOMETRY0_ROTATION = prove
 (`!m:complex^2^2.
     (!i j. real(m$i$j)) /\ complex_row_isometry m /\
     ring_matrix_det complex_ring m = Cx(&1)
     ==> ?t. m = ring_mat2 (Cx(cos t)) (Cx(sin t)) (Cx(--(sin t)))
                           (Cx(cos t))`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_MATRIX2_REAL_ENTRIES] THEN
  REWRITE_TAC[REAL] THEN STRIP_TAC THEN
  MAP_EVERY ABBREV_TAC
   [`a = Re((m:complex^2^2)$1$1)`; `b = Re((m:complex^2^2)$1$2)`;
    `c = Re((m:complex^2^2)$2$1)`; `d = Re((m:complex^2^2)$2$2)`] THEN
  SUBGOAL_THEN `m:complex^2^2 = ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)`
  SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_matrix_det complex_ring (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)) =
    Cx(&1)` THEN
  UNDISCH_TAC
   `complex_row_isometry (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d))` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; CX_INJ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&0)`] th) THEN
    MP_TAC(SPECL [`Cx(&0)`; `Cx(&1)`] th) THEN
    MP_TAC(SPECL [`Cx(&1)`; `Cx(&1)`] th)) THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_LID; REAL_ADD_RID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(d - a) pow 2 + (b + c) pow 2 = &0` MP_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  REWRITE_TAC[REAL_SOS_EQ_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d:real = a /\ c = --b` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`] SINCOS_TOTAL_2PI) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The weight characters at the rotations.                                   *)
let CR_ARCH_WEIGHT_CHAR_REAL_ROTATION = prove
 (`!(n:num) (t:real).
     arch_weight_char_real (-- &n)
       (ring_mat2 (Cx(cos t)) (Cx(sin t)) (Cx(--(sin t))) (Cx(cos t))) =
     cexp(--(ii * Cx(&n * t))) /\
     arch_weight_char_real (-- &n)
       (ring_mat2 (Cx(cos t)) (--Cx(sin t)) (--Cx(--(sin t))) (Cx(cos t))) =
     cexp(ii * Cx(&n * t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_weight_char_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; RE_CX; RE_NEG] THEN
  SUBGOAL_THEN
   `complex(cos t,sin t) = cexp(ii * Cx t) /\
    complex(cos t,--(sin t)) = cexp(--(ii * Cx t))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[COMPLEX_RING `--(ii * z) = ii * --z`; GSYM CX_NEG] THEN
    REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_NEG; SIN_NEG] THEN
    REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[INT_NEG_0; INT_LE_REFL; NUM_OF_INT_OF_NUM; complex_pow;
                    REAL_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&0:int <= -- &n)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_NOT_LE; INT_ARITH `-- x:int < &0 <=> &0 < x`] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_NEG_NEG; NUM_OF_INT_OF_NUM; GSYM CEXP_N; GSYM CEXP_NEG;
                  CX_MUL] THEN
  CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

(* Sums in a complex function span.                                          *)
let CR_ADELIC_COMPLEX_FUNCTION_SPAN_ADD = prove
 (`!(s:(X->complex)->bool) f g.
     f IN complex_function_span s /\ g IN complex_function_span s
     ==> (\x. f x + g x) IN complex_function_span s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:(X->complex)->bool`; `2`; `\i:num. Cx(&1)`;
                 `\i:num. if i = 1 then (f:X->complex) else g`]
    COMPLEX_FUNCTION_SPAN_VSUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; VSUM_2; COMPLEX_MUL_LID] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* The cut submodules are monotone in the list of types.                     *)
let CR_ARCH_FACTOR_CUT_SUBMODULE_MONO = prove
 (`!(k:A ring) card rep card' rep'.
     (!w i. w IN infinite_places k /\ i < card w
            ==> ?i'. i' < card' w /\ rep' w i' = rep w i)
     ==> arch_factor_cut_submodule k (card,rep) SUBSET
         arch_factor_cut_submodule k (card',rep')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `f:((A->complex)->complex)^2^2->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real`) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`f:((A->complex)->complex)^2^2->complex`,
           `f:((A->complex)->complex)^2^2->complex`) THEN
  REWRITE_TAC[GSYM SUBSET; GSYM COMPLEX_FUNCTION_SPAN_SUBSET_SPAN] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\i. arch_factor_type_submodule_at (k:A ring) w
                         (rep' w i)) {i:num | i < card' w})` THEN
  REWRITE_TAC[COMPLEX_FUNCTION_SPAN_SUPERSET] THEN
  REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

let CR_ARCH_KTYPE_ADD = prove
 (`!(k:A ring) tys (fa:((A->complex)->complex)^2^2->complex) ga.
     is_arch_factor_bi_finite k tys fa /\ is_arch_factor_bi_finite k tys ga
     ==> is_arch_factor_bi_finite k tys (\x. fa x + ga x)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_factor_dual_cut_submodule;
              arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
     ring)):(((A->complex)->complex)^2^2)group)
         then (fa:((A->complex)->complex)^2^2->complex)
                (group_inv (general_linear_group (infinite_adele_ring k)) x) +
              ga(group_inv (general_linear_group (infinite_adele_ring k)) x)
         else Cx(&0)) =
    (\x. (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring
      (k:A ring)):(((A->complex)->complex)^2^2)group)
              then fa(group_inv
                        (general_linear_group (infinite_adele_ring k)) x)
              else Cx(&0)) x +
         (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring
           (k:A ring)):(((A->complex)->complex)^2^2)group)
              then ga(group_inv
                        (general_linear_group (infinite_adele_ring k)) x)
              else Cx(&0)) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_ADD_LID] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CR_ADELIC_COMPLEX_FUNCTION_SPAN_ADD THEN ASM_SIMP_TAC[ETA_AX]);;

let CR_ARCH_KTYPE_WEIGHTS = prove
 (`!(k:A ring) (v:A->real) (ws:int->bool) (n:int)
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ FINITE ws /\ n IN ws /\
     is_arch_factor_bi_finite k (arch_type_of_char (\(u0:A->real)
       (m0:complex^2^2). if u0 IN real_infinite_places (k:A ring) then
       arch_weight_char_real (n) m0 else Cx(&1))) fa
     ==> is_arch_factor_bi_finite k (arch_type_weights k ws) fa`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char; arch_type_weights;
              arch_factor_dual_cut_submodule] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?i. i < CARD(ws:int->bool) /\ EL i (list_of_set ws) = n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`list_of_set (ws:int->bool)`; `n:int`] MEM_EXISTS_EL) THEN
    ASM_SIMP_TAC[MEM_LIST_OF_SET; LENGTH_LIST_OF_SET] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:Z) IN s ==> x IN t`) THEN
    MATCH_MP_TAC CR_ARCH_FACTOR_CUT_SUBMODULE_MONO THEN
    ASM_REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC));;

(* A function of so2_bi_weight n, read on the infinite adeles.               *)
let CR_ARCH_KTYPE_OF_WEIGHT = prove
 (`!(k:A ring) (v:A->real) (n:num) (f:real^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ so2_bi_weight n f /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> fa x = f((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x)) /\
     (!x. ~(x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)) ==> fa x = Cx(&0))
     ==> is_arch_factor_bi_finite k (arch_type_of_char (\(u0:A->real)
       (m0:complex^2^2). if u0 IN real_infinite_places (k:A ring) then
       arch_weight_char_real (-- &n) m0 else Cx(&1))) fa`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "wt" o GEN_REWRITE_RULE I [so2_bi_weight])
     (CONJUNCTS_THEN2 (LABEL_TAC "fa") (LABEL_TAC "fa0")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_COORD_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_isomorphisms] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              GENERAL_LINEAR_GROUP_REAL_RING; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "hom" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_INF_GL_INCL_AT_REAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_EMBEDDINGS_REAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "incl") THEN
  ABBREV_TAC `G = general_linear_group (infinite_adele_ring (k:A ring)):
                  (((A->complex)->complex)^2^2)group` THEN
  (* the rotations in the group of the infinite adeles *)
  SUBGOAL_THEN
   `!c:complex^2^2. c IN arch_row_isometry0 k (v:A->real)
       ==> ?t. c = ring_mat2 (Cx(cos t)) (Cx(sin t)) (Cx(--(sin t)))
                             (Cx(cos t)) /\
               arch_inf_gl_incl_at k v c IN group_carrier G /\
               (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) (arch_inf_gl_incl_at k
            v c) =
               ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)`
  (LABEL_TAC "rot") THENL
   [X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `c:complex^2^2`]
      ARCH_ROW_ISOMETRY0_INCL_IN_GL) THEN
    ASM_REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN
    MP_TAC(SPEC `c:complex^2^2` CR_ADELIC_REAL_ROW_ISOMETRY0_ROTATION) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(c:complex^2^2) IN arch_row_isometry0 k (v:A->real)` THEN
      ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:real` THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "incl" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_SING; RE_CX];
    ALL_TAC] THEN
  REMOVE_THEN "incl" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!g:real^2^2. ring_mat2 (cos(&0)) (sin(&0)) (--(sin(&0))) (cos(&0)) ** g =
                 g /\
                 g ** ring_mat2 (cos(&0)) (sin(&0)) (--(sin(&0))) (cos(&0)) =
                 g`
  (LABEL_TAC "r0") THENL
   [GEN_TAC THEN REWRITE_TAC[SIN_0; COS_0; REAL_NEG_0] THEN
    SIMP_TAC[CART_EQ; matrix_mul; LAMBDA_BETA; DIMINDEX_2; FORALL_2; SUM_2;
             RING_MAT2_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the two transformation rules under a rotation *)
  SUBGOAL_THEN
   `!(c:complex^2^2) (x:((A->complex)->complex)^2^2).
      c IN arch_row_isometry0 k (v:A->real) /\ x IN group_carrier G
      ==> ring_matrix_mul (infinite_adele_ring k) x
            (arch_inf_gl_incl_at k v c) IN group_carrier G /\
          (fa:((A->complex)->complex)^2^2->complex)
            (ring_matrix_mul (infinite_adele_ring k) x
               (arch_inf_gl_incl_at k v c)) =
          arch_weight_char_real (-- &n)
            (ring_mat2 (c$2$2) (--(c$1$2)) (--(c$2$1)) (c$1$1)) * fa x /\
          fa(group_inv G
               (ring_matrix_mul (infinite_adele_ring k) x
                  (arch_inf_gl_incl_at k v c))) =
          arch_weight_char_real (-- &n) c * fa(group_inv G x)`
  (LABEL_TAC "tr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "rot" (MP_TAC o SPEC `c:complex^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `c:complex^2^2`)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT;
                CR_ARCH_WEIGHT_CHAR_REAL_ROTATION] THEN
    ABBREV_TAC
     `y = arch_inf_gl_incl_at (k:A ring) v
            (ring_mat2 (Cx(cos t)) (Cx(sin t)) (Cx(--(sin t)))
                       (Cx(cos t)))` THEN
    SUBGOAL_THEN
     `ring_matrix_mul (infinite_adele_ring (k:A ring)) x
        (y:((A->complex)->complex)^2^2) =
      group_mul G x y`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G x y IN group_carrier G /\
      group_inv G (group_mul G x (y:((A->complex)->complex)^2^2)) IN
      group_carrier G /\
      group_inv G x IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "fa" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "hom" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "wt" (MP_TAC o SPECL
       [`&0`; `t:real`; `(ring_matrix_map (\z:(A->complex)->complex. Re(z
         (infinite_place_embedding (k:A ring)
         v))):((A->complex)->complex)^2^2->real^2^2)
         (x:((A->complex)->complex)^2^2)`]) THEN
      USE_THEN "r0" (fun th -> REWRITE_TAC[th; REAL_ADD_LID]);
      SUBGOAL_THEN
       `group_inv G (x:((A->complex)->complex)^2^2) =
        group_mul G y (group_inv G (group_mul G x y))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_RINV; GROUP_MUL_LID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (y:((A->complex)->complex)^2^2)
          (group_inv G (group_mul G x y)) IN group_carrier G`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      USE_THEN "fa" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "hom" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "wt" (MP_TAC o SPECL
       [`t:real`; `&0`;
        `(ring_matrix_map (\z:(A->complex)->complex. Re(z
          (infinite_place_embedding (k:A ring)
          v))):((A->complex)->complex)^2^2->real^2^2) (group_inv G
               (group_mul G (x:((A->complex)->complex)^2^2) y))`]) THEN
      USE_THEN "r0" (fun th -> REWRITE_TAC[th; REAL_ADD_RID]) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CEXP_ADD; COMPLEX_ADD_LINV;
                  CEXP_0; COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char;
              arch_factor_dual_cut_submodule; arch_factor_cut_submodule;
              arch_rep_dual; arch_factor_type_submodule_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; SING_GSPEC; IMAGE_CLAUSES;
              UNIONS_1] THEN
  CONJ_TAC THEN
  TRY(CONJ_TAC THENL
       [USE_THEN "fa0" (fun th -> SIMP_TAC[th]) THEN NO_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THENL
   [EXISTS_TAC
     `\j:num. \x. if x IN group_carrier G
                  then (fa:((A->complex)->complex)^2^2->complex)
                         (group_inv G x)
                  else Cx(&0)`;
    EXISTS_TAC `\j:num. (fa:((A->complex)->complex)^2^2->complex)`] THEN
  EXISTS_TAC `\j:num. Cx(&1)` THEN
  REWRITE_TAC[NUMSEG_SING; VSUM_SING; IN_SING; COMPLEX_MUL_LID; ETA_AX] THEN
  (CONJ_TAC THENL
    [USE_THEN "fa0" (fun th -> SIMP_TAC[th]); ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC
   [`j:num`; `c:complex^2^2`; `x:((A->complex)->complex)^2^2`] THEN
  STRIP_TAC THEN
  USE_THEN "tr" (MP_TAC o SPECL
   [`c:complex^2^2`; `x:((A->complex)->complex)^2^2`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(fun th -> SIMP_TAC[th]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E5, the Casimir operators. The derivative at 0 of a curve, or 0 if it     *)
(* does not exist (the convention of archgl2.ml and casimirshift.ml), under  *)
(* constant multiples and under t |-> -t.                                    *)
(* ------------------------------------------------------------------------- *)

(* Two helpers of this file. The first renames the bound variables of a    *)
(* term canonically (by nesting depth), so that alpha-equivalent subterms    *)
(* become identical: the ring decision procedures compare their atoms        *)
(* structurally. The second expands abbreviations (made with ABBREV_TAC) in  *)
(* the goal and removes their defining equations from the assumptions.       *)
let CR_ADELIC_ALPHA_NORM_CONV =
  let rec conv n tm =
    match tm with
      Abs(v,_) ->
        let v' = mk_var("cr_bv" ^ string_of_int n,type_of v) in
        (ALPHA_CONV v' THENC ABS_CONV (conv (n + 1))) tm
    | Comb(_,_) -> COMB_CONV (conv n) tm
    | _ -> REFL tm in
  conv 0;;

let CR_ADELIC_UNABBREV_TAC names : tactic =
  MAP_EVERY EXPAND_TAC names THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    mem (fst(dest_var(rand(concl th)))) names)));;

let CR_ADELIC_DERIVATIVE_OR_ZERO_CMUL = prove
 (`!(c:complex) (p:real^1->complex).
     (if (\t. c * p t) differentiable (at (lift(&0)))
      then vector_derivative (\t. c * p t) (at (lift(&0)))
      else Cx(&0)) =
     c * (if p differentiable (at (lift(&0)))
          then vector_derivative p (at (lift(&0)))
          else Cx(&0))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; DIFFERENTIABLE_CONST] THEN
    REWRITE_TAC[VECTOR_DERIVATIVE_CONST_AT; COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. c * (p:real^1->complex) t) differentiable (at (lift(&0))) <=>
    p differentiable (at (lift(&0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_DIFFERENTIABLE] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_TAC `q:complex`) THENL
     [EXISTS_TAC `inv c * q:complex` THEN
      MP_TAC(ISPECL
       [`inv c:complex`; `\t:real^1. c * (p:real^1->complex) t`;
        `q:complex`; `lift(&0)`]
       CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      EXISTS_TAC `c * q:complex` THEN
      MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
  ASM_REWRITE_TAC[ETA_AX; GSYM VECTOR_DERIVATIVE_WORKS]);;

let CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT = prove
 (`!(p:real^1->complex).
     (if (\t. p(--t)) differentiable (at (lift(&0)))
      then vector_derivative (\t. p(--t)) (at (lift(&0)))
      else Cx(&0)) =
     --(if p differentiable (at (lift(&0)))
        then vector_derivative p (at (lift(&0)))
        else Cx(&0))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (p:real^1->complex)(--t)) differentiable (at (lift(&0))) <=>
    p differentiable (at (lift(&0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_DIFFERENTIABLE] THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_TAC `q:complex`) THEN
    EXISTS_TAC `--q:complex` THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CR_ADELIC_HAS_VECTOR_DERIVATIVE_REFLECT)
       THEN
      REWRITE_TAC[VECTOR_NEG_NEG; ETA_AX];
      MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_REFLECT THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NEG_0] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  MATCH_MP_TAC CR_ADELIC_HAS_VECTOR_DERIVATIVE_REFLECT THEN
  ASM_REWRITE_TAC[ETA_AX; GSYM VECTOR_DERIVATIVE_WORKS]);;

(* Constant multiples under the right Casimir operator of GL2(R).            *)
let CR_ADELIC_LOCAL_CASIMIR_REAL_CMUL = prove
 (`!(c:complex) (f:real^2^2->complex).
     local_casimir_real (\y. c * f y) = (\y. c * local_casimir_real f y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `g:real^2^2` THEN REWRITE_TAC[local_casimir_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[CR_ADELIC_DERIVATIVE_OR_ZERO_CMUL] THEN
  CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Restated from FLT/archcasimir.ml, where they are local lemmas of          *)
(* LOCAL_CASIMIR_HOL_SMOOTH_COORDS and of                                    *)
(* LOCAL_CASIMIR_HOL_SU2_BI_INVARIANT; the proofs are copied.                *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_DD_CURVE_GENERIC = prove
 (`!(q:A->complex) (Q:real^N->complex) (cc:real^N->A) (P:real^1->A)
    (y:real^N) (c:real^1->real^N) (v:real^N).
     (!z:real^N. q(cc z) = Q z) /\ (!t:real^1. P t = cc(c t)) /\
     c(lift(&0)) = y /\ (c has_vector_derivative v) (at (lift(&0))) /\
     Q differentiable (at y)
     ==> (if (\t:real^1. q(P t)) differentiable (at (lift(&0)))
          then vector_derivative (\t:real^1. q(P t)) (at (lift(&0)))
          else Cx(&0)) = frechet_derivative Q (at y) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((\t:real^1. (Q:real^N->complex)((c:real^1->real^N) t))
     has_vector_derivative
     frechet_derivative Q (at (y:real^N)) (v:real^N)) (at (lift(&0)))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[has_vector_derivative]) THEN
    REWRITE_TAC[has_vector_derivative] THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS])
      THEN
    MP_TAC(ISPECL [`c:real^1->real^N`; `Q:real^N->complex`;
      `\h:real^1. drop h % (v:real^N)`;
      `frechet_derivative (Q:real^N->complex) (at (y:real^N))`;
      `lift(&0)`] DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[o_DEF; LINEAR_CMUL; LINEAR_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE)
    THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  ASM_REWRITE_TAC[]);;

let CR_ADELIC_CEXP_COMPLEX_FORMS = prove
 (`!s. cexp(Cx s) = complex(exp s,&0) /\ cexp(--Cx s) = complex(exp(--s),&0)
   /\
       cexp(Cx s * ii) = complex(cos s,sin s) /\
       cexp(--(Cx s * ii)) = complex(cos s,--(sin s))`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM CX_EXP; CX_DEF];
    REWRITE_TAC[GSYM CX_NEG] THEN REWRITE_TAC[GSYM CX_EXP] THEN
    REWRITE_TAC[CX_DEF];
    REWRITE_TAC[COMPLEX_RING `Cx s * ii = ii * Cx s`; CEXP_EULER;
                GSYM CX_COS; GSYM CX_SIN];
    REWRITE_TAC[COMPLEX_RING `--(Cx s * ii) = ii * --Cx s`] THEN
    REWRITE_TAC[GSYM CX_NEG; CEXP_EULER; GSYM CX_COS; GSYM CX_SIN;
                COS_NEG; SIN_NEG]] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
              IM_MUL_II; RE; IM] THEN REAL_ARITH_TAC);;

let CR_ADELIC_LIFT_VD8_TAC : tactic = fun (asl,w) ->
  let f = rand(rator(rator w)) and f' = rand(rator w) and net = rand w in
  let x,body = dest_abs f in
  let s = mk_var("s",`:real`) in
  let e = subst [s,mk_comb(`drop`,x)] (rand body) in
  let th = INST [mk_abs(s,e),`f:real->real`; rand f',`f':real`;
                 rand(rand net),`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT in
  (MP_TAC th THEN REWRITE_TAC[o_DEF] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
   REAL_DIFF_TAC THEN
   REWRITE_TAC[REAL_EXP_0; REAL_NEG_0; SIN_0; COS_0] THEN
   REAL_ARITH_TAC) (asl,w);;

let CR_ADELIC_DD8_TAC p c v =
  MP_TAC(ISPECL [`q:complex^2^2->complex`; `Q:real^8->complex`;
    `\z:real^8. ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
        (complex(z$5,z$6)) (complex(z$7,z$8)):complex^2^2`; p; `y:real^8`; c;
          v] CR_ADELIC_DD_CURVE_GENERIC) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
             VECTOR_8_LOCAL] THEN
    REWRITE_TAC[CR_ADELIC_CEXP_COMPLEX_FORMS] THEN
    REWRITE_TAC[CX_DEF; ii; complex_mul; complex_add; RE; IM] THEN
    REWRITE_TAC[RING_MAT2_EQ; COMPLEX_EQ; RE; IM] THEN
    REPEAT CONJ_TAC THEN REAL_ARITH_TAC;
    SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
             LIFT_DROP] THEN
    REWRITE_TAC[REAL_EXP_0; REAL_NEG_0; SIN_0; COS_0] THEN
    REPEAT CONJ_TAC THEN REAL_ARITH_TAC;
    ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL] THEN
    REPEAT CONJ_TAC THEN CR_ADELIC_LIFT_VD8_TAC];;

let CR_ADELIC_DD_GL2C_FIELDS = prove
 (`!(q:complex^2^2->complex) (Q:real^8->complex) (y:real^8).
     (!z:real^8. q(ring_mat2 (complex(z$1,z$2)) (complex(z$3,z$4))
                             (complex(z$5,z$6)) (complex(z$7,z$8))) = Q z) /\
     Q differentiable (at y)
     ==> (if (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                   (cexp(--Cx(drop t))))))
         differentiable (at (lift(&0)))
       then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
                   (cexp(--Cx(drop t))))))
              (at (lift(&0)))
       else Cx(&0)) =
      frechet_derivative Q (at y) (vector[y$1;y$2;--(y$3);--(y$4);y$5;y$6;
        --(y$7);--(y$8)]:real^8) /\
      (if (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                    (cexp(--(Cx(drop t) * ii))))))
         differentiable (at (lift(&0)))
       then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                    (cexp(--(Cx(drop t) * ii))))))
              (at (lift(&0)))
       else Cx(&0)) =
      frechet_derivative Q (at y) (vector[--(y$2);y$1;y$4;--(y$3);--(y$6);y$5;
        y$8;--(y$7)]:real^8) /\
      (if (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
         differentiable (at (lift(&0)))
       then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
              (at (lift(&0)))
       else Cx(&0)) =
      frechet_derivative Q (at y) (vector[&0;&0;y$1;y$2;&0;&0;y$5;y$6]:real^8)
        /\
      (if (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))))
         differentiable (at (lift(&0)))
       then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))))
              (at (lift(&0)))
       else Cx(&0)) =
      frechet_derivative Q (at y) (vector[&0;&0;--(y$2);y$1;&0;&0;--(y$6);
        y$5]:real^8) /\
      (if (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
         differentiable (at (lift(&0)))
       then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
              (at (lift(&0)))
       else Cx(&0)) =
      frechet_derivative Q (at y) (vector[y$3;y$4;&0;&0;y$7;y$8;&0;&0]:real^8)
        /\
      (if (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
         differentiable (at (lift(&0)))
       then vector_derivative (\t:real^1. q(ring_matrix_mul complex_ring
                 (ring_mat2 (complex(y$1,y$2)) (complex(y$3,y$4))
                   (complex(y$5,y$6))
                  (complex(y$7,y$8)))
                 (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
              (at (lift(&0)))
       else Cx(&0)) =
      frechet_derivative Q (at y) (vector[--(y$4);y$3;&0;&0;--(y$8);y$7;&0;
        &0]:real^8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [CR_ADELIC_DD8_TAC
     `\t:real^1. ring_matrix_mul complex_ring
        (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
          (complex((y:real^8)$3,(y:real^8)$4))
            (complex((y:real^8)$5,(y:real^8)$6))
                  (complex((y:real^8)$7,(y:real^8)$8)))
        (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))`
     `\t:real^1. vector[(y:real^8)$1 * exp(drop t); (y:real^8)$2 * exp(drop
       t); (y:real^8)$3 * exp(--(drop t)); (y:real^8)$4 * exp(--(drop t));
         (y:real^8)$5 * exp(drop t); (y:real^8)$6 * exp(drop t); (y:real^8)$7
           * exp(--(drop t)); (y:real^8)$8 * exp(--(drop t))]:real^8`
     `vector[(y:real^8)$1;(y:real^8)$2;--((y:real^8)$3);--((y:real^8)$4);
       (y:real^8)$5;(y:real^8)$6;--((y:real^8)$7);--((y:real^8)$8)]:real^8`;
    CR_ADELIC_DD8_TAC
     `\t:real^1. ring_matrix_mul complex_ring
        (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
          (complex((y:real^8)$3,(y:real^8)$4))
            (complex((y:real^8)$5,(y:real^8)$6))
                  (complex((y:real^8)$7,(y:real^8)$8)))
        (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
                    (cexp(--(Cx(drop t) * ii))))`
     `\t:real^1. vector[(y:real^8)$1 * cos(drop t) - (y:real^8)$2 * sin(drop
       t); (y:real^8)$1 * sin(drop t) + (y:real^8)$2 * cos(drop t);
         (y:real^8)$3 * cos(drop t) + (y:real^8)$4 * sin(drop t); (y:real^8)$4
           * cos(drop t) - (y:real^8)$3 * sin(drop t); (y:real^8)$5 * cos(drop
             t) - (y:real^8)$6 * sin(drop t); (y:real^8)$5 * sin(drop t) +
               (y:real^8)$6 * cos(drop t); (y:real^8)$7 * cos(drop t) +
                 (y:real^8)$8 * sin(drop t); (y:real^8)$8 * cos(drop t) -
                   (y:real^8)$7 * sin(drop t)]:real^8`
     `vector[--((y:real^8)$2);(y:real^8)$1;(y:real^8)$4;--((y:real^8)$3);
       --((y:real^8)$6);(y:real^8)$5;(y:real^8)$8;--((y:real^8)$7)]:real^8`;
    CR_ADELIC_DD8_TAC
     `\t:real^1. ring_matrix_mul complex_ring
        (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
          (complex((y:real^8)$3,(y:real^8)$4))
            (complex((y:real^8)$5,(y:real^8)$6))
                  (complex((y:real^8)$7,(y:real^8)$8)))
        (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))`
     `\t:real^1. vector[(y:real^8)$1; (y:real^8)$2; (y:real^8)$1 * drop t +
       (y:real^8)$3; (y:real^8)$2 * drop t + (y:real^8)$4; (y:real^8)$5;
         (y:real^8)$6; (y:real^8)$5 * drop t + (y:real^8)$7; (y:real^8)$6 *
           drop t + (y:real^8)$8]:real^8`
     `vector[&0;&0;(y:real^8)$1;(y:real^8)$2;&0;&0;(y:real^8)$5;
       (y:real^8)$6]:real^8`;
    CR_ADELIC_DD8_TAC
     `\t:real^1. ring_matrix_mul complex_ring
        (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
          (complex((y:real^8)$3,(y:real^8)$4))
            (complex((y:real^8)$5,(y:real^8)$6))
                  (complex((y:real^8)$7,(y:real^8)$8)))
        (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))`
     `\t:real^1. vector[(y:real^8)$1; (y:real^8)$2; (y:real^8)$3 -
       (y:real^8)$2 * drop t; (y:real^8)$4 + (y:real^8)$1 * drop t;
         (y:real^8)$5; (y:real^8)$6; (y:real^8)$7 - (y:real^8)$6 * drop t;
           (y:real^8)$8 + (y:real^8)$5 * drop t]:real^8`
     `vector[&0;&0;--((y:real^8)$2);(y:real^8)$1;&0;&0;--((y:real^8)$6);
       (y:real^8)$5]:real^8`;
    CR_ADELIC_DD8_TAC
     `\t:real^1. ring_matrix_mul complex_ring
        (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
          (complex((y:real^8)$3,(y:real^8)$4))
            (complex((y:real^8)$5,(y:real^8)$6))
                  (complex((y:real^8)$7,(y:real^8)$8)))
        (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))`
     `\t:real^1. vector[(y:real^8)$1 + (y:real^8)$3 * drop t; (y:real^8)$2 +
       (y:real^8)$4 * drop t; (y:real^8)$3; (y:real^8)$4; (y:real^8)$5 +
         (y:real^8)$7 * drop t; (y:real^8)$6 + (y:real^8)$8 * drop t;
           (y:real^8)$7; (y:real^8)$8]:real^8`
     `vector[(y:real^8)$3;(y:real^8)$4;&0;&0;(y:real^8)$7;(y:real^8)$8;&0;
       &0]:real^8`;
    CR_ADELIC_DD8_TAC
     `\t:real^1. ring_matrix_mul complex_ring
        (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
          (complex((y:real^8)$3,(y:real^8)$4))
            (complex((y:real^8)$5,(y:real^8)$6))
                  (complex((y:real^8)$7,(y:real^8)$8)))
        (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))`
     `\t:real^1. vector[(y:real^8)$1 - (y:real^8)$4 * drop t; (y:real^8)$2 +
       (y:real^8)$3 * drop t; (y:real^8)$3; (y:real^8)$4; (y:real^8)$5 -
         (y:real^8)$8 * drop t; (y:real^8)$6 + (y:real^8)$7 * drop t;
           (y:real^8)$7; (y:real^8)$8]:real^8`
     `vector[--((y:real^8)$4);(y:real^8)$3;&0;&0;--((y:real^8)$8);
       (y:real^8)$7;&0;&0]:real^8`]);;

let CR_ADELIC_FRECHET_DERIVATIVE_LINEAR_FIELD = prove
 (`!(G:real^N->complex) (L:real^N->real^N) (y:real^N) (w:real^N).
     smooth_on (:real^N) G /\ linear L
     ==> frechet_derivative
           (\z:real^N. frechet_derivative G (at z) (L z)) (at y) w =
         frechet_derivative
           (\z:real^N. frechet_derivative G (at z) (L y)) (at y) w +
         frechet_derivative G (at y) (L w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:N)) l
                    ==> !z:real^N. higher_partial l (G:real^N->complex)
                                     differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^N)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(z:real^N) (v:real^N).
                  frechet_derivative (G:real^N->complex) (at z) v =
                  vsum(1..dimindex(:N)) (\j. v$j % higher_partial [j] G z)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((\z:real^N. vsum(1..dimindex(:N)) (\j. ((L:real^N->real^N) z)$j %
                                 higher_partial [j] (G:real^N->complex) z))
     has_derivative
     (\h. vsum(1..dimindex(:N)) (\j. (L y)$j %
                          frechet_derivative (higher_partial [j] G) (at y) h +
                          (L h)$j % higher_partial [j] G y))) (at y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\z:real^N. ((L:real^N->real^N) z)$j`;
                   `\h:real^N. ((L:real^N->real^N) h)$j`;
                   `higher_partial [j] (G:real^N->complex)`;
                   `frechet_derivative (higher_partial [j]
                     (G:real^N->complex))
                      (at y)`; `y:real^N`] HAS_DERIVATIVE_MUL_AT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      MP_TAC(ISPECL [`L:real^N->real^N`; `\x:real^N. lift(x$j)`]
        LINEAR_COMPOSE) THEN
      ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; o_DEF];
      REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
      ASM_SIMP_TAC[ALL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z:real^N. vsum(1..dimindex(:N)) (\j. ((L:real^N->real^N) y)$j %
                                 higher_partial [j] (G:real^N->complex) z))
     has_derivative
     (\h. vsum(1..dimindex(:N)) (\j. (L y)$j %
                          frechet_derivative (higher_partial [j] G) (at y)
                            h)))
    (at y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
    REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
    ASM_SIMP_TAC[ALL];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT))
    THEN
  SIMP_TAC[VSUM_ADD; FINITE_NUMSEG]);;

let CR_ADELIC_FRECHET_DERIVATIVE_SECOND_VSUM = prove
 (`!(G:real^N->complex) (y:real^N) (v:real^N) (w:real^N).
     smooth_on (:real^N) G
     ==> frechet_derivative (\z:real^N. frechet_derivative G (at z) v)
           (at y) w =
         vsum(1..dimindex(:N)) (\i. vsum(1..dimindex(:N)) (\j. (v$i * w$j) %
                                         higher_partial [j;i] G y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l. ALL (\i. 1 <= i /\ i <= dimindex(:N)) l
                    ==> !z:real^N. higher_partial l (G:real^N->complex)
                                     differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^N)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; SMOOTH_ON_HIGHER_PARTIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(z:real^N) (u:real^N).
                  frechet_derivative (G:real^N->complex) (at z) u =
                  vsum(1..dimindex(:N)) (\j. u$j % higher_partial [j] G z)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; higher_partial] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= dimindex(:N)
                    ==> !(z:real^N) (u:real^N).
                          frechet_derivative
                            (higher_partial [i] (G:real^N->complex)) (at z) u
                              =
                          vsum(1..dimindex(:N)) (\j. u$j % higher_partial [j;
                            i] G z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!j. higher_partial [j;i] (G:real^N->complex) =
                      higher_partial [j] (higher_partial [i] G)`
      (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM HIGHER_PARTIAL_APPEND; APPEND];
      ALL_TAC] THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_EQ_VSUM_HIGHER_PARTIAL THEN
    ASM_SIMP_TAC[ALL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((\z:real^N. vsum(1..dimindex(:N)) (\i. (v:real^N)$i %
                                 higher_partial [i] (G:real^N->complex) z))
     has_derivative
     (\h. vsum(1..dimindex(:N)) (\i. v$i %
                          frechet_derivative (higher_partial [i] G) (at y)
                            h)))
    (at y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN
    REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS] THEN
    ASM_SIMP_TAC[ALL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_LMUL; FINITE_NUMSEG; VECTOR_MUL_ASSOC]);;

let CR_ADELIC_FRECHET_DERIVATIVE_HALF_WIRTINGER = prove
 (`!(A:real^N->complex) (B:real^N->complex) (y:real^N) (v:real^N).
     A differentiable (at y) /\ B differentiable (at y)
     ==> frechet_derivative (\z. Cx(&1 / &2) * (A z - ii * B z)) (at y) v =
         Cx(&1 / &2) *
         (frechet_derivative A (at y) v - ii * frechet_derivative B (at y)
           v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(c:complex) (h:real^N->complex).
      h differentiable (at y)
      ==> ((\z. c * h z) has_derivative
           (\v. c * frechet_derivative h (at y) v)) (at y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real^N->complex`; `\z:complex. c * z`;
                   `frechet_derivative (h:real^N->complex) (at y)`;
                   `\z:complex. c * z`; `y:real^N`] DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z:real^N. A z - ii * (B:real^N->complex) z) has_derivative
     (\v. frechet_derivative A (at y) v - ii * frechet_derivative B (at y) v))
    (at y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
    ASM_SIMP_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z:real^N. Cx(&1 / &2) * (A z - ii * (B:real^N->complex) z))
     has_derivative
     (\v. Cx(&1 / &2) *
          (frechet_derivative A (at y) v - ii * frechet_derivative B (at y)
            v)))
    (at y)`
  (fun th -> REWRITE_TAC[SYM(MATCH_MP FRECHET_DERIVATIVE_AT th)] THEN
              BETA_TAC THEN REFL_TAC) THEN
  MP_TAC(ISPECL [`\z:real^N. A z - ii * (B:real^N->complex) z`;
                 `\z:complex. Cx(&1 / &2) * z`;
                 `\v:real^N. frechet_derivative (A:real^N->complex) (at y) v -
                             ii * frechet_derivative B (at y) v`;
                 `\z:complex. Cx(&1 / &2) * z`; `y:real^N`] DIFF_CHAIN_AT)
                   THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_COMPLEX_CMUL; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Restated from FLT/archcasimir.ml, where they are local lemmas of          *)
(* LOCAL_CASIMIR_REAL_RING_MAT2; the proofs are copied.                      *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_DD_RING_MAT2_CURVE = prove
 (`!(q:real^2^2->complex) (Q:real^4->complex) (m:real->real^2^2) (y:real^4)
    (c:real^1->real^4) (v:real^4).
     (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
     (!t:real^1. ring_mat2 (y$1) (y$2) (y$3) (y$4) ** m(drop t) =
                 ring_mat2 ((c t)$1) ((c t)$2) ((c t)$3) ((c t)$4)) /\
     c(lift(&0)) = y /\ (c has_vector_derivative v) (at (lift(&0))) /\
     Q differentiable (at y)
     ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) ** m(drop t)))
             differentiable (at (lift(&0)))
          then vector_derivative
                 (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) ** m(drop
                   t)))
                 (at (lift(&0)))
          else Cx(&0)) = frechet_derivative Q (at y) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((\t:real^1. (Q:real^4->complex)((c:real^1->real^4) t))
     has_vector_derivative
     frechet_derivative Q (at (y:real^4)) (v:real^4)) (at (lift(&0)))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[has_vector_derivative]) THEN
    REWRITE_TAC[has_vector_derivative] THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS])
      THEN
    MP_TAC(ISPECL [`c:real^1->real^4`; `Q:real^4->complex`;
      `\h:real^1. drop h % (v:real^4)`;
      `frechet_derivative (Q:real^4->complex) (at (y:real^4))`;
      `lift(&0)`] DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC[o_DEF; LINEAR_CMUL; LINEAR_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_IMP_DIFFERENTIABLE)
    THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN
  ASM_REWRITE_TAC[]);;

let CR_ADELIC_LIFT_VD_TAC : tactic = fun (asl,w) ->
  let f = rand(rator(rator w)) and f' = rand(rator w) and net = rand w in
  let x,body = dest_abs f in
  let s = mk_var("s",`:real`) in
  let e = subst [s,mk_comb(`drop`,x)] (rand body) in
  let th = INST [mk_abs(s,e),`f:real->real`; rand f',`f':real`;
                 rand(rand net),`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT in
  (MP_TAC th THEN REWRITE_TAC[o_DEF] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
   REAL_DIFF_TAC THEN REWRITE_TAC[REAL_EXP_0; REAL_NEG_0] THEN
   REAL_ARITH_TAC) (asl,w);;

let CR_ADELIC_DD_RING_MAT2_H = prove
 (`!(q:real^2^2->complex) (Q:real^4->complex) (y:real^4).
     (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
     Q differentiable (at y)
     ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t)))))
             differentiable (at (lift(&0)))
          then vector_derivative
                 (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                    ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t)))))
                 (at (lift(&0)))
          else Cx(&0)) =
         frechet_derivative Q (at y) (vector[y$1; --(y$2); y$3; --(y$4)])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real^2^2->complex`; `Q:real^4->complex`;
    `\t:real. ring_mat2 (exp t) (&0) (&0) (exp(--t)):real^2^2`; `y:real^4`;
    `\t:real^1. vector[(y:real^4)$1 * exp(drop t); y$2 * exp(--(drop t));
                       y$3 * exp(drop t); y$4 * exp(--(drop t))]:real^4`;
    `vector[(y:real^4)$1; --(y$2); y$3; --(y$4)]:real^4`]
    CR_ADELIC_DD_RING_MAT2_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL; VECTOR_4; DROP_VEC; LIFT_DROP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_MAT2_EQ; REAL_MUL_RZERO; REAL_ADD_RID; REAL_ADD_LID];
    SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; LIFT_NUM; DROP_VEC;
             REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID];
    ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
    REPEAT CONJ_TAC THEN CR_ADELIC_LIFT_VD_TAC]);;

let CR_ADELIC_DD_CURVE_TAC m c v =
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real^2^2->complex`; `Q:real^4->complex`; m; `y:real^4`;
                 c; v] CR_ADELIC_DD_RING_MAT2_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL; VECTOR_4; DROP_VEC; LIFT_DROP] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_MAT2_EQ; REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID;
                REAL_ADD_LID];
    SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; LIFT_NUM; DROP_VEC;
             REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID; REAL_MUL_RZERO;
             REAL_ADD_LID; REAL_ADD_RID];
    ONCE_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_4; FORALL_4; VECTOR_4] THEN
    REPEAT CONJ_TAC THEN CR_ADELIC_LIFT_VD_TAC];;

let CR_ADELIC_DD_RING_MAT2_E = prove
 (`!(q:real^2^2->complex) (Q:real^4->complex) (y:real^4).
     (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
     Q differentiable (at y)
     ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                ring_mat2 (&1) (drop t) (&0) (&1)))
             differentiable (at (lift(&0)))
          then vector_derivative
                 (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                    ring_mat2 (&1) (drop t) (&0) (&1)))
                 (at (lift(&0)))
          else Cx(&0)) =
         frechet_derivative Q (at y) (vector[&0; y$1; &0; y$3])`,
  CR_ADELIC_DD_CURVE_TAC `\t:real. ring_mat2 (&1) t (&0) (&1):real^2^2`
   `\t:real^1. vector[(y:real^4)$1; y$1 * drop t + y$2;
                      y$3; y$3 * drop t + y$4]:real^4`
   `vector[&0; (y:real^4)$1; &0; y$3]:real^4`);;

let CR_ADELIC_DD_RING_MAT2_F = prove
 (`!(q:real^2^2->complex) (Q:real^4->complex) (y:real^4).
     (!z:real^4. q(ring_mat2 (z$1) (z$2) (z$3) (z$4)) = Q z) /\
     Q differentiable (at y)
     ==> (if (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                ring_mat2 (&1) (&0) (drop t) (&1)))
             differentiable (at (lift(&0)))
          then vector_derivative
                 (\t:real^1. q(ring_mat2 (y$1) (y$2) (y$3) (y$4) **
                    ring_mat2 (&1) (&0) (drop t) (&1)))
                 (at (lift(&0)))
          else Cx(&0)) =
         frechet_derivative Q (at y) (vector[y$2; &0; y$4; &0])`,
  CR_ADELIC_DD_CURVE_TAC `\t:real. ring_mat2 (&1) (&0) t (&1):real^2^2`
   `\t:real^1. vector[(y:real^4)$1 + y$2 * drop t; y$2;
                      y$3 + y$4 * drop t; y$4]:real^4`
   `vector[(y:real^4)$2; &0; y$4; &0]:real^4`);;

(* ------------------------------------------------------------------------- *)
(* The second derivative of a smooth function is symmetric (in the form of   *)
(* iterated Frechet derivatives in fixed directions).                        *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_FRECHET_DERIVATIVE_SECOND_SYM = prove
 (`!(G:real^N->complex) (y:real^N) (a:real^N) (b:real^N).
     smooth_on (:real^N) G
     ==> frechet_derivative (\z. frechet_derivative G (at z) a) (at y) b =
         frechet_derivative (\z. frechet_derivative G (at z) b) (at y) a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CR_ADELIC_FRECHET_DERIVATIVE_SECOND_VSUM]
    THEN
  GEN_REWRITE_TAC RAND_CONV [VSUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [REAL_MUL_SYM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC HIGHER_PARTIAL_SWAP THEN EXISTS_TAC `(:real^N)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Transposition on GL2(C) and bi-U(2)-invariant functions; the              *)
(* anti-involution g |-> diag(1,-1) g^T diag(1,-1) on GL2(R) and functions   *)
(* of so2_bi_weight n.                                                       *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_COMPLEX_TRANSP_MUL = prove
 (`!(x:complex^2^2) (y:complex^2^2).
     ((lambda i j. (ring_matrix_mul complex_ring x y)$j$i):complex^2^2) =
     ring_matrix_mul complex_ring ((lambda i j. y$j$i):complex^2^2)
                                  ((lambda i j. x$j$i):complex^2^2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!m:complex^2^2. ((lambda i j. m$j$i):complex^2^2) =
                    ring_mat2 (m$1$1) (m$2$1) (m$1$2) (m$2$2)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MUL_2; ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV;
           RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC COMPLEX_RING);;

let CR_ADELIC_U2_BI_INVARIANT_TRANSP = prove
 (`!(ph:complex^2^2->complex).
     cbd_real_u2_bi_invariant ph
     ==> !g:complex^2^2. ph((lambda i j. g$j$i):complex^2^2) = ph g`,
  GEN_TAC THEN REWRITE_TAC[cbd_real_u2_bi_invariant] THEN DISCH_TAC THEN
  X_GEN_TAC `g:complex^2^2` THEN
  X_CHOOSE_THEN `u:complex^2^2` STRIP_ASSUME_TAC
   (SPEC `g:complex^2^2` COMPLEX_SU2_THETA_DATUM) THEN
  SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`ring_matrix_1 complex_ring:complex^2^2`; `u:complex^2^2`;
                  `(lambda i j. (g:complex^2^2)$j$i):complex^2^2`] th) THEN
    MP_TAC(SPECL [`u:complex^2^2`; `ring_matrix_1 complex_ring:complex^2^2`;
                  `g:complex^2^2`] th)) THEN
  ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_1; RING_MATRIX_MUL_LID;
               RING_MATRIX_MUL_RID] THEN
  MESON_TAC[]);;

let CR_ADELIC_REAL_THETA_MUL = prove
 (`!(x:real^2^2) (y:real^2^2).
     ring_mat2 ((x ** y)$1$1) (--((x ** y)$2$1)) (--((x ** y)$1$2))
               ((x ** y)$2$2) =
     ring_mat2 (y$1$1) (--(y$2$1)) (--(y$1$2)) (y$2$2) **
     ring_mat2 (x$1$1) (--(x$2$1)) (--(x$1$2)) (x$2$2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_MAT2_MUL_REAL; RING_MAT2_EQ] THEN
  SIMP_TAC[matrix_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2] THEN
  REAL_ARITH_TAC);;

let CR_ADELIC_SO2_BI_WEIGHT_THETA = prove
 (`!(n:num) (f:real^2^2->complex).
     so2_bi_weight n f
     ==> !g:real^2^2.
           f(ring_mat2 (g$1$1) (--(g$2$1)) (--(g$1$2)) (g$2$2)) = f g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[so2_bi_weight] THEN DISCH_TAC THEN
  X_GEN_TAC `g:real^2^2` THEN
  X_CHOOSE_THEN `q:real^2^2` STRIP_ASSUME_TAC
   (SPEC `g:real^2^2` EXISTS_ROTATION_MUL_MUL_TRANSP_EQ) THEN
  SUBGOAL_THEN
   `(q:real^2^2)$1$1 * q$2$2 - q$1$2 * q$2$1 = &1 /\
    q$1$1 * q$1$1 + q$2$1 * q$2$1 = &1 /\
    q$1$2 * q$1$2 + q$2$2 * q$2$2 = &1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `transp (q:real^2^2) ** q = mat 1` THEN
    UNDISCH_TAC `det (q:real^2^2) = &1` THEN
    SIMP_TAC[CART_EQ; matrix_mul; transp; mat; LAMBDA_BETA; DIMINDEX_2;
             FORALL_2; SUM_2; DET_2; ARITH] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:real^2^2)$2$2 = q$1$1 /\ q$2$1 = --(q$1$2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `((q:real^2^2)$2$2 - q$1$1) pow 2 + (q$1$2 + q$2$1) pow 2 = &0`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(q:real^2^2)$1$1 * q$2$2 - q$1$2 * q$2$1 = &1`;
        `(q:real^2^2)$1$1 * q$1$1 + q$2$1 * q$2$1 = &1`;
        `(q:real^2^2)$1$2 * q$1$2 + q$2$2 * q$2$2 = &1`] THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[REAL_SOS_EQ_0] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(q:real^2^2)$1$1`; `(q:real^2^2)$1$2`]
    SINCOS_TOTAL_2PI) THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(q:real^2^2)$1$1 * q$1$1 + q$2$1 * q$2$1 = &1`;
      `(q:real^2^2)$2$1 = --(q$1$2)`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `q:real^2^2 = ring_mat2 (cos t) (sin t) (--(sin t)) (cos t)`
  SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 ((g:real^2^2)$1$1) (--(g$2$1)) (--(g$1$2)) (g$2$2) =
    ring_mat2 (cos t) (sin t) (--(sin t)) (cos t) ** g **
    ring_mat2 (cos(--t)) (sin(--t)) (--(sin(--t))) (cos(--t))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 ((g:real^2^2)$1$1) (--(g$2$1)) (--(g$1$2)) (g$2$2) =
      ((vector[vector[&1; &0]; vector[&0; -- &1]]:real^2^2) ** transp g) **
      (vector[vector[&1; &0]; vector[&0; -- &1]]:real^2^2)`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; matrix_mul; transp; LAMBDA_BETA; DIMINDEX_2;
               FORALL_2; SUM_2; VECTOR_2; ARITH; RING_MAT2_COMPONENT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      free_in `transp (g:real^2^2)` (concl th))) THEN
    REWRITE_TAC[MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; transp; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MAT2_COMPONENT; COS_NEG; SIN_NEG; REAL_NEG_NEG];
    ASM_REWRITE_TAC[REAL_ADD_RINV; REAL_MUL_RZERO; COMPLEX_MUL_RZERO;
                    CEXP_0; COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The right derivatives of GL2(R) along E and F commute up to the one       *)
(* along H, on smooth compactly supported functions; additivity of the      *)
(* right Casimir operator.                                                   *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_LINEAR_FIELDS_4 = prove
 (`linear (\z:real^4. vector[z$2; &0; z$4; &0]:real^4) /\
   linear (\z:real^4. vector[&0; z$1; &0; z$3]:real^4) /\
   linear (\z:real^4. vector[z$1; --(z$2); z$3; --(z$4)]:real^4)`,
  SIMP_TAC[linear; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4;
           VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let CR_ADELIC_LOCAL_REAL_FIRST = prove
 (`!(f:real^2^2->complex) (G:real^4->complex).
     smooth_compact_gl2r f /\ (!z:real^4. f (ring_mat2 ((z:real^4)$1)
       ((z:real^4)$2) ((z:real^4)$3) ((z:real^4)$4):real^2^2) = G z)
     ==> smooth_on (:real^4) G /\
         compact(closure {z:real^4 | ~(G z = Cx(&0))}) /\
         (!z:real^4. G differentiable (at z)) /\
         (!z:real^4. (if (\t:real^1. f((ring_mat2 ((z:real^4)$1) ((z:real^4)$2)
           ((z:real^4)$3) ((z:real^4)$4):real^2^2) ** (ring_mat2 (exp(drop t))
           (&0) (&0) (exp(--(drop t))):real^2^2))) differentiable (at
           (lift(&0))) then vector_derivative (\t:real^1. f((ring_mat2
           ((z:real^4)$1) ((z:real^4)$2) ((z:real^4)$3)
           ((z:real^4)$4):real^2^2) ** (ring_mat2 (exp(drop t)) (&0) (&0)
           (exp(--(drop t))):real^2^2))) (at (lift(&0))) else Cx(&0)) =
                     frechet_derivative G (at z)
                       (vector[z$1; --(z$2); z$3; --(z$4)])) /\
         (!z:real^4. (if (\t:real^1. f((ring_mat2 ((z:real^4)$1) ((z:real^4)$2)
           ((z:real^4)$3) ((z:real^4)$4):real^2^2) ** (ring_mat2 (&1) (drop t)
           (&0) (&1):real^2^2))) differentiable (at (lift(&0))) then
           vector_derivative (\t:real^1. f((ring_mat2 ((z:real^4)$1)
           ((z:real^4)$2) ((z:real^4)$3) ((z:real^4)$4):real^2^2) ** (ring_mat2
           (&1) (drop t) (&0) (&1):real^2^2))) (at (lift(&0))) else Cx(&0)) =
                     frechet_derivative G (at z) (vector[&0; z$1; &0; z$3])) /\
         (!z:real^4. (if (\t:real^1. f((ring_mat2 ((z:real^4)$1) ((z:real^4)$2)
           ((z:real^4)$3) ((z:real^4)$4):real^2^2) ** (ring_mat2 (&1) (&0)
           (drop t) (&1):real^2^2))) differentiable (at (lift(&0))) then
           vector_derivative (\t:real^1. f((ring_mat2 ((z:real^4)$1)
           ((z:real^4)$2) ((z:real^4)$3) ((z:real^4)$4):real^2^2) ** (ring_mat2
           (&1) (&0) (drop t) (&1):real^2^2))) (at (lift(&0))) else Cx(&0)) =
                     frechet_derivative G (at z) (vector[z$2; &0; z$4; &0]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2R_UNIV) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    DISCH_TAC THEN REPEAT CONJ_TAC THEN GEN_TAC THENL
     [MATCH_MP_TAC CR_ADELIC_DD_RING_MAT2_H;
      MATCH_MP_TAC CR_ADELIC_DD_RING_MAT2_E;
      MATCH_MP_TAC CR_ADELIC_DD_RING_MAT2_F] THEN
    ASM_REWRITE_TAC[]]);;

let CR_ADELIC_LOCAL_REAL_COMMUTATOR = prove
 (`!(f:real^2^2->complex).
     smooth_compact_gl2r f
     ==> !x:real^2^2.
           (if (\t:real^1. (\z:real^2^2. (if (\t:real^1. f(z ** (ring_mat2 (&1)
            (&0) (drop t) (&1):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. f(z ** (ring_mat2 (&1) (&0) (drop t)
            (&1):real^2^2))) (at (lift(&0))) else Cx(&0)))(x ** (ring_mat2 (&1)
            (drop t) (&0) (&1):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. (\z:real^2^2. (if (\t:real^1. f(z **
            (ring_mat2 (&1) (&0) (drop t) (&1):real^2^2))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. f(z ** (ring_mat2
            (&1) (&0) (drop t) (&1):real^2^2))) (at (lift(&0))) else Cx(&0)))(x
            ** (ring_mat2 (&1) (drop t) (&0) (&1):real^2^2))) (at (lift(&0)))
            else Cx(&0)) -
           (if (\t:real^1. (\z:real^2^2. (if (\t:real^1. f(z ** (ring_mat2 (&1)
            (drop t) (&0) (&1):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. f(z ** (ring_mat2 (&1) (drop t) (&0)
            (&1):real^2^2))) (at (lift(&0))) else Cx(&0)))(x ** (ring_mat2 (&1)
            (&0) (drop t) (&1):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. (\z:real^2^2. (if (\t:real^1. f(z **
            (ring_mat2 (&1) (drop t) (&0) (&1):real^2^2))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. f(z ** (ring_mat2
            (&1) (drop t) (&0) (&1):real^2^2))) (at (lift(&0))) else Cx(&0)))(x
            ** (ring_mat2 (&1) (&0) (drop t) (&1):real^2^2))) (at (lift(&0)))
            else Cx(&0)) =
           (if (\t:real^1. f(x ** (ring_mat2 (exp(drop t)) (&0) (&0)
            (exp(--(drop t))):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. f(x ** (ring_mat2 (exp(drop t)) (&0)
            (&0) (exp(--(drop t))):real^2^2))) (at (lift(&0))) else Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `G = \p:real^4. (f:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
    ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)` THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `G:real^4->complex`]
    CR_ADELIC_LOCAL_REAL_FIRST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `VF = \z:real^4. frechet_derivative (G:real^4->complex) (at z)
                      (vector[z$2; &0; z$4; &0])` THEN
  ABBREV_TAC
   `VE = \z:real^4. frechet_derivative (G:real^4->complex) (at z)
                      (vector[&0; z$1; &0; z$3])` THEN
  SUBGOAL_THEN
   `(!z:real^4. (VF:real^4->complex) differentiable (at z)) /\
    (!z:real^4. (VE:real^4->complex) differentiable (at z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^4)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    MAP_EVERY EXPAND_TAC ["VF"; "VE"] THENL
     [MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LZERO]
       (ISPECL [`G:real^4->complex`; `&1`; `&0`; `&1`; `&0`;
                `2`; `1`; `4`; `1`] SMOOTH_COMPACT_LINEAR_FIELD_4));
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LZERO]
       (ISPECL [`G:real^4->complex`; `&0`; `&1`; `&0`; `&1`;
                `1`; `1`; `1`; `3`] SMOOTH_COMPACT_LINEAR_FIELD_4))] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^2^2` THEN
  ABBREV_TAC `y:real^4 = vector[(x:real^2^2)$1$1; x$1$2; x$2$1; x$2$2]` THEN
  SUBGOAL_THEN `x:real^2^2 = (ring_mat2 ((y:real^4)$1) ((y:real^4)$2)
    ((y:real^4)$3) ((y:real^4)$4):real^2^2)` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[VECTOR_4] THEN
    MATCH_ACCEPT_TAC RING_MAT2_EXPAND;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:real^2^2. (if (\t:real^1. f(z ** (ring_mat2 (&1) (&0) (drop t)
     (&1):real^2^2))) differentiable (at (lift(&0))) then vector_derivative
     (\t:real^1. f(z ** (ring_mat2 (&1) (&0) (drop t) (&1):real^2^2))) (at
     (lift(&0))) else Cx(&0))`; `VF:real^4->complex`; `y:real^4`]
   CR_ADELIC_DD_RING_MAT2_E) THEN
  MP_TAC(ISPECL
   [`\z:real^2^2. (if (\t:real^1. f(z ** (ring_mat2 (&1) (drop t) (&0)
     (&1):real^2^2))) differentiable (at (lift(&0))) then vector_derivative
     (\t:real^1. f(z ** (ring_mat2 (&1) (drop t) (&0) (&1):real^2^2))) (at
     (lift(&0))) else Cx(&0))`; `VE:real^4->complex`; `y:real^4`]
   CR_ADELIC_DD_RING_MAT2_F) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["VF"; "VE"] THEN REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`G:real^4->complex`; `\z:real^4. vector[z$2; &0; z$4; &0]:real^4`;
    `y:real^4`; `vector[&0; (y:real^4)$1; &0; y$3]:real^4`]
   CR_ADELIC_FRECHET_DERIVATIVE_LINEAR_FIELD) THEN
  MP_TAC(ISPECL
   [`G:real^4->complex`; `\z:real^4. vector[&0; z$1; &0; z$3]:real^4`;
    `y:real^4`; `vector[(y:real^4)$2; &0; y$4; &0]:real^4`]
   CR_ADELIC_FRECHET_DERIVATIVE_LINEAR_FIELD) THEN
  ASM_REWRITE_TAC[CR_ADELIC_LINEAR_FIELDS_4; VECTOR_4] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`G:real^4->complex`; `y:real^4`;
    `vector[(y:real^4)$2; &0; y$4; &0]:real^4`;
    `vector[&0; (y:real^4)$1; &0; y$3]:real^4`]
   CR_ADELIC_FRECHET_DERIVATIVE_SECOND_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:real^4->complex`; `at (y:real^4)`]
    LINEAR_FRECHET_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[COMPLEX_RING `(b + p) - (b + q):complex = p - q`;
                GSYM(MATCH_MP LINEAR_SUB th)]) THEN
  AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4; VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The left flow on GL2 of the infinite adeles in the coordinates, composed  *)
(* with the anti-involution (transposition at the complex place, g |->       *)
(* diag(1,-1) g^T diag(1,-1) at the real place).                             *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_DERIVATIVE_OR_ZERO_NEG = prove
 (`!(p:real^1->complex).
     (if (\t. --(p t)) differentiable (at (lift(&0)))
      then vector_derivative (\t. --(p t)) (at (lift(&0)))
      else Cx(&0)) =
     --(if p differentiable (at (lift(&0)))
        then vector_derivative p (at (lift(&0)))
        else Cx(&0))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`--Cx(&1)`; `p:real^1->complex`]
    CR_ADELIC_DERIVATIVE_OR_ZERO_CMUL) THEN
  REWRITE_TAC[COMPLEX_RING `--Cx(&1) * z = --z`]);;

let CR_ARCH_LEFT_TRANSLATE_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
     ==> !(q:((A->complex)->complex)^2^2->complex) (R:real^2^2->complex)
          (m:real^2^2) g.
           (!x. x IN group_carrier(general_linear_group(infinite_adele_ring
            (k:A ring)):(((A->complex)->complex)^2^2)group) ==> q x = R
            (ring_mat2 (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            x:real^2^2)$2$2):real^2^2)) /\ ~(det m = &0) /\ g IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
           ==> q(ring_matrix_mul (infinite_adele_ring k)
                  ((lambda i j. FST((arch_gl_incl_at k v
                                       (ring_matrix_map Cx m))$i$j))
                   :((A->complex)->complex)^2^2) g) =
               R((ring_mat2 (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** (ring_mat2 ((m:real^2^2)$1$1)
            (--((m:real^2^2)$2$1)) (--((m:real^2^2)$1$2))
            ((m:real^2^2)$2$2):real^2^2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP CR_ARCH_CHART_REAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_COORD_REAL_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_INF_GL_INCL_AT_REAL) THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM arch_inf_gl_incl_at] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map
      (\z. RESTRICTION (complex_embeddings (k:A ring)) (\g:A->complex. z))
      (ring_matrix_map Cx (m:real^2^2)) = (ring_matrix_map (\s. RESTRICTION
        (complex_embeddings (k:A ring)) (\g:A->complex. Cx
        s)):real^2^2->((A->complex)->complex)^2^2) m`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_matrix_map] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (k:A ring)) ((ring_matrix_map (\s.
     RESTRICTION (complex_embeddings (k:A ring)) (\g:A->complex. Cx
     s)):real^2^2->((A->complex)->complex)^2^2) (m:real^2^2)) g IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A
      ring)):(((A->complex)->complex)^2^2)group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[CR_ADELIC_REAL_THETA_MUL]]);;

let CR_ARCH_LEFT_TRANSLATE_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> !(q:((B->complex)->complex)^2^2->complex) (R:complex^2^2->complex)
          (m:complex^2^2) g.
           (!x. x IN group_carrier(general_linear_group(infinite_adele_ring
            (l:B ring)):(((B->complex)->complex)^2^2)group) ==> q x = R
            ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            x:complex^2^2)$j$i):complex^2^2)) /\
           ~(ring_matrix_det complex_ring m = Cx(&0)) /\ g IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group)
           ==> q(ring_matrix_mul (infinite_adele_ring l)
                  ((lambda i j. FST((arch_gl_incl_at l w m)$i$j))
                   :((B->complex)->complex)^2^2) g) =
               R(ring_matrix_mul complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) ((lambda i j.
            (m:complex^2^2)$j$i):complex^2^2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CR_ARCH_COORD_COMPLEX_FACTS) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP CR_ARCH_COORD_COMPLEX) THEN
  REWRITE_TAC[group_isomorphisms] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM arch_inf_gl_incl_at] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (infinite_adele_ring (l:B ring))
      (arch_inf_gl_incl_at l w m) g IN
        group_carrier(general_linear_group(infinite_adele_ring (l:B
        ring)):(((B->complex)->complex)^2^2)group)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[CR_ADELIC_COMPLEX_TRANSP_MUL]]);;

(* The right derivatives of a function that vanishes at the singular         *)
(* matrices vanish there.                                                    *)
let CR_ADELIC_DERIVATIVE_OR_ZERO_SINGULAR = prove
 (`!(q:complex^2^2->complex) (P:real^1->complex^2^2) (c:complex^2^2).
     (!z. ring_matrix_det complex_ring z = Cx(&0) ==> q z = Cx(&0)) /\
     ring_matrix_det complex_ring c = Cx(&0)
     ==> (if (\t:real^1. q(ring_matrix_mul complex_ring c (P t)))
             differentiable (at (lift(&0)))
          then vector_derivative
                 (\t:real^1. q(ring_matrix_mul complex_ring c (P t)))
                 (at (lift(&0)))
          else Cx(&0)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (q:complex^2^2->complex)
                (ring_matrix_mul complex_ring (c:complex^2^2) (P t))) =
    (\t. Cx(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SIMP_TAC[RING_MATRIX_DET_MUL; ring_matrix; COMPLEX_RING_CLAUSES;
             IN_UNIV] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
    REWRITE_TAC[DIFFERENTIABLE_CONST; VECTOR_DERIVATIVE_CONST_AT;
                COMPLEX_VEC_0]]);;

(* The left derivatives at the real place in terms of right derivatives at   *)
(* the image under the anti-involution.                                      *)
let CR_ARCH_LEFT_LEVEL_REAL = prove
 (`!(k:A ring) (v:A->real).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
     ==> !(q:((A->complex)->complex)^2^2->complex) (R:real^2^2->complex).
           (!x. x IN group_carrier(general_linear_group(infinite_adele_ring
            (k:A ring)):(((A->complex)->complex)^2^2)group) ==> q x = R
            (ring_mat2 (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            x:real^2^2)$2$2):real^2^2))
           ==> !g. g IN group_carrier(general_linear_group(infinite_adele_ring
            (k:A ring)):(((A->complex)->complex)^2^2)group)
                   ==> (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (k:A ring)) ((lambda i j. FST((arch_gl_incl_at k v (ring_mat2
            (Cx(exp(--(drop t)))) (Cx(&0)) (Cx(&0)) (Cx(exp(--(--(drop
            t)))))))$i$j)):((A->complex)->complex)^2^2) g)) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. q(ring_matrix_mul
            (infinite_adele_ring (k:A ring)) ((lambda i j. FST((arch_gl_incl_at
            k v (ring_mat2 (Cx(exp(--(drop t)))) (Cx(&0)) (Cx(&0))
            (Cx(exp(--(--(drop t)))))))$i$j)):((A->complex)->complex)^2^2) g))
            (at (lift(&0))) else Cx(&0)) = --(if (\t:real^1. R((ring_mat2
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** (ring_mat2 (exp(drop t)) (&0) (&0)
            (exp(--(drop t))):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. R((ring_mat2 (((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** (ring_mat2 (exp(drop t)) (&0) (&0)
            (exp(--(drop t))):real^2^2))) (at (lift(&0))) else Cx(&0)) /\
                       (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (k:A ring)) ((lambda i j. FST((arch_gl_incl_at k v (ring_mat2
            (Cx(&1)) (Cx(--(drop t))) (Cx(&0))
            (Cx(&1))))$i$j)):((A->complex)->complex)^2^2) g)) differentiable
            (at (lift(&0))) then vector_derivative (\t:real^1.
            q(ring_matrix_mul (infinite_adele_ring (k:A ring)) ((lambda i j.
            FST((arch_gl_incl_at k v (ring_mat2 (Cx(&1)) (Cx(--(drop t)))
            (Cx(&0)) (Cx(&1))))$i$j)):((A->complex)->complex)^2^2) g)) (at
            (lift(&0))) else Cx(&0)) = (if (\t:real^1. R((ring_mat2
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** (ring_mat2 (&1) (&0) (drop t)
            (&1):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. R((ring_mat2 (((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** (ring_mat2 (&1) (&0) (drop t)
            (&1):real^2^2))) (at (lift(&0))) else Cx(&0)) /\
                       (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (k:A ring)) ((lambda i j. FST((arch_gl_incl_at k v (ring_mat2
            (Cx(&1)) (Cx(&0)) (Cx(--(drop t)))
            (Cx(&1))))$i$j)):((A->complex)->complex)^2^2) g)) differentiable
            (at (lift(&0))) then vector_derivative (\t:real^1.
            q(ring_matrix_mul (infinite_adele_ring (k:A ring)) ((lambda i j.
            FST((arch_gl_incl_at k v (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop
            t))) (Cx(&1))))$i$j)):((A->complex)->complex)^2^2) g)) (at
            (lift(&0))) else Cx(&0)) = (if (\t:real^1. R((ring_mat2
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** (ring_mat2 (&1) (drop t) (&0)
            (&1):real^2^2))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. R((ring_mat2 (((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** (ring_mat2 (&1) (drop t) (&0)
            (&1):real^2^2))) (at (lift(&0))) else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "tr" o MATCH_MP CR_ARCH_LEFT_TRANSLATE_REAL) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `g:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b c d:real.
      ~(a * d - b * c = &0)
      ==> (q:((A->complex)->complex)^2^2->complex)
          (ring_matrix_mul (infinite_adele_ring k)
             ((lambda i j. FST((arch_gl_incl_at (k:A ring) v
                 (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d)))$i$j))
              :((A->complex)->complex)^2^2) g) =
          (R:real^2^2->complex) ((ring_mat2 (((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) g:real^2^2)$1$2))
            (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            g:real^2^2)$2$2):real^2^2) ** ring_mat2 a (--c) (--b) d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "tr" (MP_TAC o SPECL
     [`q:((A->complex)->complex)^2^2->complex`; `R:real^2^2->complex`;
      `ring_mat2 a b c d:real^2^2`; `g:((A->complex)->complex)^2^2`]) THEN
    ASM_REWRITE_TAC[DET_2; RING_MAT2_COMPONENT; RING_MATRIX_MAP_MAT2];
    ALL_TAC] THEN
  REMOVE_THEN "tr" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!x y. ~(exp x * exp y - &0 * &0 = &0)) /\
    (!b. ~(&1 * &1 - b * &0 = &0)) /\ (!c. ~(&1 * &1 - &0 * c = &0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_SUB_RZERO; REAL_MUL_LID;
                REAL_ENTIRE; REAL_EXP_NZ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_NEG_0; REAL_NEG_NEG] THEN
  MP_TAC(REWRITE_RULE[DROP_NEG; REAL_NEG_NEG] (BETA_RULE(ISPEC
   `\t:real^1. (R:real^2^2->complex) ((ring_mat2 (((ring_matrix_map
     (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
     v))):((A->complex)->complex)^2^2->real^2^2)
     (g:((A->complex)->complex)^2^2):real^2^2)$1$1) (--(((ring_matrix_map
     (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
     v))):((A->complex)->complex)^2^2->real^2^2)
     (g:((A->complex)->complex)^2^2):real^2^2)$2$1)) (--(((ring_matrix_map
     (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
     v))):((A->complex)->complex)^2^2->real^2^2)
     (g:((A->complex)->complex)^2^2):real^2^2)$1$2)) (((ring_matrix_map
     (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
     v))):((A->complex)->complex)^2^2->real^2^2)
     (g:((A->complex)->complex)^2^2):real^2^2)$2$2):real^2^2)
                  ** (ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop
            t))):real^2^2))` CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT))) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* The left Casimir operator at the real place: for a smooth compactly       *)
(* supported function f on GL2(R) such that f and local_casimir_real f are   *)
(* fixed by the anti-involution, the left Casimir operator of f read on the  *)
(* infinite adeles is local_casimir_real f.                                  *)
let CR_ARCH_LEFT_CASIMIR_REAL = prove
 (`!(k:A ring) (v:A->real) (f:real^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ smooth_compact_gl2r f /\
     (!g:real^2^2. f (ring_mat2 ((g:real^2^2)$1$1) (--((g:real^2^2)$2$1))
       (--((g:real^2^2)$1$2)) ((g:real^2^2)$2$2):real^2^2) = f g) /\
     (!g:real^2^2. local_casimir_real f (ring_mat2 ((g:real^2^2)$1$1)
       (--((g:real^2^2)$2$1)) (--((g:real^2^2)$1$2))
       ((g:real^2^2)$2$2):real^2^2) = local_casimir_real f g) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> fa x = f((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)
             ==> arch_left_casimir k v fa x = local_casimir_real f
            ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_LEFT_LEVEL_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lev") THEN
  USE_THEN "lev" (MP_TAC o SPECL
   [`fa:((A->complex)->complex)^2^2->complex`; `f:real^2^2->complex`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "l1")] THEN
  USE_THEN "lev" (MP_TAC o BETA_RULE o SPECL
   [`\g:((A->complex)->complex)^2^2.
        (if (\t:real^1.
          (fa:((A->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (k:A ring)) ((lambda i j. FST((arch_gl_incl_at k
          v (ring_mat2 (Cx(exp(--(drop t)))) (Cx(&0)) (Cx(&0))
          (Cx(exp(--(--(drop t)))))))$i$j)):((A->complex)->complex)^2^2) g))
          differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
          (fa:((A->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (k:A ring)) ((lambda i j. FST((arch_gl_incl_at k
          v (ring_mat2 (Cx(exp(--(drop t)))) (Cx(&0)) (Cx(&0))
          (Cx(exp(--(--(drop t)))))))$i$j)):((A->complex)->complex)^2^2) g))
          (at (lift(&0))) else Cx(&0))`;
    `\z:real^2^2. --(if (\t:real^1. (f:real^2^2->complex)(z ** (ring_mat2
      (exp(drop t)) (&0) (&0) (exp(--(drop t))):real^2^2))) differentiable (at
      (lift(&0))) then vector_derivative (\t:real^1. (f:real^2^2->complex)(z **
      (ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t))):real^2^2))) (at
      (lift(&0))) else Cx(&0))`]) THEN
  ANTS_TAC THENL
   [USE_THEN "l1" (fun th -> SIMP_TAC[th]); DISCH_THEN(LABEL_TAC "l2h")] THEN
  USE_THEN "lev" (MP_TAC o BETA_RULE o SPECL
   [`\g:((A->complex)->complex)^2^2.
        (if (\t:real^1.
          (fa:((A->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (k:A ring)) ((lambda i j. FST((arch_gl_incl_at k
          v (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop t)))
          (Cx(&1))))$i$j)):((A->complex)->complex)^2^2) g)) differentiable (at
          (lift(&0))) then vector_derivative (\t:real^1.
          (fa:((A->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (k:A ring)) ((lambda i j. FST((arch_gl_incl_at k
          v (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop t)))
          (Cx(&1))))$i$j)):((A->complex)->complex)^2^2) g)) (at (lift(&0)))
          else Cx(&0))`;
    `\z:real^2^2. (if (\t:real^1. (f:real^2^2->complex)(z ** (ring_mat2 (&1)
      (drop t) (&0) (&1):real^2^2))) differentiable (at (lift(&0))) then
      vector_derivative (\t:real^1. (f:real^2^2->complex)(z ** (ring_mat2 (&1)
      (drop t) (&0) (&1):real^2^2))) (at (lift(&0))) else Cx(&0))`]) THEN
  ANTS_TAC THENL
   [USE_THEN "l1" (fun th -> SIMP_TAC[th]); DISCH_THEN(LABEL_TAC "l2f")] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[arch_left_casimir] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  REMOVE_THEN "l1" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  REMOVE_THEN "l2h" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  REMOVE_THEN "l2f" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(BETA_RULE(ISPEC
   `\t:real^1. (\z:real^2^2. (if (\t:real^1. (f:real^2^2->complex)(z **
     (ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t))):real^2^2)))
     differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
     (f:real^2^2->complex)(z ** (ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop
     t))):real^2^2))) (at (lift(&0))) else Cx(&0)))
               ((ring_mat2 (((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            (x:((A->complex)->complex)^2^2):real^2^2)$1$1)
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            (x:((A->complex)->complex)^2^2):real^2^2)$2$1))
            (--(((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            (x:((A->complex)->complex)^2^2):real^2^2)$1$2)) (((ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2)
            (x:((A->complex)->complex)^2^2):real^2^2)$2$2):real^2^2) **
            (ring_mat2 (exp(drop t)) (&0) (&0) (exp(--(drop t))):real^2^2))`
   CR_ADELIC_DERIVATIVE_OR_ZERO_NEG)) THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    if free_in `local_casimir_real` (concl th)
    then GEN_REWRITE_TAC RAND_CONV [GSYM th] else NO_TAC) THEN
  REWRITE_TAC[local_casimir_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(SPEC `(ring_mat2 (((ring_matrix_map
    (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
    v))):((A->complex)->complex)^2^2->real^2^2)
    (x:((A->complex)->complex)^2^2):real^2^2)$1$1) (--(((ring_matrix_map
    (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
    v))):((A->complex)->complex)^2^2->real^2^2)
    (x:((A->complex)->complex)^2^2):real^2^2)$2$1)) (--(((ring_matrix_map
    (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
    v))):((A->complex)->complex)^2^2->real^2^2)
    (x:((A->complex)->complex)^2^2):real^2^2)$1$2)) (((ring_matrix_map
    (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
    v))):((A->complex)->complex)^2^2->real^2^2)
    (x:((A->complex)->complex)^2^2):real^2^2)$2$2):real^2^2)`
   (MATCH_MP CR_ADELIC_LOCAL_REAL_COMMUTATOR
     (ASSUME `smooth_compact_gl2r (f:real^2^2->complex)`)))) THEN
  CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The holomorphic right derivatives of GL2(C) along E and F commute up to   *)
(* the one along H, on smooth compactly supported functions.                 *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_LINEAR_FIELDS_8 = prove
 (`linear (\z:real^8. vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0]:real^8) /\
   linear (\z:real^8. vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0]
                      :real^8) /\
   linear (\z:real^8. vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6]:real^8) /\
   linear (\z:real^8. vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5]
                      :real^8)`,
  SIMP_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
           VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let CR_ADELIC_LOCAL_HOL_COMMUTATOR = prove
 (`!(ph:complex^2^2->complex).
     smooth_compact_gl2c ph
     ==> !x:complex^2^2.
           (Cx(&1 / &2) * ((if (\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at (lift(&0)))
            then vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring
            z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii)
            (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else
            Cx(&0)))))(ring_matrix_mul complex_ring x (ring_mat2 (Cx(&1))
            (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0)))
            then vector_derivative (\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) *
            ((if (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2
            (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t))
            (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
            ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0))
            (Cx(drop t) * ii) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring z
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)))))(ring_matrix_mul complex_ring x
            (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1. (\z:complex^2^2.
            (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul complex_ring z
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
            differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
            ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0))
            (Cx(drop t)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii)
            (Cx(&1))))) (at (lift(&0))) else Cx(&0)))))(ring_matrix_mul
            complex_ring x (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0))
            (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
            (\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
            ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0))
            (Cx(drop t)) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring z
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii)
            (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else
            Cx(&0)))))(ring_matrix_mul complex_ring x (ring_mat2 (Cx(&1))
            (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else
            Cx(&0)))) -
           (Cx(&1 / &2) * ((if (\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0)))
            then vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring
            z (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0))
            (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else
            Cx(&0)))))(ring_matrix_mul complex_ring x (ring_mat2 (Cx(&1))
            (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at (lift(&0)))
            then vector_derivative (\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) *
            ((if (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2
            (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0))
            (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
            ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) *
            ii) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring z
            (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)))))(ring_matrix_mul complex_ring x
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1. (\z:complex^2^2.
            (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul complex_ring z
            (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
            differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
            ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t))
            (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0))
            (Cx(&1))))) (at (lift(&0))) else Cx(&0)))))(ring_matrix_mul
            complex_ring x (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii)
            (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
            (\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
            ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t))
            (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring z
            (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at
            (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1. ph(ring_matrix_mul
            complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0))
            (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
            (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
            (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else
            Cx(&0)))))(ring_matrix_mul complex_ring x (ring_mat2 (Cx(&1))
            (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else
            Cx(&0)))) =
           (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul complex_ring x
            (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t)))))) differentiable (at (lift(&0))) then vector_derivative
            (\t:real^1. ph(ring_matrix_mul complex_ring x (ring_mat2
            (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at
            (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1. ph(ring_matrix_mul
            complex_ring x (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii)))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring x
            (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii)))))) (at (lift(&0))) else Cx(&0))))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `G = \p:real^8. (ph:complex^2^2->complex) (ring_mat2
    (complex((p:real^8)$1,(p:real^8)$2)) (complex((p:real^8)$3,(p:real^8)$4))
    (complex((p:real^8)$5,(p:real^8)$6))
    (complex((p:real^8)$7,(p:real^8)$8)):complex^2^2)` THEN
  SUBGOAL_THEN `!z:real^8. (ph:complex^2^2->complex) (ring_mat2
    (complex((z:real^8)$1,(z:real^8)$2)) (complex((z:real^8)$3,(z:real^8)$4))
    (complex((z:real^8)$5,(z:real^8)$6))
    (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) = G z`
  ASSUME_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_COMPACT_GL2C_UNIV) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:real^8. (G:real^8->complex) differentiable (at z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^8)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  (* the four fields F, iF, E, iE applied to G *)
  ABBREV_TAC
   `AF = \z:real^8. frechet_derivative (G:real^8->complex) (at z)
                      (vector[z$3; z$4; &0; &0; z$7; z$8; &0; &0])` THEN
  ABBREV_TAC
   `BF = \z:real^8. frechet_derivative (G:real^8->complex) (at z)
                      (vector[--(z$4); z$3; &0; &0; --(z$8); z$7; &0; &0])`
            THEN
  ABBREV_TAC
   `AE = \z:real^8. frechet_derivative (G:real^8->complex) (at z)
                      (vector[&0; &0; z$1; z$2; &0; &0; z$5; z$6])` THEN
  ABBREV_TAC
   `BE = \z:real^8. frechet_derivative (G:real^8->complex) (at z)
                      (vector[&0; &0; --(z$2); z$1; &0; &0; --(z$6); z$5])`
            THEN
  SUBGOAL_THEN
   `(!z:real^8. (AF:real^8->complex) differentiable (at z)) /\
    (!z:real^8. (BF:real^8->complex) differentiable (at z)) /\
    (!z:real^8. (AE:real^8->complex) differentiable (at z)) /\
    (!z:real^8. (BE:real^8->complex) differentiable (at z))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^8)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    MAP_EVERY EXPAND_TAC ["AF"; "BF"; "AE"; "BE"] THENL
     [MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
       (ISPECL [`G:real^8->complex`; `&1`; `&1`; `&0`; `&0`; `&1`; `&1`;
                `&0`; `&0`; `3`; `4`; `1`; `1`; `7`; `8`; `1`; `1`]
        SMOOTH_COMPACT_LINEAR_FIELD_8));
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
       (ISPECL [`G:real^8->complex`; `-- &1`; `&1`; `&0`; `&0`; `-- &1`;
                `&1`; `&0`; `&0`; `4`; `3`; `1`; `1`; `8`; `7`; `1`; `1`]
        SMOOTH_COMPACT_LINEAR_FIELD_8));
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
       (ISPECL [`G:real^8->complex`; `&0`; `&0`; `&1`; `&1`; `&0`; `&0`;
                `&1`; `&1`; `1`; `1`; `1`; `2`; `1`; `1`; `5`; `6`]
        SMOOTH_COMPACT_LINEAR_FIELD_8));
      MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
       (ISPECL [`G:real^8->complex`; `&0`; `&0`; `-- &1`; `&1`; `&0`; `&0`;
                `-- &1`; `&1`; `1`; `1`; `2`; `1`; `1`; `1`; `6`; `5`]
        SMOOTH_COMPACT_LINEAR_FIELD_8))] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `VF = \z:real^8. Cx(&1 / &2) *
                    ((AF:real^8->complex) z - ii * (BF:real^8->complex) z)`
            THEN
  ABBREV_TAC
   `VE = \z:real^8. Cx(&1 / &2) *
                    ((AE:real^8->complex) z - ii * (BE:real^8->complex) z)`
            THEN
  (* the first derivatives in coordinates *)
  SUBGOAL_THEN
   `(!z:real^8. (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul complex_ring
     (ring_mat2 (complex((z:real^8)$1,(z:real^8)$2))
     (complex((z:real^8)$3,(z:real^8)$4)) (complex((z:real^8)$5,(z:real^8)$6))
     (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
     (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at (lift(&0))) then
     vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring (ring_mat2
     (complex((z:real^8)$1,(z:real^8)$2)) (complex((z:real^8)$3,(z:real^8)$4))
     (complex((z:real^8)$5,(z:real^8)$6))
     (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
     (Cx(&0)) (Cx(drop t)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if
     (\t:real^1. ph(ring_matrix_mul complex_ring (ring_mat2
     (complex((z:real^8)$1,(z:real^8)$2)) (complex((z:real^8)$3,(z:real^8)$4))
     (complex((z:real^8)$5,(z:real^8)$6))
     (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
     (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) differentiable (at (lift(&0))) then
     vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring (ring_mat2
     (complex((z:real^8)$1,(z:real^8)$2)) (complex((z:real^8)$3,(z:real^8)$4))
     (complex((z:real^8)$5,(z:real^8)$6))
     (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
     (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else Cx(&0)))) =
     (VF:real^8->complex) z) /\
    (!z:real^8. (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul complex_ring
      (ring_mat2 (complex((z:real^8)$1,(z:real^8)$2))
      (complex((z:real^8)$3,(z:real^8)$4)) (complex((z:real^8)$5,(z:real^8)$6))
      (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
      (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0))) then
      vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring (ring_mat2
      (complex((z:real^8)$1,(z:real^8)$2)) (complex((z:real^8)$3,(z:real^8)$4))
      (complex((z:real^8)$5,(z:real^8)$6))
      (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
      (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if
      (\t:real^1. ph(ring_matrix_mul complex_ring (ring_mat2
      (complex((z:real^8)$1,(z:real^8)$2)) (complex((z:real^8)$3,(z:real^8)$4))
      (complex((z:real^8)$5,(z:real^8)$6))
      (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
      (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring
      (ring_mat2 (complex((z:real^8)$1,(z:real^8)$2))
      (complex((z:real^8)$3,(z:real^8)$4)) (complex((z:real^8)$5,(z:real^8)$6))
      (complex((z:real^8)$7,(z:real^8)$8)):complex^2^2) (ring_mat2 (Cx(&1))
      (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)))) =
      (VE:real^8->complex) z)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["VF"; "VE"; "AF"; "BF"; "AE"; "BE"] THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN
    MP_TAC(ISPECL [`ph:complex^2^2->complex`; `G:real^8->complex`;
                   `z:real^8`] CR_ADELIC_DD_GL2C_FIELDS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:real^8. (VF:real^8->complex) differentiable (at z)) /\
    (!z:real^8. (VE:real^8->complex) differentiable (at z))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["VF"; "VE"] THEN CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC CR_ADELIC_DIFFERENTIABLE_COMPLEX_LMUL THEN
    MATCH_MP_TAC DIFFERENTIABLE_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CR_ADELIC_DIFFERENTIABLE_COMPLEX_LMUL THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `x:complex^2^2` THEN
  ABBREV_TAC `y:real^8 = (vector[Re(((x:complex^2^2):complex^2^2)$1$1);
    Im(((x:complex^2^2):complex^2^2)$1$1);
    Re(((x:complex^2^2):complex^2^2)$1$2);
    Im(((x:complex^2^2):complex^2^2)$1$2);
    Re(((x:complex^2^2):complex^2^2)$2$1);
    Im(((x:complex^2^2):complex^2^2)$2$1);
    Re(((x:complex^2^2):complex^2^2)$2$2);
    Im(((x:complex^2^2):complex^2^2)$2$2)]:real^8)` THEN
  SUBGOAL_THEN `x:complex^2^2 = (ring_mat2 (complex((y:real^8)$1,(y:real^8)$2))
    (complex((y:real^8)$3,(y:real^8)$4)) (complex((y:real^8)$5,(y:real^8)$6))
    (complex((y:real^8)$7,(y:real^8)$8)):complex^2^2)` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[CR_ADELIC_C8_COORDS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul
     complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))))
     differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
     ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop
     t)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
     ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)
     * ii) (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
     (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0))
     (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else Cx(&0))))`;
     `VF:real^8->complex`; `y:real^8`]
   CR_ADELIC_DD_GL2C_FIELDS) THEN
  MP_TAC(ISPECL
   [`\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul
     complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))))
     differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
     ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t))
     (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
     ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) * ii)
     (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
     (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop
     t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0))))`;
     `VE:real^8->complex`; `y:real^8`]
   CR_ADELIC_DD_GL2C_FIELDS) THEN
  MP_TAC(ISPECL [`ph:complex^2^2->complex`; `G:real^8->complex`; `y:real^8`]
    CR_ADELIC_DD_GL2C_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th;
                                   CONJUNCT1(CONJUNCT2 th)]) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1(funpow 4 CONJUNCT2 th); funpow 5 CONJUNCT2 th]) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th);
                CONJUNCT1(funpow 3 CONJUNCT2 th)]) THEN
  CR_ADELIC_UNABBREV_TAC ["VF"; "VE"] THEN
  ASM_SIMP_TAC[ETA_AX; CR_ADELIC_FRECHET_DERIVATIVE_HALF_WIRTINGER] THEN
  CR_ADELIC_UNABBREV_TAC ["AF"; "BF"; "AE"; "BE"] THEN
  ASM_SIMP_TAC[CR_ADELIC_FRECHET_DERIVATIVE_LINEAR_FIELD;
               CR_ADELIC_LINEAR_FIELDS_8] THEN
  REWRITE_TAC[VECTOR_8_LOCAL] THEN
  (* the second derivatives cancel by symmetry *)
  MAP_EVERY (fun (a,b) ->
    MP_TAC(ISPECL [`G:real^8->complex`; `y:real^8`; a; b]
      CR_ADELIC_FRECHET_DERIVATIVE_SECOND_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
   [`vector[&0; &0; (y:real^8)$1; y$2; &0; &0; y$5; y$6]:real^8`,
    `vector[(y:real^8)$3; y$4; &0; &0; y$7; y$8; &0; &0]:real^8`;
    `vector[&0; &0; (y:real^8)$1; y$2; &0; &0; y$5; y$6]:real^8`,
    `vector[--((y:real^8)$4); y$3; &0; &0; --(y$8); y$7; &0; &0]:real^8`;
    `vector[&0; &0; --((y:real^8)$2); y$1; &0; &0; --(y$6); y$5]:real^8`,
    `vector[(y:real^8)$3; y$4; &0; &0; y$7; y$8; &0; &0]:real^8`;
    `vector[&0; &0; --((y:real^8)$2); y$1; &0; &0; --(y$6); y$5]:real^8`,
    `vector[--((y:real^8)$4); y$3; &0; &0; --(y$8); y$7; &0; &0]:real^8`] THEN
  (* the first order terms *)
  MP_TAC(ISPECL [`G:real^8->complex`; `at (y:real^8)`]
    LINEAR_FRECHET_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frechet_derivative (G:real^8->complex) (at y)
      (vector[y$1; y$2; &0; &0; y$5; y$6; &0; &0]) =
    frechet_derivative G (at y)
      (vector[&0; &0; y$3; y$4; &0; &0; y$7; y$8]) +
    frechet_derivative G (at y)
      (vector[y$1; y$2; --(y$3); --(y$4); y$5; y$6; --(y$7); --(y$8)]) /\
    frechet_derivative (G:real^8->complex) (at y)
      (vector[--(y$2); y$1; &0; &0; --(y$6); y$5; &0; &0]) =
    frechet_derivative G (at y)
      (vector[&0; &0; --(y$4); y$3; &0; &0; --(y$8); y$7]) +
    frechet_derivative G (at y)
      (vector[--(y$2); y$1; y$4; --(y$3); --(y$6); y$5; y$8; --(y$7)]) /\
    frechet_derivative (G:real^8->complex) (at y)
      (vector[--(y$1); --(y$2); &0; &0; --(y$5); --(y$6); &0; &0]) =
    frechet_derivative G (at y)
      (vector[&0; &0; --(y$3); --(y$4); &0; &0; --(y$7); --(y$8)]) -
    frechet_derivative G (at y)
      (vector[y$1; y$2; --(y$3); --(y$4); y$5; y$6; --(y$7); --(y$8)])`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP LINEAR_ADD th);
                  GSYM(MATCH_MP LINEAR_SUB th)]) THEN
    REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
             VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_NEG_NEG] THEN
  CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING);;

(* The left derivatives at the complex place in terms of right derivatives   *)
(* at the transposed point.                                                  *)
let CR_ADELIC_COMPLEX_TRANSP_MAT2 = prove
 (`!a b c d:complex. ((lambda i j. (ring_mat2 a b c
   d:complex^2^2)$j$i):complex^2^2) = ring_mat2 a c b d`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_MAT2_COMPONENT]);;

let CR_ARCH_LEFT_LEVEL_COMPLEX = prove
 (`!(l:B ring) (w:B->real).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
     ==> !(q:((B->complex)->complex)^2^2->complex) (R:complex^2^2->complex).
           (!x. x IN group_carrier(general_linear_group(infinite_adele_ring
            (l:B ring)):(((B->complex)->complex)^2^2)group) ==> q x = R
            ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            x:complex^2^2)$j$i):complex^2^2))
           ==> !g. g IN group_carrier(general_linear_group(infinite_adele_ring
            (l:B ring)):(((B->complex)->complex)^2^2)group)
                   ==> (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l w (ring_mat2
            (cexp(Cx(--(drop t)))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(--(drop
            t))))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. q(ring_matrix_mul
            (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at
            l w (ring_mat2 (cexp(Cx(--(drop t)))) (Cx(&0)) (Cx(&0))
            (cexp(--Cx(--(drop t))))))$i$j)):((B->complex)->complex)^2^2) g))
            (at (lift(&0))) else Cx(&0)) = --(if (\t:real^1. R(ring_matrix_mul
            complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (cexp(Cx(drop t)))
            (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. R(ring_matrix_mul
            complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (cexp(Cx(drop t)))
            (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at (lift(&0))) else
            Cx(&0)) /\
                       (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l w (ring_mat2
            (cexp(Cx(--(drop t)) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(--(drop
            t)) * ii)))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable
            (at (lift(&0))) then vector_derivative (\t:real^1.
            q(ring_matrix_mul (infinite_adele_ring (l:B ring)) ((lambda i j.
            FST((arch_gl_incl_at l w (ring_mat2 (cexp(Cx(--(drop t)) * ii))
            (Cx(&0)) (Cx(&0)) (cexp(--(Cx(--(drop t)) *
            ii)))))$i$j)):((B->complex)->complex)^2^2) g)) (at (lift(&0))) else
            Cx(&0)) = --(if (\t:real^1. R(ring_matrix_mul complex_ring ((lambda
            i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (cexp(Cx(drop t) * ii))
            (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii)))))) differentiable (at
            (lift(&0))) then vector_derivative (\t:real^1. R(ring_matrix_mul
            complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (cexp(Cx(drop t) * ii))
            (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii)))))) (at (lift(&0)))
            else Cx(&0)) /\
                       (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l w (ring_mat2
            (Cx(&1)) (Cx(--(drop t))) (Cx(&0))
            (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable
            (at (lift(&0))) then vector_derivative (\t:real^1.
            q(ring_matrix_mul (infinite_adele_ring (l:B ring)) ((lambda i j.
            FST((arch_gl_incl_at l w (ring_mat2 (Cx(&1)) (Cx(--(drop t)))
            (Cx(&0)) (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) (at
            (lift(&0))) else Cx(&0)) = --(if (\t:real^1. R(ring_matrix_mul
            complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(&0))
            (Cx(drop t)) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. R(ring_matrix_mul complex_ring
            ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(&0))
            (Cx(drop t)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) /\
                       (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l w (ring_mat2
            (Cx(&1)) (Cx(--(drop t)) * ii) (Cx(&0))
            (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable
            (at (lift(&0))) then vector_derivative (\t:real^1.
            q(ring_matrix_mul (infinite_adele_ring (l:B ring)) ((lambda i j.
            FST((arch_gl_incl_at l w (ring_mat2 (Cx(&1)) (Cx(--(drop t)) * ii)
            (Cx(&0)) (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) (at
            (lift(&0))) else Cx(&0)) = --(if (\t:real^1. R(ring_matrix_mul
            complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(&0))
            (Cx(drop t) * ii) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. R(ring_matrix_mul complex_ring
            ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(&0))
            (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) /\
                       (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l w (ring_mat2
            (Cx(&1)) (Cx(&0)) (Cx(--(drop t)))
            (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable
            (at (lift(&0))) then vector_derivative (\t:real^1.
            q(ring_matrix_mul (infinite_adele_ring (l:B ring)) ((lambda i j.
            FST((arch_gl_incl_at l w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop
            t))) (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) (at
            (lift(&0))) else Cx(&0)) = --(if (\t:real^1. R(ring_matrix_mul
            complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(drop t))
            (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. R(ring_matrix_mul complex_ring
            ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(drop t))
            (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) /\
                       (if (\t:real^1. q(ring_matrix_mul (infinite_adele_ring
            (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l w (ring_mat2
            (Cx(&1)) (Cx(&0)) (Cx(--(drop t)) * ii)
            (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable
            (at (lift(&0))) then vector_derivative (\t:real^1.
            q(ring_matrix_mul (infinite_adele_ring (l:B ring)) ((lambda i j.
            FST((arch_gl_incl_at l w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop
            t)) * ii) (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) (at
            (lift(&0))) else Cx(&0)) = --(if (\t:real^1. R(ring_matrix_mul
            complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(drop t) *
            ii) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0))) then
            vector_derivative (\t:real^1. R(ring_matrix_mul complex_ring
            ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 (Cx(&1)) (Cx(drop t) *
            ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "tr" o MATCH_MP CR_ARCH_LEFT_TRANSLATE_COMPLEX) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `g:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a b c d:complex.
      ~(a * d - b * c = Cx(&0))
      ==> (q:((B->complex)->complex)^2^2->complex)
          (ring_matrix_mul (infinite_adele_ring l)
             ((lambda i j. FST((arch_gl_incl_at (l:B ring) w
                 (ring_mat2 a b c d))$i$j))
              :((B->complex)->complex)^2^2) g) =
          (R:complex^2^2->complex)
          (ring_matrix_mul complex_ring ((lambda i j. ((ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            g:complex^2^2)$j$i):complex^2^2) (ring_mat2 a c b d))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "tr" (MP_TAC o SPECL
     [`q:((B->complex)->complex)^2^2->complex`; `R:complex^2^2->complex`;
      `ring_mat2 a b c d:complex^2^2`; `g:((B->complex)->complex)^2^2`]) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2;
                    CR_ADELIC_COMPLEX_TRANSP_MAT2];
    ALL_TAC] THEN
  REMOVE_THEN "tr" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!z. ~(cexp z * cexp(--z) - Cx(&0) * Cx(&0) = Cx(&0))) /\
    (!b. ~(Cx(&1) * Cx(&1) - b * Cx(&0) = Cx(&0))) /\
    (!c. ~(Cx(&1) * Cx(&1) - Cx(&0) * c = Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD; COMPLEX_ADD_RINV; CEXP_0; COMPLEX_MUL_LZERO;
                COMPLEX_MUL_RZERO; COMPLEX_MUL_LID; COMPLEX_SUB_RZERO;
                CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY (fun tm ->
    MP_TAC(REWRITE_RULE[DROP_NEG] (BETA_RULE(ISPEC tm
      CR_ADELIC_DERIVATIVE_OR_ZERO_REFLECT))) THEN
    DISCH_THEN SUBST1_TAC)
   [`\t:real^1. (R:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (g:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t)))))`;
    `\t:real^1. (R:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (g:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii)))))`;
    `\t:real^1. (R:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (g:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))`;
    `\t:real^1. (R:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (g:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))`;
    `\t:real^1. (R:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (g:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))`;
    `\t:real^1. (R:complex^2^2->complex)
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (g:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))`] THEN
  REWRITE_TAC[]);;

(* The left Casimir operator at the complex place of a bi-invariant test     *)
(* factor is the holomorphic right Casimir operator of its function on       *)
(* GL2(C).                                                                   *)
let CR_ARCH_LEFT_CASIMIR_COMPLEX_GEN = prove
 (`!(l:B ring) (w:B->real) (ph:complex^2^2->complex)
    (phia:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\ smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group) ==> phia x =
       ph((ring_matrix_map (\z:(B->complex)->complex. z
       (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2) x))
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group)
             ==> arch_left_casimir l w phia x = local_casimir_hol ph
            ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ph:complex^2^2->complex` CR_CASIMIR_HOL_U2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ph:complex^2^2->complex` CR_ADELIC_U2_BI_INVARIANT_TRANSP) THEN
  MP_TAC(ISPEC `local_casimir_hol (ph:complex^2^2->complex)`
    CR_ADELIC_U2_BI_INVARIANT_TRANSP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_LEFT_LEVEL_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lev") THEN
  USE_THEN "lev" (MP_TAC o SPECL
   [`phia:((B->complex)->complex)^2^2->complex`;
    `ph:complex^2^2->complex`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(LABEL_TAC "l1")] THEN
  USE_THEN "lev" (MP_TAC o BETA_RULE o SPECL
   [`\g:((B->complex)->complex)^2^2.
        Cx(&1 / &2) *
        ((if (\t:real^1.
          (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l
          w (ring_mat2 (cexp(Cx(--(drop t)))) (Cx(&0)) (Cx(&0))
          (cexp(--Cx(--(drop t))))))$i$j)):((B->complex)->complex)^2^2) g))
          differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
          (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l
          w (ring_mat2 (cexp(Cx(--(drop t)))) (Cx(&0)) (Cx(&0))
          (cexp(--Cx(--(drop t))))))$i$j)):((B->complex)->complex)^2^2) g)) (at
          (lift(&0))) else Cx(&0)) -
         ii * (if (\t:real^1.
           (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
           (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at
           l w (ring_mat2 (cexp(Cx(--(drop t)) * ii)) (Cx(&0)) (Cx(&0))
           (cexp(--(Cx(--(drop t)) * ii)))))$i$j)):((B->complex)->complex)^2^2)
           g)) differentiable (at (lift(&0))) then vector_derivative
           (\t:real^1.
           (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
           (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at
           l w (ring_mat2 (cexp(Cx(--(drop t)) * ii)) (Cx(&0)) (Cx(&0))
           (cexp(--(Cx(--(drop t)) * ii)))))$i$j)):((B->complex)->complex)^2^2)
           g)) (at (lift(&0))) else Cx(&0)))`;
    `\z:complex^2^2. --(Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at
      (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
      (at (lift(&0))) else Cx(&0))))`]) THEN
  ANTS_TAC THENL
   [USE_THEN "l1" (fun th -> SIMP_TAC[th]) THEN REPEAT STRIP_TAC THEN
    CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(LABEL_TAC "l2h")] THEN
  USE_THEN "lev" (MP_TAC o BETA_RULE o SPECL
   [`\g:((B->complex)->complex)^2^2.
        Cx(&1 / &2) *
        ((if (\t:real^1.
          (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l
          w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop t)))
          (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable (at
          (lift(&0))) then vector_derivative (\t:real^1.
          (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
          (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at l
          w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop t)))
          (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) (at (lift(&0)))
          else Cx(&0)) -
         ii * (if (\t:real^1.
           (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
           (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at
           l w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop t)) * ii)
           (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) differentiable (at
           (lift(&0))) then vector_derivative (\t:real^1.
           (phia:((B->complex)->complex)^2^2->complex)(ring_matrix_mul
           (infinite_adele_ring (l:B ring)) ((lambda i j. FST((arch_gl_incl_at
           l w (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(--(drop t)) * ii)
           (Cx(&1))))$i$j)):((B->complex)->complex)^2^2) g)) (at (lift(&0)))
           else Cx(&0)))`;
    `\z:complex^2^2. --(Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) -
      ii * (if (\t:real^1. (ph:complex^2^2->complex)(ring_matrix_mul
      complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else
      Cx(&0))))`]) THEN
  ANTS_TAC THENL
   [USE_THEN "l1" (fun th -> SIMP_TAC[th]) THEN REPEAT STRIP_TAC THEN
    CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(LABEL_TAC "l2f")] THEN
  X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[arch_left_casimir] THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  REMOVE_THEN "l1" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
  REMOVE_THEN "l2h" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
  REMOVE_THEN "l2f" (MP_TAC o SPEC `x:((B->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th);
                                   CONJUNCT1(funpow 3 CONJUNCT2 th)]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  MAP_EVERY (fun tm ->
    MP_TAC(BETA_RULE(ISPEC tm CR_ADELIC_DERIVATIVE_OR_ZERO_NEG)) THEN
    DISCH_THEN SUBST1_TAC)
   [`\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
     differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at
     (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
     differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
     (at (lift(&0))) else Cx(&0)))))
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (x:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
            t)))))`;
    `\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at
      (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
      (at (lift(&0))) else Cx(&0)))))
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (x:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
            (cexp(--(Cx(drop t) * ii)))))`;
    `\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) -
      ii * (if (\t:real^1. (ph:complex^2^2->complex)(ring_matrix_mul
      complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else
      Cx(&0)))))
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (x:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))`;
    `\t:real^1. (\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) -
      ii * (if (\t:real^1. (ph:complex^2^2->complex)(ring_matrix_mul
      complex_ring z (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1))))) (at (lift(&0))) else
      Cx(&0)))))
        (ring_matrix_mul complex_ring
           ((lambda i j. ((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (x:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))`] THEN
  FIRST_ASSUM(fun th ->
    if free_in `local_casimir_hol` (concl th) && is_forall(concl th)
    then GEN_REWRITE_TAC RAND_CONV [GSYM th] else NO_TAC) THEN
  REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  MP_TAC(BETA_RULE(SPEC `((lambda i j. ((ring_matrix_map
    (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
    w)):((B->complex)->complex)^2^2->complex^2^2)
    (x:((B->complex)->complex)^2^2):complex^2^2)$j$i):complex^2^2)`
   (MATCH_MP CR_ADELIC_LOCAL_HOL_COMMUTATOR
     (ASSUME `smooth_compact_gl2c (ph:complex^2^2->complex)`)))) THEN
  CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Closure of the smooth compactly supported functions on GL2(R) under       *)
(* linear combinations; additivity of local_casimir_real on them; the        *)
(* holomorphic Casimir operator at the singular matrices.                    *)
(* ------------------------------------------------------------------------- *)

let CR_ADELIC_SMOOTH_COMPACT_GL2R_LINEAR = prove
 (`!(f:real^2^2->complex) (g:real^2^2->complex) (a:complex) (b:complex).
     smooth_compact_gl2r f /\ smooth_compact_gl2r g
     ==> smooth_compact_gl2r (\x. a * f x + b * g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `f:real^2^2->complex` SMOOTH_COMPACT_GL2R_UNIV) THEN
  MP_TAC(SPEC `g:real^2^2->complex` SMOOTH_COMPACT_GL2R_UNIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `smooth_compact_gl2r (f:real^2^2->complex)` THEN
  UNDISCH_TAC `smooth_compact_gl2r (g:real^2^2->complex)` THEN
  REWRITE_TAC[smooth_compact_gl2r] THEN
  DISCH_THEN(X_CHOOSE_THEN `kg:real^4->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:real^4->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^4)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_ON_ADD THEN
    REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_ON_COMPLEX_LMUL_UNIV THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(kf:real^4->bool) UNION kg` THEN
    ASM_SIMP_TAC[COMPACT_UNION; IN_UNION; DE_MORGAN_THM] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* The right Casimir operator of GL2(R) in the coordinates real^4 (the       *)
(* formula of LOCAL_CASIMIR_REAL_RING_MAT2 of archcasimir.ml with its vector *)
(* fields written out).                                                      *)
let CR_ADELIC_LOCAL_CASIMIR_REAL_COORDS = prove
 (`!(h:real^2^2->complex).
     smooth_compact_gl2r h
     ==> (!z:real^4. (\p:real^4. h (ring_mat2 ((p:real^4)$1) ((p:real^4)$2)
       ((p:real^4)$3) ((p:real^4)$4):real^2^2)) differentiable (at z)) /\
         (!z:real^4.
            (\q:real^4. frechet_derivative (\p:real^4. h (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2)) (at q)
                          (vector[q$1; --(q$2); q$3; --(q$4)]))
            differentiable (at z)) /\
         (!z:real^4.
            (\q:real^4. frechet_derivative (\p:real^4. h (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2)) (at q)
                          (vector[q$2; &0; q$4; &0]))
            differentiable (at z)) /\
         (!y:real^4.
            local_casimir_real h (ring_mat2 ((y:real^4)$1) ((y:real^4)$2)
            ((y:real^4)$3) ((y:real^4)$4):real^2^2) =
            --((Cx(&1 / &4) *
                frechet_derivative
                  (\q:real^4. frechet_derivative (\p:real^4. h (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2)) (at q)
                                (vector[q$1; --(q$2); q$3; --(q$4)]))
                  (at y) (vector[y$1; --(y$2); y$3; --(y$4)]) -
                Cx(&1 / &2) *
                frechet_derivative (\p:real^4. h (ring_mat2 ((p:real^4)$1)
            ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at y)
                  (vector[y$1; --(y$2); y$3; --(y$4)])) +
               frechet_derivative
                 (\q:real^4. frechet_derivative (\p:real^4. h (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2)) (at q)
                               (vector[q$2; &0; q$4; &0]))
                 (at y) (vector[&0; y$1; &0; y$3])))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `G = \p:real^4. (h:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
    ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)` THEN
  SUBGOAL_THEN `!z:real^4. (h:real^2^2->complex) (ring_mat2 ((z:real^4)$1)
    ((z:real^4)$2) ((z:real^4)$3) ((z:real^4)$4):real^2^2) = G z`
  ASSUME_TAC THENL [EXPAND_TAC "G" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real^2^2->complex`; `G:real^4->complex`]
    CR_ADELIC_LOCAL_REAL_FIRST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
   (ISPECL [`G:real^4->complex`; `&1`; `-- &1`; `&1`; `-- &1`;
            `1`; `2`; `3`; `4`] SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(REWRITE_RULE[REAL_MUL_LID; REAL_MUL_LNEG; REAL_MUL_LZERO]
   (ISPECL [`G:real^4->complex`; `&1`; `&0`; `&1`; `&0`;
            `2`; `1`; `4`; `1`] SMOOTH_COMPACT_LINEAR_FIELD_4)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    MATCH_MP_TAC SMOOTH_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `(:real^4)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`h:real^2^2->complex`; `G:real^4->complex`;
      `\q:real^4. frechet_derivative (G:real^4->complex) (at q)
                    (vector[q$1; --(q$2); q$3; --(q$4)])`;
      `\r:real^4. frechet_derivative
          (\q:real^4. frechet_derivative (G:real^4->complex) (at q)
                        (vector[q$1; --(q$2); q$3; --(q$4)])) (at r)
          (vector[r$1; --(r$2); r$3; --(r$4)])`;
      `\q:real^4. frechet_derivative (G:real^4->complex) (at q)
                    (vector[q$2; &0; q$4; &0])`;
      `\r:real^4. frechet_derivative
          (\q:real^4. frechet_derivative (G:real^4->complex) (at q)
                        (vector[q$2; &0; q$4; &0])) (at r)
          (vector[&0; r$1; &0; r$3])`;
      `y:real^4`] LOCAL_CASIMIR_REAL_RING_MAT2)) THEN
    ASM_REWRITE_TAC[]]);;

let CR_ADELIC_LOCAL_CASIMIR_REAL_ADD = prove
 (`!(f:real^2^2->complex) (g:real^2^2->complex).
     smooth_compact_gl2r f /\ smooth_compact_gl2r g
     ==> local_casimir_real (\y. f y + g y) =
         (\y. local_casimir_real f y + local_casimir_real g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `g:real^2^2->complex`;
                 `Cx(&1)`; `Cx(&1)`] CR_ADELIC_SMOOTH_COMPACT_GL2R_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(SPEC `\y:real^2^2. (f:real^2^2->complex) y + g y`
    CR_ADELIC_LOCAL_CASIMIR_REAL_COORDS) THEN
  MP_TAC(SPEC `g:real^2^2->complex` CR_ADELIC_LOCAL_CASIMIR_REAL_COORDS) THEN
  MP_TAC(SPEC `f:real^2^2->complex` CR_ADELIC_LOCAL_CASIMIR_REAL_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (CONJUNCTS_THEN2
   (LABEL_TAC "fh") (CONJUNCTS_THEN2 (LABEL_TAC "ff") (LABEL_TAC "fc")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (CONJUNCTS_THEN2
   (LABEL_TAC "gh") (CONJUNCTS_THEN2 (LABEL_TAC "gf") (LABEL_TAC "gc")))) THEN
  DISCH_THEN(LABEL_TAC "sc" o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!(q:real^4) (w:real^4).
      frechet_derivative
        (\p:real^4. (f:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
          ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2) + g (ring_mat2
          ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
          ((p:real^4)$4):real^2^2)) (at q) w =
      frechet_derivative (\p:real^4. f (ring_mat2 ((p:real^4)$1) ((p:real^4)$2)
        ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q) w +
      frechet_derivative (\p:real^4. g (ring_mat2 ((p:real^4)$1) ((p:real^4)$2)
        ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q) w`
  (LABEL_TAC "s1") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`\p:real^4. (f:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
       ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)`;
      `\p:real^4. (g:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
        ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)`; `q:real^4`;
        `w:real^4`]
     CR_ADELIC_FRECHET_DERIVATIVE_ADD)) THEN
    ANTS_TAC THENL
     [USE_THEN "f0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "g0" (fun th -> REWRITE_TAC[th]);
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(y:real^4) (w:real^4).
      frechet_derivative
        (\q:real^4.
           frechet_derivative (\p:real^4. (f:real^2^2->complex) (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2))
             (at q) (vector[q$1; --(q$2); q$3; --(q$4)]) +
           frechet_derivative (\p:real^4. (g:real^2^2->complex) (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2))
             (at q) (vector[q$1; --(q$2); q$3; --(q$4)])) (at y) w =
      frechet_derivative
        (\q:real^4. frechet_derivative (\p:real^4. f (ring_mat2 ((p:real^4)$1)
          ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
                      (vector[q$1; --(q$2); q$3; --(q$4)])) (at y) w +
      frechet_derivative
        (\q:real^4. frechet_derivative (\p:real^4. g (ring_mat2 ((p:real^4)$1)
          ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
                      (vector[q$1; --(q$2); q$3; --(q$4)])) (at y) w) /\
    (!(y:real^4) (w:real^4).
      frechet_derivative
        (\q:real^4.
           frechet_derivative (\p:real^4. (f:real^2^2->complex) (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2))
             (at q) (vector[q$2; &0; q$4; &0]) +
           frechet_derivative (\p:real^4. (g:real^2^2->complex) (ring_mat2
            ((p:real^4)$1) ((p:real^4)$2) ((p:real^4)$3)
            ((p:real^4)$4):real^2^2))
             (at q) (vector[q$2; &0; q$4; &0])) (at y) w =
      frechet_derivative
        (\q:real^4. frechet_derivative (\p:real^4. f (ring_mat2 ((p:real^4)$1)
          ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
                      (vector[q$2; &0; q$4; &0])) (at y) w +
      frechet_derivative
        (\q:real^4. frechet_derivative (\p:real^4. g (ring_mat2 ((p:real^4)$1)
          ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
                      (vector[q$2; &0; q$4; &0])) (at y) w)`
  (LABEL_TAC "s2") THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`\q:real^4. frechet_derivative
            (\p:real^4. (f:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
            ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
            (vector[q$1; --(q$2); q$3; --(q$4)])`;
        `\q:real^4. frechet_derivative
            (\p:real^4. (g:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
            ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
            (vector[q$1; --(q$2); q$3; --(q$4)])`;
        `y:real^4`; `w:real^4`] CR_ADELIC_FRECHET_DERIVATIVE_ADD)) THEN
      ANTS_TAC THENL
       [USE_THEN "fh" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "gh" (fun th -> REWRITE_TAC[th]);
        DISCH_THEN ACCEPT_TAC];
      MP_TAC(BETA_RULE(ISPECL
       [`\q:real^4. frechet_derivative
            (\p:real^4. (f:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
            ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
            (vector[q$2; &0; q$4; &0])`;
        `\q:real^4. frechet_derivative
            (\p:real^4. (g:real^2^2->complex) (ring_mat2 ((p:real^4)$1)
            ((p:real^4)$2) ((p:real^4)$3) ((p:real^4)$4):real^2^2)) (at q)
            (vector[q$2; &0; q$4; &0])`;
        `y:real^4`; `w:real^4`] CR_ADELIC_FRECHET_DERIVATIVE_ADD)) THEN
      ANTS_TAC THENL
       [USE_THEN "ff" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "gf" (fun th -> REWRITE_TAC[th]);
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^2^2` THEN
  ABBREV_TAC `y:real^4 = vector[(x:real^2^2)$1$1; x$1$2; x$2$1; x$2$2]` THEN
  SUBGOAL_THEN `x:real^2^2 = (ring_mat2 ((y:real^4)$1) ((y:real^4)$2)
    ((y:real^4)$3) ((y:real^4)$4):real^2^2)` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[VECTOR_4] THEN
    MATCH_ACCEPT_TAC RING_MAT2_EXPAND;
    ALL_TAC] THEN
  USE_THEN "sc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "fc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "s1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "s2" (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC CR_ADELIC_ALPHA_NORM_CONV THEN CONV_TAC COMPLEX_RING);;

let CR_ADELIC_LOCAL_CASIMIR_HOL_SINGULAR = prove
 (`!(ph:complex^2^2->complex).
     (!c. ring_matrix_det complex_ring c = Cx(&0) ==> ph c = Cx(&0))
     ==> !c. ring_matrix_det complex_ring c = Cx(&0)
             ==> local_casimir_hol ph c = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z:complex^2^2.
      ring_matrix_det complex_ring z = Cx(&0)
      ==> (Cx(&1 / &2) * ((if (\t:real^1. ph(ring_matrix_mul complex_ring z
        (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
        differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
        ph(ring_matrix_mul complex_ring z (ring_mat2 (cexp(Cx(drop t)))
        (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at (lift(&0))) else Cx(&0))
        - ii * (if (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2
        (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) *
        ii)))))) differentiable (at (lift(&0))) then vector_derivative
        (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (cexp(Cx(drop
        t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii)))))) (at
        (lift(&0))) else Cx(&0)))) = Cx(&0) /\ (Cx(&1 / &2) * ((if (\t:real^1.
        ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop
        t)) (Cx(&1))))) differentiable (at (lift(&0))) then vector_derivative
        (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
        (Cx(&0)) (Cx(drop t)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) - ii *
        (if (\t:real^1. ph(ring_matrix_mul complex_ring z (ring_mat2 (Cx(&1))
        (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) differentiable (at (lift(&0)))
        then vector_derivative (\t:real^1. ph(ring_matrix_mul complex_ring z
        (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at
        (lift(&0))) else Cx(&0)))) = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex^2^2` THEN DISCH_TAC THEN
    MAP_EVERY (fun tm ->
      MP_TAC(BETA_RULE(ISPECL [`ph:complex^2^2->complex`; tm; `z:complex^2^2`]
        CR_ADELIC_DERIVATIVE_OR_ZERO_SINGULAR)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC)
     [`\t:real^1. (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0))
       (cexp(--Cx(drop t))))`; `\t:real^1. (ring_mat2 (cexp(Cx(drop t) * ii))
       (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))`; `\t:real^1. (ring_mat2
       (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1)))`;
      `\t:real^1. (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))`]
        THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `c:complex^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[local_casimir_hol] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  MAP_EVERY (fun (q,tm) ->
    MP_TAC(BETA_RULE(ISPECL [q; tm; `c:complex^2^2`]
      CR_ADELIC_DERIVATIVE_OR_ZERO_SINGULAR)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC)
   [`\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
     differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at
     (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
     differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
     (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
     (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
     (at (lift(&0))) else Cx(&0))))`,
    `\t:real^1. (ring_mat2 (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop
      t))))`;
    `\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t))) (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t)))))) (at
      (lift(&0))) else Cx(&0)) - ii * (if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))))
      (at (lift(&0))) else Cx(&0))))`,
    `\t:real^1. (ring_mat2 (cexp(Cx(drop t) * ii)) (Cx(&0)) (Cx(&0))
      (cexp(--(Cx(drop t) * ii))))`;
    `\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) -
      ii * (if (\t:real^1. (ph:complex^2^2->complex)(ring_matrix_mul
      complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else
      Cx(&0))))`,
    `\t:real^1. (ring_mat2 (Cx(&1)) (Cx(drop t)) (Cx(&0)) (Cx(&1)))`;
    `\z:complex^2^2. (Cx(&1 / &2) * ((if (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) differentiable (at (lift(&0)))
      then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(&0)) (Cx(drop t)) (Cx(&1))))) (at (lift(&0))) else Cx(&0)) -
      ii * (if (\t:real^1. (ph:complex^2^2->complex)(ring_matrix_mul
      complex_ring z (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1)))))
      differentiable (at (lift(&0))) then vector_derivative (\t:real^1.
      (ph:complex^2^2->complex)(ring_matrix_mul complex_ring z (ring_mat2
      (Cx(&1)) (Cx(&0)) (Cx(drop t) * ii) (Cx(&1))))) (at (lift(&0))) else
      Cx(&0))))`,
    `\t:real^1. (ring_mat2 (Cx(&1)) (Cx(drop t) * ii) (Cx(&0)) (Cx(&1)))`;
    `ph:complex^2^2->complex`, `\t:real^1. (ring_mat2 (cexp(Cx(drop t)))
      (Cx(&0)) (Cx(&0)) (cexp(--Cx(drop t))))`;
    `ph:complex^2^2->complex`, `\t:real^1. (ring_mat2 (cexp(Cx(drop t) * ii))
      (Cx(&0)) (Cx(&0)) (cexp(--(Cx(drop t) * ii))))`] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COMPLEX_ADD_RID;
              COMPLEX_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* The adelic map: unfolding, local data of a test factor, and the clauses   *)
(* of the base change theorem one by one.                                    *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_BC = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real) (m:num)
    (phia:((B->complex)->complex)^2^2->complex) x.
     (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m phia) x =
     if x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) then Cx kap * cbd_real_bc m
       (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
       else phia(arch_inf_gl_incl_at (l:B ring) w c)) ((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x) else Cx(&0)`,
  REWRITE_TAC[cbd_real_arch_bc; ring_matrix_map]);;

let CR_ADELIC_SO2_BI_WEIGHT_CMUL = prove
 (`!(n:num) (c:complex) (f:real^2^2->complex).
     so2_bi_weight n f ==> so2_bi_weight n (\y. c * f y)`,
  REWRITE_TAC[so2_bi_weight] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CR_ARCH_CUT_LINEAR = prove
 (`!(l:B ring) (w:B->real) (phia:((B->complex)->complex)^2^2->complex)
    (psia:((B->complex)->complex)^2^2->complex) (a:complex) (b:complex).
     (\c:complex^2^2.
         if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
         else a * phia(arch_inf_gl_incl_at l w c) +
              b * psia(arch_inf_gl_incl_at l w c)) =
     (\c. a * (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then
       Cx(&0) else phia(arch_inf_gl_incl_at (l:B ring) w c)) c + b *
       (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
       else psia(arch_inf_gl_incl_at (l:B ring) w c)) c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CR_ADELIC_CASIMIR_SHIFT_CLAUSES = prove
 (`(!(k:A ring) (w:A->real) (lam:complex)
     (f:((A->complex)->complex)^2^2->complex).
      casimir_shift k w lam 0 f = f) /\
   (!(k:A ring) (w:A->real) (lam:complex) (j:num)
     (f:((A->complex)->complex)^2^2->complex).
      casimir_shift k w lam (SUC j) f =
      (\g. arch_left_casimir k w (casimir_shift k w lam j f) g -
           lam * casimir_shift k w lam j f g))`,
  REWRITE_TAC[casimir_shift; ITER]);;

(* The function on GL2(C) of a bi-invariant test factor of l.                *)
let CR_ARCH_LOCAL_DATA = prove
 (`!(l:B ring) (w:B->real) (phia:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia
     ==> ?ph:complex^2^2->complex.
           ph = (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0)
            then Cx(&0) else phia(arch_inf_gl_incl_at (l:B ring) w c)) /\
           smooth_compact_gl2c ph /\ cbd_real_u2_bi_invariant ph /\
           su2_bi_invariant ph /\
           (!x. x IN group_carrier(general_linear_group(infinite_adele_ring
            (l:B ring)):(((B->complex)->complex)^2^2)group) ==>
            ph((ring_matrix_map (\z:(B->complex)->complex. z
            (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2) x) = phia x) /\
           (!c. ring_matrix_det complex_ring c = Cx(&0) ==> ph c = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `(\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then
    Cx(&0) else phia(arch_inf_gl_incl_at (l:B ring) w c))` THEN REWRITE_TAC[]
    THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`;
                 `phia:((B->complex)->complex)^2^2->complex`]
    CR_ARCH_TEST_FACTOR_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CR_U2_IMP_SU2_BI_INVARIANT THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* In a goal: choose the function of phia, replace (\c:complex^2^2. if
  ring_matrix_det complex_ring c = Cx(&0) then Cx(&0) else
  phia(arch_inf_gl_incl_at (l:B ring) w c)) by it and keep  *)
(* its properties (and the equation, as a rewrite rule for later).           *)
let CR_ADELIC_LOCAL_DATA_TAC phia ph =
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`; phia] CR_ARCH_LOCAL_DATA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN ph (CONJUNCTS_THEN2
    (fun th -> SUBST_ALL_TAC(SYM th) THEN ASSUME_TAC(SYM th))
    STRIP_ASSUME_TAC));;

let CR_ARCH_BC_LINEAR = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real) (m:num)
    (phia:((B->complex)->complex)^2^2->complex)
    (psia:((B->complex)->complex)^2^2->complex) (a:complex) (b:complex).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\ (m = 0 \/ m = 1) /\ is_arch_test_factor (l:B ring) phia /\
       arch_bi_invariant l phia /\ is_arch_test_factor (l:B ring) psia /\
       arch_bi_invariant l psia
     ==> (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m (\x. a * phia x + b
       * psia x)) =
         (\x. a * (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m phia) x + b
           * (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m psia) x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM; CR_ARCH_BC] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  SUBST1_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `phia:((B->complex)->complex)^2^2->complex`;
    `psia:((B->complex)->complex)^2^2->complex`; `a:complex`; `b:complex`]
   CR_ARCH_CUT_LINEAR) THEN
  CR_ADELIC_LOCAL_DATA_TAC `phia:((B->complex)->complex)^2^2->complex`
                     `ph:complex^2^2->complex` THEN
  CR_ADELIC_LOCAL_DATA_TAC `psia:((B->complex)->complex)^2^2->complex`
                     `ps:complex^2^2->complex` THEN
  MP_TAC(ISPECL [`m:num`; `ph:complex^2^2->complex`;
                 `ps:complex^2^2->complex`; `a:complex`; `b:complex`]
    CR_BC_LINEAR) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CR_ARCH_BC_TEST_FACTOR = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real) (m:num)
    (phia:((B->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ number_field l /\ infinite_places l = {w} /\ real_infinite_places l =
       {} /\ (m = 0 \/ m = 1) /\ is_arch_test_factor (l:B ring) phia /\
       arch_bi_invariant l phia
     ==> is_arch_test_factor k (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap
       m phia) /\
         is_arch_factor_bi_finite k (arch_type_of_char (\(u0:A->real)
           (m0:complex^2^2). if u0 IN real_infinite_places (k:A ring) then
           arch_weight_char_real (-- &m) m0 else Cx(&1))) (cbd_real_arch_bc
           (k:A ring) (l:B ring) v w kap m phia)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(GEN `x:((A->complex)->complex)^2^2` (ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`; `m:num`;
    `phia:((B->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`] CR_ARCH_BC)) THEN
  DISCH_TAC THEN
  CR_ADELIC_LOCAL_DATA_TAC `phia:((B->complex)->complex)^2^2->complex`
                     `ph:complex^2^2->complex` THEN
  MP_TAC(ISPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`cbd_real_bc m (ph:complex^2^2->complex)`;
    `cbd_real_bc m (ph:complex^2^2->complex)`; `Cx kap`; `Cx(&0)`]
   CR_ADELIC_SMOOTH_COMPACT_GL2R_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; ARITH_EQ] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CR_ARCH_TEST_FACTOR_OF_GL2R THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->real`;
      `\y:real^2^2. Cx kap * cbd_real_bc m (ph:complex^2^2->complex) y`] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CR_ARCH_KTYPE_OF_WEIGHT THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->real`;
      `\y:real^2^2. Cx kap * cbd_real_bc m (ph:complex^2^2->complex) y`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC CR_ADELIC_SO2_BI_WEIGHT_CMUL THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

let CR_ARCH_BC_SUM = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real)
    (phia:((B->complex)->complex)^2^2->complex) (ws:int->bool).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ number_field l /\ infinite_places l = {w} /\ real_infinite_places l =
       {} /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia /\
       FINITE ws /\ &0 IN ws /\ -- &1 IN ws
     ==> is_arch_test_factor k (\x. (cbd_real_arch_bc (k:A ring) (l:B ring) v w
       kap 0 phia) x + (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 1 phia)
       x) /\
         is_arch_factor_bi_finite k (arch_type_weights k ws)
           (\x. (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 0 phia) x +
            (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 1 phia) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`; `0`;
    `phia:((B->complex)->complex)^2^2->complex`] CR_ARCH_BC_TEST_FACTOR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`; `1`;
    `phia:((B->complex)->complex)^2^2->complex`] CR_ARCH_BC_TEST_FACTOR) THEN
  ASM_REWRITE_TAC[ARITH_EQ; INT_NEG_0] THEN STRIP_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(GEN `x:((A->complex)->complex)^2^2` (ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`; `0`;
      `phia:((B->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`] CR_ARCH_BC)) THEN
    MP_TAC(GEN `x:((A->complex)->complex)^2^2` (ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`; `1`;
      `phia:((B->complex)->complex)^2^2->complex`;
      `x:((A->complex)->complex)^2^2`] CR_ARCH_BC)) THEN
    REPEAT DISCH_TAC THEN
    CR_ADELIC_LOCAL_DATA_TAC `phia:((B->complex)->complex)^2^2->complex`
                       `ph:complex^2^2->complex` THEN
    MP_TAC(ISPECL [`0`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
    MP_TAC(ISPECL [`1`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC CR_ARCH_TEST_FACTOR_OF_GL2R THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->real`;
      `\y:real^2^2. Cx kap * cbd_real_bc 0 (ph:complex^2^2->complex) y +
                    Cx kap * cbd_real_bc 1 ph y`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC CR_ADELIC_SMOOTH_COMPACT_GL2R_LINEAR THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC CR_ARCH_KTYPE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC CR_ARCH_KTYPE_WEIGHTS THENL
     [MAP_EVERY EXISTS_TAC [`v:A->real`; `&0:int`];
      MAP_EVERY EXISTS_TAC [`v:A->real`; `-- &1:int`]] THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

let CR_ARCH_BC_MATCHING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->real) (w:B->real)
    (kap:real) (phia:((B->complex)->complex)^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       galois_extension (k,l) h /\ extension_degree (k,l) h = 2 /\
       infinite_places k = {v} /\ v IN real_infinite_places k /\
       real_infinite_places l = {} /\ w IN infinite_places l /\ sg IN
       group_carrier(galois_group (k,l) h) /\ ~(!x. x IN ring_carrier l ==> sg
       x = x) /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l
       phia /\ kap = cbd_real_kappa (pushforward_measure (ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2)
       (group_carrier(general_linear_group real_ring:(real^2^2)group))
       (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
       (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2)
       (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
       (arch_haar_gl2 (l:B ring))) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> fa x = (cbd_real_arch_bc
       (k:A ring) (l:B ring) v w kap 0 phia) x + (cbd_real_arch_bc (k:A ring)
       (l:B ring) v w kap 1 phia) x)
     ==> are_matching_arch (k,l) h sg phia fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    CR_ARCH_QUADRATIC_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[CR_ARCH_BC] o check (fun th ->
    free_in `fa:((A->complex)->complex)^2^2->complex` (concl th))) THEN
  DISCH_TAC THEN
  CR_ADELIC_LOCAL_DATA_TAC `phia:((B->complex)->complex)^2^2->complex`
                     `ph:complex^2^2->complex` THEN
  MATCH_MP_TAC CR_ARCH_MATCHING_TRANSPORT THEN
  MAP_EVERY EXISTS_TAC
   [`v:A->real`; `w:B->real`; `ph:complex^2^2->complex`;
    `\y:real^2^2. Cx kap * (cbd_real_bc 0 (ph:complex^2^2->complex) y +
                            cbd_real_bc 1 ph y)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `kap:real`)) THEN
  MATCH_MP_TAC CR_MATCHING_LOCAL THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_REAL; CR_ARCH_HAAR_COMPLEX]);;

let CR_ARCH_LEFT_CASIMIR_TEST_FACTOR = prove
 (`!(l:B ring) (w:B->real) (phia:((B->complex)->complex)^2^2->complex).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia
     ==> is_arch_test_factor (l:B ring) (arch_left_casimir l w phia) /\
       arch_bi_invariant l (arch_left_casimir l w phia) /\
         (\c:complex^2^2. if ring_matrix_det complex_ring c = Cx(&0) then
           Cx(&0) else (arch_left_casimir l w phia)(arch_inf_gl_incl_at (l:B
           ring) w c)) = local_casimir_hol (\c:complex^2^2. if ring_matrix_det
           complex_ring c = Cx(&0) then Cx(&0) else phia(arch_inf_gl_incl_at
           (l:B ring) w c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CR_ADELIC_LOCAL_DATA_TAC `phia:((B->complex)->complex)^2^2->complex`
                     `ph:complex^2^2->complex` THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`; `ph:complex^2^2->complex`;
                 `phia:((B->complex)->complex)^2^2->complex`]
    CR_ARCH_LEFT_CASIMIR_COMPLEX_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPEC `ph:complex^2^2->complex` CR_CASIMIR_HOL_U2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `local_casimir_hol (ph:complex^2^2->complex)`;
    `arch_left_casimir (l:B ring) w phia`] CR_ARCH_TEST_FACTOR_OF_GL2C) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_COORD_COMPLEX_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:complex^2^2` THEN
  COND_CASES_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MP_TAC(ISPEC `ph:complex^2^2->complex`
      CR_ADELIC_LOCAL_CASIMIR_HOL_SINGULAR) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let CR_ARCH_TEST_FACTOR_LINEAR = prove
 (`!(l:B ring) (w:B->real) (phia:((B->complex)->complex)^2^2->complex)
    (psia:((B->complex)->complex)^2^2->complex) (a:complex) (b:complex).
     number_field l /\ infinite_places l = {w} /\ real_infinite_places l = {}
       /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia /\
       is_arch_test_factor (l:B ring) psia /\ arch_bi_invariant l psia
     ==> is_arch_test_factor (l:B ring) (\x. a * phia x + b * psia x) /\
       arch_bi_invariant l (\x. a * phia x + b * psia x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CR_ADELIC_LOCAL_DATA_TAC `phia:((B->complex)->complex)^2^2->complex`
                     `ph:complex^2^2->complex` THEN
  CR_ADELIC_LOCAL_DATA_TAC `psia:((B->complex)->complex)^2^2->complex`
                     `ps:complex^2^2->complex` THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`;
    `\c:complex^2^2. a * (ph:complex^2^2->complex) c + b * ps c`;
    `\x:((B->complex)->complex)^2^2. a * phia x + b * psia x:complex`]
   CR_ARCH_TEST_FACTOR_OF_GL2C) THEN
  ASM_SIMP_TAC[CR_SMOOTH_COMPACT_GL2C_LINEAR;
    CR_U2_BI_INVARIANT_LINEAR_COMBINATION]);;

(* The functions kap * b_m ph on GL2(R): smooth with compact support, fixed  *)
(* by the anti-involution together with their Casimir images.                *)
let CR_ARCH_BC_REAL_DATA = prove
 (`!(kap:real) (m:num) (ph:complex^2^2->complex).
     (m = 0 \/ m = 1) /\ smooth_compact_gl2c ph /\
     cbd_real_u2_bi_invariant ph
     ==> smooth_compact_gl2r (\y. Cx kap * cbd_real_bc m ph y) /\
         (!g:real^2^2. Cx kap * cbd_real_bc m ph (ring_mat2 ((g:real^2^2)$1$1)
           (--((g:real^2^2)$2$1)) (--((g:real^2^2)$1$2))
           ((g:real^2^2)$2$2):real^2^2) =
                       Cx kap * cbd_real_bc m ph g) /\
         local_casimir_real (\y. Cx kap * cbd_real_bc m ph y) =
         (\y. Cx kap * cbd_real_bc m (local_casimir_hol ph) y) /\
         (!g:real^2^2.
             local_casimir_real (\y. Cx kap * cbd_real_bc m ph y) (ring_mat2
            ((g:real^2^2)$1$1) (--((g:real^2^2)$2$1)) (--((g:real^2^2)$1$2))
            ((g:real^2^2)$2$2):real^2^2) =
             local_casimir_real (\y. Cx kap * cbd_real_bc m ph y) g)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `ph:complex^2^2->complex` CR_U2_IMP_SU2_BI_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ph:complex^2^2->complex` CR_CASIMIR_HOL_U2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `local_casimir_hol (ph:complex^2^2->complex)`
    CR_U2_IMP_SU2_BI_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CLASS) THEN
  MP_TAC(ISPECL [`m:num`; `local_casimir_hol (ph:complex^2^2->complex)`]
    CR_BC_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `cbd_real_bc m (ph:complex^2^2->complex)`]
    CR_ADELIC_SO2_BI_WEIGHT_THETA) THEN
  MP_TAC(ISPECL
   [`m:num`; `cbd_real_bc m (local_casimir_hol (ph:complex^2^2->complex))`]
   CR_ADELIC_SO2_BI_WEIGHT_THETA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`m:num`; `ph:complex^2^2->complex`] CR_BC_CASIMIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[CR_ADELIC_LOCAL_CASIMIR_REAL_CMUL; ETA_AX] THEN ASM_REWRITE_TAC[]
    THEN
  MP_TAC(ISPECL
   [`cbd_real_bc m (ph:complex^2^2->complex)`;
    `cbd_real_bc m (ph:complex^2^2->complex)`; `Cx kap`; `Cx(&0)`]
   CR_ADELIC_SMOOTH_COMPACT_GL2R_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]);;

(* The base change of the left Casimir operator of l.                        *)
let CR_ARCH_BC_LEFT_CASIMIR = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real) (m:num)
    (q:((B->complex)->complex)^2^2->complex)
    (qk:((A->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ number_field l /\ infinite_places l = {w} /\ real_infinite_places l =
       {} /\ (m = 0 \/ m = 1) /\ is_arch_test_factor (l:B ring) q /\
       arch_bi_invariant l q /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> qk x = (cbd_real_arch_bc
       (k:A ring) (l:B ring) v w kap m q) x)
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)
             ==> (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            (arch_left_casimir l w q)) x =
                 arch_left_casimir k v qk x`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`;
                 `q:((B->complex)->complex)^2^2->complex`]
    CR_ARCH_LEFT_CASIMIR_TEST_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[CR_ARCH_BC] o check (fun th ->
    free_in `qk:((A->complex)->complex)^2^2->complex` (concl th))) THEN
  DISCH_TAC THEN REWRITE_TAC[CR_ARCH_BC] THEN ASM_REWRITE_TAC[] THEN
  CR_ADELIC_LOCAL_DATA_TAC `q:((B->complex)->complex)^2^2->complex`
                     `phq:complex^2^2->complex` THEN
  MP_TAC(ISPECL [`kap:real`; `m:num`; `phq:complex^2^2->complex`]
    CR_ARCH_BC_REAL_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`;
    `\y:real^2^2. Cx kap * cbd_real_bc m (phq:complex^2^2->complex) y`;
    `qk:((A->complex)->complex)^2^2->complex`]
   CR_ARCH_LEFT_CASIMIR_REAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CR_ARCH_BC_CASIMIR_SHIFT = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real) (lam:complex)
    (j:num) (phia:((B->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ number_field l /\ infinite_places l = {w} /\ real_infinite_places l =
       {} /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia
     ==> is_arch_test_factor (l:B ring) (casimir_shift l w lam j phia) /\
       arch_bi_invariant l (casimir_shift l w lam j phia) /\
         !(m:num) x. (m = 0 \/ m = 1) /\ x IN
           group_carrier(general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group)
               ==> (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            (casimir_shift l w lam j phia)) x =
                   casimir_shift k v lam j (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap m phia) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[CR_ADELIC_CASIMIR_SHIFT_CLAUSES] THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  ABBREV_TAC `q = casimir_shift (l:B ring) w lam j phia` THEN
  SUBGOAL_THEN
   `(\g. arch_left_casimir (l:B ring) w q g - lam * q g) =
    (\x. Cx(&1) * arch_left_casimir l w q x + --lam * q x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`;
                 `q:((B->complex)->complex)^2^2->complex`]
    CR_ARCH_LEFT_CASIMIR_TEST_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `arch_left_casimir (l:B ring) w q`;
    `q:((B->complex)->complex)^2^2->complex`; `Cx(&1)`; `--lam:complex`]
   CR_ARCH_TEST_FACTOR_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `x:((A->complex)->complex)^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`; `m:num`;
    `arch_left_casimir (l:B ring) w q`;
    `q:((B->complex)->complex)^2^2->complex`; `Cx(&1)`; `--lam:complex`]
   CR_ARCH_BC_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`; `m:num`;
    `q:((B->complex)->complex)^2^2->complex`;
    `casimir_shift (k:A ring) v lam j (cbd_real_arch_bc (k:A ring) (l:B ring) v
      w kap m phia)`]
   CR_ARCH_BC_LEFT_CASIMIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`m:num`; `x:((A->complex)->complex)^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CR_ARCH_BC_CONVOLUTION = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real)
    (phia:((B->complex)->complex)^2^2->complex)
    (psia:((B->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ number_field l /\ infinite_places l = {w} /\ real_infinite_places l =
       {} /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia /\
       is_arch_test_factor (l:B ring) psia /\ arch_bi_invariant l psia /\
     kap = cbd_real_kappa (pushforward_measure (ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2)
       (group_carrier(general_linear_group real_ring:(real^2^2)group))
       (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
       (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2)
       (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
       (arch_haar_gl2 (l:B ring)))
     ==> is_arch_test_factor (l:B ring) (\x. if x IN
       group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group) then measure_integral
       (arch_haar_gl2 (l:B ring)) (\y. phia y * psia(ring_matrix_mul
       (infinite_adele_ring (l:B ring)) (group_inv
       (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else
       Cx(&0)) /\ arch_bi_invariant l (\x. if x IN
       group_carrier(general_linear_group(infinite_adele_ring (l:B
       ring)):(((B->complex)->complex)^2^2)group) then measure_integral
       (arch_haar_gl2 (l:B ring)) (\y. phia y * psia(ring_matrix_mul
       (infinite_adele_ring (l:B ring)) (group_inv
       (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else
       Cx(&0)) /\
         (!(m:num) x.
              (m = 0 \/ m = 1) /\ x IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
              ==> (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m (\x. if x
            IN group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group) then measure_integral
            (arch_haar_gl2 (l:B ring)) (\y. phia y * psia(ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (group_inv
            (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else
            Cx(&0))) x =
                  measure_integral (arch_haar_gl2 k)
                    (\y. (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            phia) y *
                         (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            psia)
                           (ring_matrix_mul (infinite_adele_ring k)
                              (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x))) /\
         (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
           ring)):(((A->complex)->complex)^2^2)group)
              ==> measure_integral (arch_haar_gl2 k)
                    (\y. (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 0
            phia) y *
                         (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 1
            psia)
                           (ring_matrix_mul (infinite_adele_ring k)
                              (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x)) = Cx(&0) /\
                  measure_integral (arch_haar_gl2 k)
                    (\y. (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 1
            phia) y *
                         (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 0
            psia)
                           (ring_matrix_mul (infinite_adele_ring k)
                              (group_inv (general_linear_group
                                 (infinite_adele_ring k)) y) x)) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `kap:real`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] CR_ARCH_HAAR_REAL) THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->real`] CR_ARCH_HAAR_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CR_ADELIC_LOCAL_DATA_TAC `phia:((B->complex)->complex)^2^2->complex`
                     `ph:complex^2^2->complex` THEN
  CR_ADELIC_LOCAL_DATA_TAC `psia:((B->complex)->complex)^2^2->complex`
                     `ps:complex^2^2->complex` THEN
  MP_TAC(ISPECL [`(pushforward_measure (ring_matrix_map
    (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
    w)):((B->complex)->complex)^2^2->complex^2^2)
    (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
    (arch_haar_gl2 (l:B ring)))`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`]
    CR_CONV_CLASS_C) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`;
    `phia:((B->complex)->complex)^2^2->complex`;
    `psia:((B->complex)->complex)^2^2->complex`]
   CR_ARCH_CONVOLUTION_COMPLEX) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
     ring)):(((B->complex)->complex)^2^2)group)
        ==> (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring
          (l:B ring)):(((B->complex)->complex)^2^2)group) then measure_integral
          (arch_haar_gl2 (l:B ring)) (\y. phia y * psia(ring_matrix_mul
          (infinite_adele_ring (l:B ring)) (group_inv
          (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else
          Cx(&0)) x = cbd_real_gl2c_conv (pushforward_measure (ring_matrix_map
          (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
          w)):((B->complex)->complex)^2^2->complex^2^2)
          (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
          (arch_haar_gl2 (l:B ring))) ph ps ((ring_matrix_map
          (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
          w)):((B->complex)->complex)^2^2->complex^2^2) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `cl = (\x. if x IN
    group_carrier(general_linear_group(infinite_adele_ring (l:B
    ring)):(((B->complex)->complex)^2^2)group) then measure_integral
    (arch_haar_gl2 (l:B ring)) (\y. phia y * psia(ring_matrix_mul
    (infinite_adele_ring (l:B ring)) (group_inv
    (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else Cx(&0))`
    THEN
  MP_TAC(ISPECL
   [`l:B ring`; `w:B->real`;
    `cbd_real_gl2c_conv (pushforward_measure (ring_matrix_map
      (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
      w)):((B->complex)->complex)^2^2->complex^2^2)
      (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
      (arch_haar_gl2 (l:B ring))) (ph:complex^2^2->complex) ps`;
    `cl:((B->complex)->complex)^2^2->complex`]
   CR_ARCH_TEST_FACTOR_OF_GL2C) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CR_ADELIC_LOCAL_DATA_TAC `cl:((B->complex)->complex)^2^2->complex`
                     `pc:complex^2^2->complex` THEN
  SUBGOAL_THEN
   `pc = cbd_real_gl2c_conv (pushforward_measure (ring_matrix_map
     (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
     w)):((B->complex)->complex)^2^2->complex^2^2)
     (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
     (arch_haar_gl2 (l:B ring))) (ph:complex^2^2->complex) ps`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:complex^2^2` THEN
    ASM_CASES_TAC `ring_matrix_det complex_ring (c:complex^2^2) = Cx(&0)`
    THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`(pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))`; `ph:complex^2^2->complex`;
                     `ps:complex^2^2->complex`] CR_ADELIC_GL2C_CONV_SINGULAR)
            THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `w:B->real`]
        CR_ARCH_COORD_COMPLEX_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `c:complex^2^2` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV)
        [SYM th]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring (l:B
     ring)):(((B->complex)->complex)^2^2)group)
        ==> cbd_real_gl2c_conv (pushforward_measure (ring_matrix_map
          (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
          w)):((B->complex)->complex)^2^2->complex^2^2)
          (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
          (arch_haar_gl2 (l:B ring))) (ph:complex^2^2->complex) ps
          ((ring_matrix_map (\z:(B->complex)->complex. z
          (infinite_place_embedding (l:B ring)
          w)):((B->complex)->complex)^2^2->complex^2^2) x) =
            (cl:((B->complex)->complex)^2^2->complex) x`
   (K ALL_TAC) THEN
  MP_TAC(ISPECL [`(pushforward_measure (ring_matrix_map
    (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
    v))):((A->complex)->complex)^2^2->real^2^2)
    (group_carrier(general_linear_group real_ring:(real^2^2)group))
    (arch_haar_gl2 (k:A ring)))`; `ph:complex^2^2->complex`;
    `ps:complex^2^2->complex`]
    CR_BC_CONVOLUTION_CROSS) THEN
  ASM_REWRITE_TAC[cbd_real_gl2r_conv; FUN_EQ_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(m:num) (n:num) x.
      x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
        ring)):(((A->complex)->complex)^2^2)group)
      ==> measure_integral (arch_haar_gl2 k)
            (\y. cbd_real_arch_bc k l v w (cbd_real_kappa (pushforward_measure
            (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (group_carrier(general_linear_group
            complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring)))) m
            phia y *
                 cbd_real_arch_bc k l v w (cbd_real_kappa (pushforward_measure
            (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (group_carrier(general_linear_group
            complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring)))) n
            psia
                   (ring_matrix_mul (infinite_adele_ring k)
                      (group_inv (general_linear_group
                         (infinite_adele_ring k)) y) x)) =
          (Cx(cbd_real_kappa (pushforward_measure (ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (group_carrier(general_linear_group
            complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring)))) *
            Cx(cbd_real_kappa (pushforward_measure (ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (group_carrier(general_linear_group
            complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring))))) *
          measure_integral (pushforward_measure (ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring)))
            (\y. cbd_real_bc m ph y *
                 cbd_real_bc n ps (matrix_inv y ** (ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2) x))`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->real`;
      `\y:real^2^2. Cx(cbd_real_kappa (pushforward_measure (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (group_carrier(general_linear_group real_ring:(real^2^2)group))
        (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))) *
                    cbd_real_bc m (ph:complex^2^2->complex) y`;
      `\y:real^2^2. Cx(cbd_real_kappa (pushforward_measure (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (group_carrier(general_linear_group real_ring:(real^2^2)group))
        (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))) *
                    cbd_real_bc n (ps:complex^2^2->complex) y`;
      `cbd_real_arch_bc (k:A ring) (l:B ring) v w
         (cbd_real_kappa (pushforward_measure (ring_matrix_map
           (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
           v))):((A->complex)->complex)^2^2->real^2^2)
           (group_carrier(general_linear_group real_ring:(real^2^2)group))
           (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
           (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (group_carrier(general_linear_group
           complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring)))) m
           phia`;
      `cbd_real_arch_bc (k:A ring) (l:B ring) v w
         (cbd_real_kappa (pushforward_measure (ring_matrix_map
           (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
           v))):((A->complex)->complex)^2^2->real^2^2)
           (group_carrier(general_linear_group real_ring:(real^2^2)group))
           (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
           (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
           w)):((B->complex)->complex)^2^2->complex^2^2)
           (group_carrier(general_linear_group
           complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring)))) n
           psia`]
     CR_ARCH_CONVOLUTION_REAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[CR_ARCH_BC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[cbd_real_gl2r_conv] THEN
    REWRITE_TAC[COMPLEX_RING
     `(a * u) * (a * v):complex = (a * a) * (u * v)`] THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `x:((A->complex)->complex)^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    USE_THEN "int" (MP_TAC o SPECL
     [`m:num`; `m:num`; `x:((A->complex)->complex)^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CR_ARCH_BC] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`(pushforward_measure (ring_matrix_map (\z:(A->complex)->complex. Re(z
       (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2)
       (group_carrier(general_linear_group real_ring:(real^2^2)group))
       (arch_haar_gl2 (k:A ring)))`; `(pushforward_measure (ring_matrix_map
       (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
       w)):((B->complex)->complex)^2^2->complex^2^2)
       (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
       (arch_haar_gl2 (l:B ring)))`; `m:num`; `ph:complex^2^2->complex`;
      `ps:complex^2^2->complex`] CR_BC_CONVOLUTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[cbd_real_gl2r_conv] THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    USE_THEN "int" (MP_TAC o SPECL
     [`0`; `1`; `x:((A->complex)->complex)^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "int" (MP_TAC o SPECL
     [`1`; `0`; `x:((A->complex)->complex)^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The Casimir shifts of the sum of the two maps.                            *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_LEFT_CASIMIR_REAL_ADD = prove
 (`!(k:A ring) (v:A->real) (f:real^2^2->complex) (g:real^2^2->complex)
    (fa:((A->complex)->complex)^2^2->complex) ga sa.
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ smooth_compact_gl2r f /\ smooth_compact_gl2r g /\
     (!z:real^2^2. f (ring_mat2 ((z:real^2^2)$1$1) (--((z:real^2^2)$2$1))
       (--((z:real^2^2)$1$2)) ((z:real^2^2)$2$2):real^2^2) = f z) /\
       (!z:real^2^2. g (ring_mat2 ((z:real^2^2)$1$1) (--((z:real^2^2)$2$1))
       (--((z:real^2^2)$1$2)) ((z:real^2^2)$2$2):real^2^2) = g z) /\
     (!z:real^2^2. local_casimir_real f (ring_mat2 ((z:real^2^2)$1$1)
       (--((z:real^2^2)$2$1)) (--((z:real^2^2)$1$2))
       ((z:real^2^2)$2$2):real^2^2) = local_casimir_real f z) /\
     (!z:real^2^2. local_casimir_real g (ring_mat2 ((z:real^2^2)$1$1)
       (--((z:real^2^2)$2$1)) (--((z:real^2^2)$1$2))
       ((z:real^2^2)$2$2):real^2^2) = local_casimir_real g z) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> fa x = f((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> ga x = g((ring_matrix_map
       (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
       v))):((A->complex)->complex)^2^2->real^2^2) x)) /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group) ==> sa x = fa x + ga x)
     ==> !x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
       ring)):(((A->complex)->complex)^2^2)group)
             ==> arch_left_casimir k v sa x =
                 arch_left_casimir k v fa x + arch_left_casimir k v ga x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2^2->complex`; `g:real^2^2->complex`]
    CR_ADELIC_LOCAL_CASIMIR_REAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:real^2^2->complex`; `g:real^2^2->complex`; `Cx(&1)`; `Cx(&1)`]
   CR_ADELIC_SMOOTH_COMPACT_GL2R_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `f:real^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`] CR_ARCH_LEFT_CASIMIR_REAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `g:real^2^2->complex`;
    `ga:((A->complex)->complex)^2^2->complex`] CR_ARCH_LEFT_CASIMIR_REAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->real`; `\y:real^2^2. (f:real^2^2->complex) y + g y`;
    `sa:((A->complex)->complex)^2^2->complex`] CR_ARCH_LEFT_CASIMIR_REAL) THEN
  ASM_SIMP_TAC[]);;

let CR_ARCH_BC_CASIMIR_SHIFT_SUM = prove
 (`!(k:A ring) (l:B ring) (v:A->real) (w:B->real) (kap:real) (lam:complex)
    (phia:((B->complex)->complex)^2^2->complex).
     number_field k /\ infinite_places k = {v} /\ v IN real_infinite_places k
       /\ number_field l /\ infinite_places l = {w} /\ real_infinite_places l =
       {} /\ is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia
     ==> !(j:num) x.
           x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
           ==> casimir_shift k v lam j (\x. (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap 0 phia) x + (cbd_real_arch_bc (k:A ring) (l:B ring) v
            w kap 1 phia) x) x =
               casimir_shift k v lam j (cbd_real_arch_bc (k:A ring) (l:B ring)
            v w kap 0 phia) x +
               casimir_shift k v lam j (cbd_real_arch_bc (k:A ring) (l:B ring)
            v w kap 1 phia) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[CR_ADELIC_CASIMIR_SHIFT_CLAUSES] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  USE_THEN "ih" (MP_TAC o SPEC `x:((A->complex)->complex)^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(a:complex) = b + c
    ==> a - l * (s0 + s1) = (b - l * s0) + (c - l * s1)`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`; `kap:real`;
    `lam:complex`; `j:num`; `phia:((B->complex)->complex)^2^2->complex`]
   CR_ARCH_BC_CASIMIR_SHIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q = casimir_shift (l:B ring) w lam j phia` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "sh"))) THEN
  CR_ADELIC_LOCAL_DATA_TAC `q:((B->complex)->complex)^2^2->complex`
                     `phq:complex^2^2->complex` THEN
  MP_TAC(ISPECL [`kap:real`; `0`; `phq:complex^2^2->complex`]
    CR_ARCH_BC_REAL_DATA) THEN
  MP_TAC(ISPECL [`kap:real`; `1`; `phq:complex^2^2->complex`]
    CR_ARCH_BC_REAL_DATA) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT2))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT2))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
     ring)):(((A->complex)->complex)^2^2)group)
         ==> casimir_shift k v lam j (cbd_real_arch_bc (k:A ring) (l:B ring) v
           w kap 0 phia) x =
             Cx kap * cbd_real_bc 0 (phq:complex^2^2->complex)
            ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x)) /\
    (!x. x IN group_carrier(general_linear_group(infinite_adele_ring (k:A
      ring)):(((A->complex)->complex)^2^2)group)
         ==> casimir_shift k v lam j (cbd_real_arch_bc (k:A ring) (l:B ring) v
           w kap 1 phia) x =
             Cx kap * cbd_real_bc 1 (phq:complex^2^2->complex)
            ((ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2) x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN
    DISCH_TAC THENL
     [USE_THEN "sh" (MP_TAC o SPECL
       [`0`; `y:((A->complex)->complex)^2^2`]);
      USE_THEN "sh" (MP_TAC o SPECL
       [`1`; `y:((A->complex)->complex)^2^2`])] THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    REWRITE_TAC[CR_ARCH_BC] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `v:A->real`;
    `\y:real^2^2. Cx kap * cbd_real_bc 0 (phq:complex^2^2->complex) y`;
    `\y:real^2^2. Cx kap * cbd_real_bc 1 (phq:complex^2^2->complex) y`;
    `casimir_shift (k:A ring) v lam j (cbd_real_arch_bc (k:A ring) (l:B ring) v
      w kap 0 phia)`;
    `casimir_shift (k:A ring) v lam j (cbd_real_arch_bc (k:A ring) (l:B ring) v
      w kap 1 phia)`;
    `casimir_shift (k:A ring) v lam j (\x. (cbd_real_arch_bc (k:A ring) (l:B
      ring) v w kap 0 phia) x + (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap
      1 phia) x)`]
   CR_ARCH_LEFT_CASIMIR_REAL_ADD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ih" ACCEPT_TAC;
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The base change theorem on GL2 of the infinite adeles.                    *)
(* ------------------------------------------------------------------------- *)

let CR_ARCH_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (sg:B->B) (v:A->real) (w:B->real).
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       galois_extension (k,l) h /\ extension_degree (k,l) h = 2 /\
       infinite_places k = {v} /\ v IN real_infinite_places k /\
       real_infinite_places l = {} /\ w IN infinite_places l /\ sg IN
       group_carrier(galois_group (k,l) h) /\ ~(!x. x IN ring_carrier l ==> sg
       x = x)
     ==> ?kap:real.
           &0 < kap /\
           (!(m:num) phia psia (a:complex) (b:complex).
               (m = 0 \/ m = 1) /\ is_arch_test_factor (l:B ring) phia /\
            arch_bi_invariant l phia /\ is_arch_test_factor (l:B ring) psia /\
            arch_bi_invariant l psia
               ==> (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m (\x. a *
            phia x + b * psia x)) =
                   (\x. a * (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            phia) x + b * (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            psia) x)) /\
           (!phia.
               is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia
               ==> is_arch_test_factor k (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap 0 phia) /\
                   is_arch_test_factor k (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap 1 phia) /\
                   is_arch_factor_bi_finite k (arch_type_of_char (\(u0:A->real)
            (m0:complex^2^2). if u0 IN real_infinite_places (k:A ring) then
            arch_weight_char_real (&0) m0 else Cx(&1))) (cbd_real_arch_bc (k:A
            ring) (l:B ring) v w kap 0 phia) /\
                   is_arch_factor_bi_finite k (arch_type_of_char (\(u0:A->real)
            (m0:complex^2^2). if u0 IN real_infinite_places (k:A ring) then
            arch_weight_char_real (-- &1) m0 else Cx(&1))) (cbd_real_arch_bc
            (k:A ring) (l:B ring) v w kap 1 phia) /\
                   is_arch_test_factor k (\x. (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap 0 phia) x + (cbd_real_arch_bc (k:A ring) (l:B ring) v
            w kap 1 phia) x) /\
                   is_arch_factor_bi_finite k (arch_type_weights k {&0, -- &1})
                      (\x. (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 0
            phia) x + (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 1 phia)
            x) /\
                   are_matching_arch (k,l) h sg phia
                      (\x. (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 0
            phia) x + (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap 1 phia)
            x) /\
                   is_arch_test_factor l (arch_left_casimir l w phia) /\
                   arch_bi_invariant l (arch_left_casimir l w phia) /\
                   (!(m:num) lam j x.
                        (m = 0 \/ m = 1) /\ x IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
                        ==> (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            (casimir_shift l w lam j phia)) x =
                            casimir_shift k v lam j (cbd_real_arch_bc (k:A
            ring) (l:B ring) v w kap m phia) x)) /\
           (!phia psia.
               is_arch_test_factor (l:B ring) phia /\ arch_bi_invariant l phia
            /\ is_arch_test_factor (l:B ring) psia /\ arch_bi_invariant l psia
               ==> is_arch_test_factor l (\x. if x IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group) then measure_integral
            (arch_haar_gl2 (l:B ring)) (\y. phia y * psia(ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (group_inv
            (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else
            Cx(&0)) /\
                   arch_bi_invariant l (\x. if x IN
            group_carrier(general_linear_group(infinite_adele_ring (l:B
            ring)):(((B->complex)->complex)^2^2)group) then measure_integral
            (arch_haar_gl2 (l:B ring)) (\y. phia y * psia(ring_matrix_mul
            (infinite_adele_ring (l:B ring)) (group_inv
            (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else
            Cx(&0)) /\
                   (!(m:num) x.
                        (m = 0 \/ m = 1) /\ x IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
                        ==> (cbd_real_arch_bc (k:A ring) (l:B ring) v w kap m
            (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring
            (l:B ring)):(((B->complex)->complex)^2^2)group) then
            measure_integral (arch_haar_gl2 (l:B ring)) (\y. phia y *
            psia(ring_matrix_mul (infinite_adele_ring (l:B ring)) (group_inv
            (general_linear_group(infinite_adele_ring (l:B ring))) y) x)) else
            Cx(&0))) x =
                            (\x. if x IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group) then measure_integral
            (arch_haar_gl2 (k:A ring)) (\y. (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap m phia) y * (cbd_real_arch_bc (k:A ring) (l:B ring) v
            w kap m psia)(ring_matrix_mul (infinite_adele_ring (k:A ring))
            (group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
            y) x)) else Cx(&0)) x) /\
                   (!x. x IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group)
                        ==> (\x. if x IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group) then measure_integral
            (arch_haar_gl2 (k:A ring)) (\y. (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap 0 phia) y * (cbd_real_arch_bc (k:A ring) (l:B ring) v
            w kap 1 psia)(ring_matrix_mul (infinite_adele_ring (k:A ring))
            (group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
            y) x)) else Cx(&0)) x = Cx(&0) /\
                            (\x. if x IN
            group_carrier(general_linear_group(infinite_adele_ring (k:A
            ring)):(((A->complex)->complex)^2^2)group) then measure_integral
            (arch_haar_gl2 (k:A ring)) (\y. (cbd_real_arch_bc (k:A ring) (l:B
            ring) v w kap 1 phia) y * (cbd_real_arch_bc (k:A ring) (l:B ring) v
            w kap 0 psia)(ring_matrix_mul (infinite_adele_ring (k:A ring))
            (group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
            y) x)) else Cx(&0)) x = Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->real`; `w:B->real`]
    CR_ARCH_QUADRATIC_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `cbd_real_kappa (pushforward_measure (ring_matrix_map
    (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
    v))):((A->complex)->complex)^2^2->real^2^2)
    (group_carrier(general_linear_group real_ring:(real^2^2)group))
    (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
    (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
    w)):((B->complex)->complex)^2^2->complex^2^2)
    (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
    (arch_haar_gl2 (l:B ring)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CR_ADELIC_KAPPA_POS THEN
    ASM_SIMP_TAC[CR_ARCH_HAAR_REAL; CR_ARCH_HAAR_COMPLEX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MATCH_MP_TAC CR_ARCH_BC_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `phia:((B->complex)->complex)^2^2->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`;
      `cbd_real_kappa (pushforward_measure (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (group_carrier(general_linear_group real_ring:(real^2^2)group))
        (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))`; `0`;
      `phia:((B->complex)->complex)^2^2->complex`]
     CR_ARCH_BC_TEST_FACTOR) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`;
      `cbd_real_kappa (pushforward_measure (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (group_carrier(general_linear_group real_ring:(real^2^2)group))
        (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))`; `1`;
      `phia:((B->complex)->complex)^2^2->complex`]
     CR_ARCH_BC_TEST_FACTOR) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`;
      `cbd_real_kappa (pushforward_measure (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (group_carrier(general_linear_group real_ring:(real^2^2)group))
        (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))`;
      `phia:((B->complex)->complex)^2^2->complex`; `{&0:int, -- &1}`]
     CR_ARCH_BC_SUM) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `v:A->real`; `w:B->real`;
      `cbd_real_kappa (pushforward_measure (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (group_carrier(general_linear_group real_ring:(real^2^2)group))
        (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))`;
      `phia:((B->complex)->complex)^2^2->complex`;
      `\x. cbd_real_arch_bc (k:A ring) (l:B ring) v w
             (cbd_real_kappa (pushforward_measure (ring_matrix_map
            (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A
            ring) v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (group_carrier(general_linear_group
            complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring)))) 0
            phia x +
           cbd_real_arch_bc k l v w (cbd_real_kappa (pushforward_measure
            (ring_matrix_map (\z:(A->complex)->complex. Re(z
            (infinite_place_embedding (k:A ring)
            v))):((A->complex)->complex)^2^2->real^2^2)
            (group_carrier(general_linear_group real_ring:(real^2^2)group))
            (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
            (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
            w)):((B->complex)->complex)^2^2->complex^2^2)
            (group_carrier(general_linear_group
            complex_ring:(complex^2^2)group)) (arch_haar_gl2 (l:B ring)))) 1
            phia x`]
     CR_ARCH_BC_MATCHING) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `w:B->real`; `phia:((B->complex)->complex)^2^2->complex`]
     CR_ARCH_LEFT_CASIMIR_TEST_FACTOR) THEN
    ASM_REWRITE_TAC[ARITH_EQ; INT_NEG_0; FINITE_INSERT; FINITE_EMPTY;
                    IN_INSERT] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`;
      `cbd_real_kappa (pushforward_measure (ring_matrix_map
        (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
        v))):((A->complex)->complex)^2^2->real^2^2)
        (group_carrier(general_linear_group real_ring:(real^2^2)group))
        (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
        (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
        w)):((B->complex)->complex)^2^2->complex^2^2)
        (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
        (arch_haar_gl2 (l:B ring)))`; `lam:complex`; `j:num`;
      `phia:((B->complex)->complex)^2^2->complex`]
     CR_ARCH_BC_CASIMIR_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`phia:((B->complex)->complex)^2^2->complex`;
    `psia:((B->complex)->complex)^2^2->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `v:A->real`; `w:B->real`;
    `cbd_real_kappa (pushforward_measure (ring_matrix_map
      (\z:(A->complex)->complex. Re(z (infinite_place_embedding (k:A ring)
      v))):((A->complex)->complex)^2^2->real^2^2)
      (group_carrier(general_linear_group real_ring:(real^2^2)group))
      (arch_haar_gl2 (k:A ring))) (pushforward_measure (ring_matrix_map
      (\z:(B->complex)->complex. z (infinite_place_embedding (l:B ring)
      w)):((B->complex)->complex)^2^2->complex^2^2)
      (group_carrier(general_linear_group complex_ring:(complex^2^2)group))
      (arch_haar_gl2 (l:B ring)))`;
    `phia:((B->complex)->complex)^2^2->complex`;
    `psia:((B->complex)->complex)^2^2->complex`]
   CR_ARCH_BC_CONVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_real_adelic_saved_interface;;
