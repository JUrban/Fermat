(* ========================================================================= *)
(* Characters of commuting families of endomorphisms and of matrices, and    *)
(* linear relations among integer vectors.                                   *)
(*                                                                           *)
(* General linear algebra. No new definitions.                               *)
(*                                                                           *)
(* 1. INTEGER VECTORS. Vectors are functions a i : K->int on a finite set    *)
(*    ks of coordinates, families are indexed by a finite set s.             *)
(*    INTEGER_VECTORS_DEPENDENT: more vectors than coordinates have a        *)
(*    nontrivial integer relation.                                           *)
(*    INTEGER_RELATIONS_IMP_COMPLEX_RELATIONS: if every integer relation     *)
(*    among the a i holds among complex numbers w i, then every complex      *)
(*    relation among the a i holds among the w i (so a map defined on the    *)
(*    a i that respects the integer relations extends to their complex       *)
(*    span). Both by elimination of one coordinate at a time                 *)
(*    (INTEGER_VECTORS_ELIMINATION).                                         *)
(* 2. MODULE_ENDOMORPHISMS_CHARACTER_EIGENVECTOR: over an algebraically      *)
(*    closed field k let t i (i in ix) be endomorphisms of a finitely        *)
(*    generated module with values a i in k, such that the t j with j in a   *)
(*    subset gens commute, some t i is the identity with a i = 1, for i in   *)
(*    ix, j in gens and c in k the map x |-> t i (t j x - c x) is some t m   *)
(*    with a m = a i * (a j - c), and a i = 0 whenever t i = 0. Then there   *)
(*    is a common eigenvector v, other than 0, with t j v = a j v for all j  *)
(*    in gens. (In words: a character of a commutative algebra of            *)
(*    endomorphisms occurs in the space. On the zero module the identity     *)
(*    is 0, so the hypotheses cannot hold there.) Proof: among the           *)
(*    submodules w that the t j map into themselves and on which t i = 0     *)
(*    forces a i = 0, take one of least dimension; a common eigenvector of   *)
(*    the t j in it (MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE) has  *)
(*    the eigenvalues a j: otherwise the image of w under t j - c, c the     *)
(*    eigenvalue of t j, would be a smaller submodule of the same kind.      *)
(* 3. COMPLEX_MATRICES_CHARACTER_EIGENVECTOR: the same for complex m by m    *)
(*    matrices S t (functions num->num->complex, read on the indices below   *)
(*    m) indexed by a set R with a multiplication: if S is multiplicative    *)
(*    with commuting values, chi : R -> C is multiplicative, and every       *)
(*    complex linear relation among the S t holds among the chi t, there is  *)
(*    v, not 0 on the indices below m, with S t v = chi t v for all t in R.  *)
(*    (For m = 0 the relation hypothesis gives chi of the unit = 0: the      *)
(*    hypotheses cannot hold.)                                               *)
(* 4. COMPLEX_LATTICE_MATRICES_CHARACTER_EIGENVECTOR: matrices that preserve *)
(*    a lattice. If the n + n rows lb x of C^n are independent over the      *)
(*    reals and lb x * sm t = sum_y nn t x y * lb y with integer matrices    *)
(*    nn t, then a multiplicative chi that respects the INTEGER relations    *)
(*    among the nn t occurs up to complex conjugation: there is v, not 0,    *)
(*    with sm t v = chi t v for all t or with sm t v = cnj(chi t) v for all  *)
(*    t. (A character need not occur itself: Z[i] on C, chi the              *)
(*    conjugation.) Proof: section 3 for the block matrices                  *)
(*    diag(sm t, cnj(sm t)), whose complex relations are relations of the    *)
(*    nn t, and section 1.                                                   *)
(* ========================================================================= *)

let mg_tie_eigenchar_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/isum.ml";;
type_invention_error := false;;
needs "Library/representations.ml";;
type_invention_error := false;;
needs "Library/vectorspaces.ml";;
type_invention_error := false;;
needs "Multivariate/complex_field.ml";;

let mg_tie_eigenchar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. Integer vectors.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One step of elimination. Let i0 in s and e0 be a coordinate. A relation   *)
(* z among the vectors a i0 e0 * a i - a i e0 * a i0 (i in s, i <> i0), on   *)
(* the coordinates in ks, gives a relation among the a i (i in s) on ks and  *)
(* at e0: the coefficient of a i is a i0 e0 * z i, that of a i0 is the       *)
(* negative of the sum of the z i * a i e0.                                  *)
(* ------------------------------------------------------------------------- *)

let INTEGER_VECTORS_ELIMINATION = prove
 (`!(s:I->bool) (a:I->K->int) i0 e0 (ks:K->bool) (z:I->int).
        FINITE s /\ i0 IN s /\
        (!e. e IN ks
             ==> isum (s DELETE i0)
                   (\i. z i * (a i0 e0 * a i e - a i e0 * a i0 e)) = &0)
        ==> !e. e IN e0 INSERT ks
                ==> isum s
                     (\i. (if i = i0
                           then --(isum (s DELETE i0) (\i. z i * a i e0))
                           else a i0 e0 * z i) * a i e) = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel"))) THEN
  SUBGOAL_THEN `FINITE(s DELETE (i0:I))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE]; ALL_TAC] THEN
  ABBREV_TAC
   `s0:int = isum (s DELETE (i0:I)) (\i. (z:I->int) i * a i (e0:K))` THEN
  SUBGOAL_THEN
   `!e:K. isum s
           (\i:I. (if i = i0 then --s0 else a i0 (e0:K) * (z:I->int) i) *
                  a i e) =
          a i0 e0 * isum (s DELETE i0) (\i. z i * a i e) - s0 * a i0 e`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `s = (i0:I) INSERT (s DELETE i0)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_CLAUSES; IN_DELETE] THEN
    SUBGOAL_THEN
     `isum (s DELETE i0)
        (\i:I. (if i = i0 then --s0 else a i0 (e0:K) * (z:I->int) i) *
               a i (e:K)) =
      isum (s DELETE i0) (\i. a i0 e0 * z i * a i e)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_DELETE] THEN
      X_GEN_TAC `i:I` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      REWRITE_TAC[ISUM_LMUL] THEN CONV_TAC INT_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `e:K` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INT_RING; ALL_TAC] THEN
  REMOVE_THEN "rel" (MP_TAC o SPEC `e:K`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `isum (s DELETE (i0:I))
      (\i. (z:I->int) i * (a i0 (e0:K) * a i (e:K) - a i e0 * a i0 e)) =
    isum (s DELETE i0) (\i. a i0 e0 * z i * a i e) -
    isum (s DELETE i0) (\i. (z i * a i e0) * a i0 e)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM ISUM_SUB] THEN MATCH_MP_TAC ISUM_EQ THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC INT_RING;
    ASM_REWRITE_TAC[ISUM_LMUL; ISUM_RMUL]]);;

(* ------------------------------------------------------------------------- *)
(* More integer vectors than coordinates have a nontrivial integer relation. *)
(* ------------------------------------------------------------------------- *)

let INTEGER_VECTORS_DEPENDENT = prove
 (`!(ks:K->bool).
        FINITE ks
        ==> !(s:I->bool) (a:I->K->int).
                FINITE s /\ CARD ks < CARD s
                ==> ?z:I->int.
                        (?i. i IN s /\ ~(z i = &0)) /\
                        !e. e IN ks ==> isum s (\i. z i * a i e) = &0`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CARD_CLAUSES] THEN REPEAT STRIP_TAC THEN
    EXISTS_TAC `\i:I. &1:int` THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; MEMBER_NOT_EMPTY] THEN
    ASM_MESON_TAC[CARD_CLAUSES; LT_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e0:K`; `ks:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`s:I->bool`; `a:I->K->int`] THEN
  ASM_SIMP_TAC[CARD_CLAUSES] THEN STRIP_TAC THEN
  ASM_CASES_TAC `!i:I. i IN s ==> (a:I->K->int) i e0 = &0` THENL
   [REMOVE_THEN "ih" (MP_TAC o SPECL [`s:I->bool`; `a:I->K->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:I->int` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `e:K` THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [MATCH_MP_TAC ISUM_EQ_0 THEN ASM_SIMP_TAC[INT_MUL_RZERO];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`s DELETE (i0:I)`;
    `\(i:I) (e:K). (a:I->K->int) i0 e0 * a i e - a i e0 * a i0 e`]) THEN
  ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:I->int` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `i1:I` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC
   `\i:I. if i = i0
          then --(isum (s DELETE i0) (\i. (z:I->int) i * (a:I->K->int) i e0))
          else a i0 (e0:K) * z i` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `i1:I` THEN ASM_REWRITE_TAC[INT_ENTIRE];
    MATCH_MP_TAC INTEGER_VECTORS_ELIMINATION THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integer relations imply complex relations.                                *)
(* ------------------------------------------------------------------------- *)

let INTEGER_RELATIONS_IMP_COMPLEX_RELATIONS = prove
 (`!(ks:K->bool).
        FINITE ks
        ==> !(s:I->bool) (a:I->K->int) (w:I->complex).
                FINITE s /\
                (!z:I->int.
                    (!e. e IN ks ==> isum s (\i. z i * a i e) = &0)
                    ==> vsum s (\i. Cx(real_of_int(z i)) * w i) = Cx(&0))
                ==> !c:I->complex.
                        (!e. e IN ks
                             ==> vsum s (\i. c i * Cx(real_of_int(a i e))) =
                                 Cx(&0))
                        ==> vsum s (\i. c i * w i) = Cx(&0)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\j:I. if j = i then &1:int else &0`) THEN
    SUBGOAL_THEN
     `!j:I. Cx(real_of_int(if j = i then &1 else &0)) * (w:I->complex) j =
            if j = i then w i else vec 0`
     (fun th -> REWRITE_TAC[th])
    THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                      COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA; COMPLEX_VEC_0] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e0:K`; `ks:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`s:I->bool`; `a:I->K->int`; `w:I->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "H")) THEN
  X_GEN_TAC `c:I->complex` THEN DISCH_THEN(LABEL_TAC "rel") THEN
  ASM_CASES_TAC `!i:I. i IN s ==> (a:I->K->int) i e0 = &0` THENL
   [REMOVE_THEN "ih" (MP_TAC o SPECL
     [`s:I->bool`; `a:I->K->int`; `w:I->complex`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:I->int` THEN DISCH_TAC THEN
      USE_THEN "H" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `e:K` THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
       [MATCH_MP_TAC ISUM_EQ_0 THEN ASM_SIMP_TAC[INT_MUL_RZERO];
        ASM_SIMP_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `e:K` THEN DISCH_TAC THEN
      USE_THEN "rel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN `FINITE(s DELETE (i0:I))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:I->complex. vsum s f = f i0 + vsum (s DELETE i0) f`
  (LABEL_TAC "split") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `s = (i0:I) INSERT (s DELETE i0)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; IN_DELETE];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`s DELETE (i0:I)`;
    `\(i:I) (e:K). (a:I->K->int) i0 e0 * a i e - a i e0 * a i0 e`;
    `\i:I. Cx(real_of_int((a:I->K->int) i0 (e0:K))) * (w:I->complex) i -
           Cx(real_of_int(a i e0)) * w i0`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:I->int` THEN DISCH_TAC THEN
    USE_THEN "H" (MP_TAC o SPEC
     `\i:I. if i = i0
            then --(isum (s DELETE i0)
                      (\i. (z:I->int) i * (a:I->K->int) i e0))
            else a i0 (e0:K) * z i`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC INTEGER_VECTORS_ELIMINATION THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `vsum (s DELETE i0)
       (\i:I. Cx(real_of_int
                (if i = i0
                 then --(isum (s DELETE i0)
                           (\i. (z:I->int) i * (a:I->K->int) i (e0:K)))
                 else a i0 e0 * z i)) * (w:I->complex) i) =
      Cx(real_of_int(a i0 e0)) *
      vsum (s DELETE i0) (\i. Cx(real_of_int(z i)) * w i)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `i:I` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (s DELETE i0)
       (\i:I. Cx(real_of_int((z:I->int) i)) *
              (Cx(real_of_int((a:I->K->int) i0 (e0:K))) * (w:I->complex) i -
               Cx(real_of_int(a i e0)) * w i0)) =
      Cx(real_of_int(a i0 e0)) *
      vsum (s DELETE i0) (\i. Cx(real_of_int(z i)) * w i) -
      Cx(real_of_int(isum (s DELETE i0) (\i. z i * a i e0))) * w i0`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[int_isum; GSYM VSUM_CX; GSYM VSUM_COMPLEX_LMUL;
                   GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_SUB] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:I->complex`) THEN ANTS_TAC THENL
   [X_GEN_TAC `e:K` THEN DISCH_TAC THEN
    REMOVE_THEN "rel" (fun th ->
      MP_TAC(SPEC `e:K` th) THEN MP_TAC(SPEC `e0:K` th)) THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN
    SUBGOAL_THEN
     `vsum (s DELETE i0)
       (\i:I. (c:I->complex) i *
              Cx(real_of_int((a:I->K->int) i0 (e0:K) * a i (e:K) -
                             a i e0 * a i0 e))) =
      Cx(real_of_int(a i0 e0)) *
      vsum (s DELETE i0) (\i. c i * Cx(real_of_int(a i e))) -
      Cx(real_of_int(a i0 e)) *
      vsum (s DELETE i0) (\i. c i * Cx(real_of_int(a i e0)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[int_sub_th; int_mul_th; CX_SUB; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  USE_THEN "rel" (MP_TAC o SPEC `e0:K`) THEN REWRITE_TAC[IN_INSERT] THEN
  USE_THEN "split" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `vsum (s DELETE i0)
     (\i:I. (c:I->complex) i *
            (Cx(real_of_int((a:I->K->int) i0 (e0:K))) * (w:I->complex) i -
             Cx(real_of_int(a i e0)) * w i0)) =
    Cx(real_of_int(a i0 e0)) * vsum (s DELETE i0) (\i. c i * w i) -
    vsum (s DELETE i0) (\i. c i * Cx(real_of_int(a i e0))) * w i0`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
                 GSYM VSUM_SUB] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(real_of_int((a:I->K->int) i0 (e0:K))) = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq];
    CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* 2. A character of a commuting family of endomorphisms.                    *)
(* ========================================================================= *)

let MODULE_ENDOMORPHISMS_CHARACTER_EIGENVECTOR = prove
 (`!k (M:B group#(A->B->B)) (t:I->B->B) (a:I->A) ix gens.
        algebraically_closed_field k /\ module k M /\
        finitely_generated_module k M /\ gens SUBSET ix /\
        (!i. i IN ix
             ==> module_homomorphism k (M,M) (t i) /\ a i IN ring_carrier k) /\
        (!i j x. i IN gens /\ j IN gens /\ x IN group_carrier(FST M)
                 ==> t i (t j x) = t j (t i x)) /\
        (?i. i IN ix /\ a i = ring_1 k /\
             !x. x IN group_carrier(FST M) ==> t i x = x) /\
        (!i j c. i IN ix /\ j IN gens /\ c IN ring_carrier k
                 ==> ?m. m IN ix /\
                         a m = ring_mul k (a i) (ring_sub k (a j) c) /\
                         !x. x IN group_carrier(FST M)
                             ==> t m x =
                                 t i (group_div (FST M) (t j x)
                                                (SND M c x))) /\
        (!i. i IN ix /\
             (!x. x IN group_carrier(FST M) ==> t i x = group_id(FST M))
             ==> a i = ring_0 k)
        ==> ?v. v IN group_carrier(FST M) /\ ~(v = group_id(FST M)) /\
                !j. j IN gens ==> t j v = SND M (a j) v`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:B group`; `e:A->B->B`; `t:I->B->B`; `a:I->A`;
    `ix:I->bool`; `gens:I->bool`] THEN
  INTRO_TAC "ac md fg sub homs comm unit shift ann" THEN
  USE_THEN "ac"
   (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!i:I. i IN ix
          ==> group_homomorphism (G,G) ((t:I->B->B) i) /\
              (!x. x IN group_carrier G ==> t i x IN group_carrier G) /\
              (!c x. c IN ring_carrier k /\ x IN group_carrier G
                     ==> t i ((e:A->B->B) c x) = e c (t i x)) /\
              (a:I->A) i IN ring_carrier k`
  (LABEL_TAC "hf") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "homs" (MP_TAC o SPEC `i:I`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[module_homomorphism] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier k /\ x IN group_carrier G
          ==> (e:A->B->B) c x IN group_carrier G`
  (LABEL_TAC "sc") THENL
   [USE_THEN "md" MP_TAC THEN SIMP_TAC[module_def]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (w:B->bool).
        submodule k (G,e) w /\
        module_dimension k (submodule_generated k (G,(e:A->B->B)) w) = n /\
        (!j x. j IN gens /\ x IN w ==> (t:I->B->B) j x IN w) /\
        (!i. i IN ix /\ (!x. x IN w ==> t i x = group_id G)
             ==> (a:I->A) i = ring_0 k)
        ==> ?v. v IN w /\ ~(v = group_id G) /\
                !j. j IN gens ==> t j v = e (a j) v`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL
     [`module_dimension k
        (submodule_generated k (G:B group,(e:A->B->B)) (group_carrier G))`;
      `group_carrier(G:B group)`]) THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; MESON_TAC[]]] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `w:B->bool` THEN
  INTRO_TAC "sw dim stab good" THEN
  USE_THEN "sw" (ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "sw" (ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier k /\ x IN w ==> (e:A->B->B) c x IN w`
  (LABEL_TAC "sm") THENL
   [USE_THEN "sw" MP_TAC THEN SIMP_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `~(w = {group_id(G:B group)})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    REMOVE_THEN "unit" (X_CHOOSE_THEN `i1:I` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "good" (MP_TAC o SPEC `i1:I`) THEN
    ASM_SIMP_TAC[IN_SING; FORALL_UNWIND_THM2; GROUP_ID] THEN
    ASM_SMT_TAC[field];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(G:B group,(e:A->B->B))`; `IMAGE (t:I->B->B) gens`;
    `w:B->bool`] MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "comm" MATCH_MP_TAC THEN
      ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")))) THEN
  ASM_CASES_TAC
   `!j:I. j IN gens ==> (t:I->B->B) j v = (e:A->B->B) ((a:I->A) j) v`
  THENL [EXISTS_TAC `v:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j0:I` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  USE_THEN "ev" (MP_TAC o SPEC `(t:I->B->B) j0`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~((a:I->A) j0 = c) /\ j0 IN ix /\ v IN group_carrier(G:B group)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `d = \x:B. group_div G ((t:I->B->B) j0 x) ((e:A->B->B) c x)` THEN
  SUBGOAL_THEN
   `module_homomorphism k ((G:B group,(e:A->B->B)),(G,e)) (d:B->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN w ==> (d:B->B) x IN w` (LABEL_TAC "dw") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "d" THEN
    MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:B->B) v = group_id G` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(G:B group,(e:A->B->B))`; `(G:B group,(e:A->B->B))`;
    `d:B->B`; `w:B->bool`] MODULE_DIMENSION_KERNEL_IMAGE_SUBMODULE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_dimension k
      (submodule_generated k (G:B group,(e:A->B->B)) (IMAGE (d:B->B) w)) < n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `!a b n:num. a + b = n /\ ~(a = 0) ==> b < n`) THEN
    EXISTS_TAC
     `module_dimension k
       (submodule_generated k (G:B group,(e:A->B->B))
          {x | x IN w /\ (d:B->B) x = group_id G})` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(G:B group,(e:A->B->B))`; `{group_id(G:B group)}`;
      `{x:B | x IN w /\ (d:B->B) x = group_id G}`]
     SUBMODULE_EQ_BY_DIMENSION) THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; MODULE_DIMENSION_TRIVIAL_SUBMODULE;
                 LE_REFL; NOT_IMP] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SING_SUBSET; IN_SUBGROUP_ID; SUBMODULE_IMP_SUBGROUP];
      DISCH_THEN(MP_TAC o SPEC `v:B` o GEN_REWRITE_RULE I [EXTENSION]) THEN
      ASM_REWRITE_TAC[IN_SING; IN_ELIM_THM]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
   `module_dimension k
      (submodule_generated k (G:B group,(e:A->B->B)) (IMAGE (d:B->B) w))`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (d:B->B) w`) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `j:I` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(t:I->B->B) j x` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    SUBGOAL_THEN `x IN group_carrier(G:B group) /\ (j:I) IN ix`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "hf" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(j:I) IN ix`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(j0:I) IN ix`))) THEN
    EXPAND_TAC "d" THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`; `(t:I->B->B) j`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`(t:I->B->B) j0 x`; `(e:A->B->B) c x`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN BINOP_TAC THENL
     [USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kill")) THEN
  USE_THEN "shift" (MP_TAC o SPECL [`i:I`; `j0:I`; `c:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:I` STRIP_ASSUME_TAC) THEN
  USE_THEN "good" (MP_TAC o SPEC `m:I`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x IN group_carrier(G:B group)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "kill" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "hf" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(i:I) IN ix`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(j0:I) IN ix`))) THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0]);;

(* ========================================================================= *)
(* 3. A character of a commuting family of complex matrices.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Sums over the numbers below a bound.                                      *)
(* ------------------------------------------------------------------------- *)

let VSUM_LT_SUC_RIGHT = prove
 (`!(f:num->real^N) p. vsum {i | i < SUC p} f = vsum {i | i < p} f + f p`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{i:num | i < SUC p} = p INSERT {i | i < p}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    MATCH_ACCEPT_TAC VECTOR_ADD_SYM]);;

let VSUM_LT_ADD_SPLIT = prove
 (`!(f:num->real^N) m n.
        vsum {i | i < m + n} f =
        vsum {i | i < m} f + vsum {i | i < n} (\i. f (m + i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; LT; EMPTY_GSPEC; VSUM_CLAUSES; VECTOR_ADD_RID];
    ASM_REWRITE_TAC[ADD_CLAUSES; VSUM_LT_SUC_RIGHT; VECTOR_ADD_ASSOC]]);;

let VSUM_LT_ONE = prove
 (`!f:num->real^N. vsum {i | i < 1} f = f 0`,
  GEN_TAC THEN SUBGOAL_THEN `{i:num | i < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    REWRITE_TAC[VSUM_SING]]);;

(* ------------------------------------------------------------------------- *)
(* Matrices are functions num->num->complex read on the indices below m,     *)
(* vectors are functions num->complex; (p q) x = p (q x).                    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MATRIX_VECTOR_MUL_ASSOC = prove
 (`!m (p:num->num->complex) (q:num->num->complex) (x:num->complex) i.
        vsum {j | j < m} (\j. vsum {l | l < m} (\l. p i l * q l j) * x j) =
        vsum {l | l < m} (\l. p i l * vsum {j | j < m} (\j. q l j * x j))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
           FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:num` THEN
  DISCH_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let VSUM_COMPLEX_MATRIX_DELTA = prove
 (`!m (x:num->complex) i.
        i < m
        ==> vsum {j | j < m}
              (\j. (if i = j then Cx(&1) else Cx(&0)) * x j) = x i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\j. (if i = j then Cx(&1) else Cx(&0)) * (x:num->complex) j) =
    (\j. if j = i then x i else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
    ASM_CASES_TAC `j:num = i` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The complex vectors with m coordinates as a module: free_module           *)
(* complex_ring {i | i < m}. A matrix acts on it by an endomorphism.         *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_COMPLEX_LT_CARRIER = prove
 (`!m (x:num->complex).
        x IN group_carrier(FST(free_module complex_ring {i:num | i < m})) <=>
        EXTENSIONAL {i | i < m} x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; COMPLEX_RING_CLAUSES;
              IN_UNIV] THEN
  MATCH_MP_TAC(TAUT `q ==> (p /\ q <=> p)`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < m}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]);;

let VSUM_RESTRICTION_LT = prove
 (`!m (f:num->complex) (y:num->complex).
        vsum {j | j < m} (\j. f j * RESTRICTION {i | i < m} y j) =
        vsum {j | j < m} (\j. f j * y j)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM]);;

let FREE_MODULE_COMPLEX_MATRIX_ENDOMORPHISM = prove
 (`!m (p:num->num->complex).
        module_homomorphism complex_ring
         (free_module complex_ring {i:num | i < m},
          free_module complex_ring {i:num | i < m})
         (\x. RESTRICTION {i | i < m}
                (\i. vsum {j | j < m} (\j. p i j * x j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FREE_MODULE_COMPLEX_LT_CARRIER; FREE_MODULE_OPERATIONS;
              COMPLEX_RING_CLAUSES; IN_UNIV; VSUM_RESTRICTION_LT;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; COMPLEX_ADD_LDISTRIB; VSUM_ADD;
               FINITE_NUMSEG_LT; GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A combination of the matrices of a multiplicative family, times           *)
(* mt t1 - z, is again a combination, with the value multiplied by           *)
(* chi t1 - z.                                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MATRIX_COMBINATION_SHIFT = prove
 (`!m (rs:X->bool) (mul:X->X->X) (mt:X->num->num->complex)
     (chi:X->complex) r (c:num->complex) (f:num->X) t1 (z:complex).
        (!t u. t IN rs /\ u IN rs
               ==> mul t u IN rs /\ chi(mul t u) = chi t * chi u /\
                   (!i j. i < m /\ j < m
                          ==> mt (mul t u) i j =
                              vsum {l | l < m} (\l. mt t i l * mt u l j))) /\
        (!p. p < r ==> f p IN rs) /\ t1 IN rs
        ==> ?r' (c':num->complex) (f':num->X).
              (!p. p < r' ==> f' p IN rs) /\
              (!i j. i < m /\ j < m
                     ==> vsum {l | l < m}
                           (\l. vsum {p | p < r} (\p. c p * mt (f p) i l) *
                                mt t1 l j) -
                         z * vsum {p | p < r} (\p. c p * mt (f p) i j) =
                         vsum {p | p < r'} (\p. c' p * mt (f' p) i j)) /\
              vsum {p | p < r} (\p. c p * chi (f p)) * (chi t1 - z) =
              vsum {p | p < r'} (\p. c' p * chi (f' p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mulc fin t1" THEN
  MAP_EVERY EXISTS_TAC
   [`r + r:num`;
    `\p:num. if p < r then (c:num->complex) p else --z * c (p - r)`;
    `\p:num. if p < r then (mul:X->X->X) (f p) t1 else f (p - r)`] THEN
  REWRITE_TAC[VSUM_LT_ADD_SPLIT; ARITH_RULE `~(r + p:num < r)`; ADD_SUB2] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_SMT_TAC[];
      USE_THEN "fin" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING
     `a = a' /\ b' = --(z * b) ==> a - z * b = a' + b'`) THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum {p | p < r}
          (\p. vsum {l | l < m}
                (\l. ((c:num->complex) p *
                      (mt:X->num->num->complex) (f p) i l) * mt t1 l j))` THEN
      CONJ_TAC THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
        REFL_TAC;
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(mt:X->num->num->complex) (mul ((f:num->X) p) t1) i j =
          vsum {l | l < m} (\l. mt (f p) i l * mt t1 l j)`
        SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT;
                 COMPLEX_MUL_ASSOC]];
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_NEG; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING];
    MATCH_MP_TAC(COMPLEX_RING
     `a' = s * x /\ b' = --(z * s) ==> s * (x - z) = a' + b'`) THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(chi:X->complex) (mul ((f:num->X) p) t1) = chi (f p) * chi t1`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[COMPLEX_MUL_ASSOC]];
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_NEG; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The character of a commuting multiplicative family of matrices. The       *)
(* index set of the general theorem: the pairs of a complex combination of   *)
(* the matrices mt t and the same combination of the values chi t.           *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MATRICES_CHARACTER_EIGENVECTOR = prove
 (`!m (rs:X->bool) (mul:X->X->X) (eu:X) (mt:X->num->num->complex)
     (chi:X->complex).
        eu IN rs /\ chi eu = Cx(&1) /\
        (!i j. i < m /\ j < m
               ==> mt eu i j = if i = j then Cx(&1) else Cx(&0)) /\
        (!t u. t IN rs /\ u IN rs
               ==> mul t u IN rs /\ chi(mul t u) = chi t * chi u /\
                   (!i j. i < m /\ j < m
                          ==> mt (mul t u) i j =
                              vsum {l | l < m} (\l. mt t i l * mt u l j))) /\
        (!t u i j. t IN rs /\ u IN rs /\ i < m /\ j < m
                   ==> vsum {l | l < m} (\l. mt t i l * mt u l j) =
                       vsum {l | l < m} (\l. mt u i l * mt t l j)) /\
        (!r (c:num->complex) (f:num->X).
              (!p. p < r ==> f p IN rs) /\
              (!i j. i < m /\ j < m
                     ==> vsum {p | p < r} (\p. c p * mt (f p) i j) = Cx(&0))
              ==> vsum {p | p < r} (\p. c p * chi (f p)) = Cx(&0))
        ==> ?v. ~(!j. j < m ==> v j = Cx(&0)) /\
                !t i. t IN rs /\ i < m
                      ==> vsum {j | j < m} (\j. mt t i j * v j) =
                          chi t * v i`,
  REPEAT GEN_TAC THEN INTRO_TAC "eu chieu mteu mulc comm rt" THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `free_module complex_ring {i:num | i < m}`;
    `\(q:(num->num->complex)#complex) (x:num->complex).
        RESTRICTION {i:num | i < m}
          (\i. vsum {j | j < m} (\j. FST q i j * x j))`;
    `SND:(num->num->complex)#complex->complex`;
    `{q:(num->num->complex)#complex |
      ?r (c:num->complex) (f:num->X).
          (!p. p < r ==> f p IN rs) /\
          (!i j. i < m /\ j < m
                 ==> FST q i j =
                     vsum {p | p < r}
                       (\p. c p * (mt:X->num->num->complex) (f p) i j)) /\
          SND q = vsum {p | p < r} (\p. c p * (chi:X->complex) (f p))}`;
    `{((mt:X->num->num->complex) t,(chi:X->complex) t) | t | t IN rs}`]
   MODULE_ENDOMORPHISMS_CHARACTER_EIGENVECTOR) THEN
  REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
    MODULE_FREE_MODULE; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_SUB;
    FREE_MODULE_COMPLEX_MATRIX_ENDOMORPHISM;
    FREE_MODULE_COMPLEX_LT_CARRIER; FREE_MODULE_OPERATIONS;
    FREE_MODULE_INV_DIV] THEN
  SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[RESTRICTION_UNIQUE; VSUM_RESTRICTION_LT;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM; FST; SND] THEN
      X_GEN_TAC `t0:X` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`1`; `\p:num. Cx(&1)`; `\p:num. (t0:X)`] THEN
      ASM_REWRITE_TAC[VSUM_LT_ONE; COMPLEX_MUL_LID];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; FST] THEN
      X_GEN_TAC `t0:X` THEN DISCH_TAC THEN X_GEN_TAC `t1:X` THEN
      DISCH_TAC THEN X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
      X_GEN_TAC `i:num` THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
      DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_MATRIX_VECTOR_MUL_ASSOC] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN USE_THEN "comm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `((mt:X->num->num->complex) eu,(chi:X->complex) eu)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`1`; `\p:num. Cx(&1)`; `\p:num. (eu:X)`] THEN
        ASM_REWRITE_TAC[VSUM_LT_ONE; COMPLEX_MUL_LID];
        X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
        DISCH_TAC THEN TRANS_TAC EQ_TRANS
         `vsum {j | j < m}
            (\j. (if i = j then Cx(&1) else Cx(&0)) * (x:num->complex) j)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          ASM_SIMP_TAC[];
          ASM_SIMP_TAC[VSUM_COMPLEX_MATRIX_DELTA]]];
      MAP_EVERY X_GEN_TAC
       [`q:(num->num->complex)#complex`; `q1:(num->num->complex)#complex`;
        `z:complex`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `c:num->complex`
         (X_CHOOSE_THEN `f:num->X` STRIP_ASSUME_TAC)))
       (X_CHOOSE_THEN `t1:X` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       [`m:num`; `rs:X->bool`; `mul:X->X->X`; `mt:X->num->num->complex`;
        `chi:X->complex`; `r:num`; `c:num->complex`; `f:num->X`; `t1:X`;
        `z:complex`] COMPLEX_MATRIX_COMBINATION_SHIFT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r':num` (X_CHOOSE_THEN `c':num->complex`
        (X_CHOOSE_THEN `f':num->X` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC
       `(\i j. vsum {p | p < r'}
                (\p. (c':num->complex) p *
                     (mt:X->num->num->complex) (f' p) i j)),
        vsum {p | p < r'}
          (\p. (c':num->complex) p * (chi:X->complex) (f' p))` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [`r':num`; `c':num->complex`; `f':num->X`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum {j | j < m}
         (\j. (vsum {l | l < m}
                (\l. vsum {p | p < r}
                       (\p. (c:num->complex) p *
                            (mt:X->num->num->complex) (f p) i l) *
                     mt t1 l j) -
               z * vsum {p | p < r} (\p. c p * mt (f p) i j)) *
              (x:num->complex) j)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN
      MP_TAC(ISPECL
       [`m:num`;
        `\i l. vsum {p | p < r}
                (\p. (c:num->complex) p *
                     (mt:X->num->num->complex) (f p) i l)`;
        `(mt:X->num->num->complex) t1`; `x:num->complex`; `i:num`]
       COMPLEX_MATRIX_VECTOR_MUL_ASSOC) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC(COMPLEX_RING
       `v = v' ==> a * v - (z * a) * y = a * (v' - z * y)`) THEN
      REFL_TAC;
      X_GEN_TAC `q:(num->num->complex)#complex` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `c:num->complex`
         (X_CHOOSE_THEN `f:num->X` STRIP_ASSUME_TAC)))
       (LABEL_TAC "kill")) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "rt" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      REMOVE_THEN "kill" (MP_TAC o SPEC
       `RESTRICTION {i:num | i < m}
          (\l. if l = j then Cx(&1) else Cx(&0))`) THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[VSUM_RESTRICTION_LT; RESTRICTION; IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `!a:num->complex.
            vsum {l | l < m}
              (\l. a l * (if l = j then Cx(&1) else Cx(&0))) = a j`
       (fun th -> REWRITE_TAC[th]) THEN
      GEN_TAC THEN
      SUBGOAL_THEN
       `(\l. (a:num->complex) l * (if l = j then Cx(&1) else Cx(&0))) =
        (\l. if l = j then a j else vec 0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `l:num` THEN
        ASM_CASES_TAC `l:num = j` THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
        ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")))) THEN
  EXISTS_TAC `v:num->complex` THEN CONJ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[RESTRICTION_UNIQUE; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`t0:X`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "ev" (MP_TAC o SPEC
     `((mt:X->num->num->complex) t0,(chi:X->complex) t0)`) THEN
    REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN
    ANTS_TAC THENL [EXISTS_TAC `t0:X` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM]]);;

(* ========================================================================= *)
(* 4. A character of matrices that preserve a lattice.                       *)
(* ========================================================================= *)

let VSUM_COMPLEX_BILINEAR_SWAP = prove
 (`!(s:A->bool) (t:B->bool) (c:A->complex) (a:A->B->complex)
    (b:B->complex).
        FINITE s /\ FINITE t
        ==> vsum t (\y. vsum s (\p. c p * a p y) * b y) =
            vsum s (\p. c p * vsum t (\y. a p y * b y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:A` THEN
  DISCH_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* If the rows a p (p < r) go to rows q p under a change of the pairing, and *)
(* a combination of the q p is 0, then the combination of the a p pairs to   *)
(* 0.                                                                        *)
(* ------------------------------------------------------------------------- *)

let VSUM_COMPLEX_COMBINATION_ZERO = prove
 (`!r m n (c:num->complex) (a:num->num->complex) (q:num->num->complex)
     (b:num->complex) (d:num->complex).
        (!p. p < r
             ==> vsum {y | y < m} (\y. a p y * b y) =
                 vsum {l | l < n} (\l. q p l * d l)) /\
        (!l. l < n ==> vsum {p | p < r} (\p. c p * q p l) = Cx(&0))
        ==> vsum {y | y < m} (\y. vsum {p | p < r} (\p. c p * a p y) * b y) =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VSUM_COMPLEX_BILINEAR_SWAP; FINITE_NUMSEG_LT] THEN
  TRANS_TAC EQ_TRANS
   `vsum {p | p < r}
      (\p. (c:num->complex) p *
           vsum {l | l < n} (\l. (q:num->num->complex) p l * d l))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    SIMP_TAC[GSYM VSUM_COMPLEX_BILINEAR_SWAP; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `l:num` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Let the n + n rows lb x in C^n be independent over the reals, let the     *)
(* n by n complex matrices sm t (t in rs, a set with a commutative           *)
(* multiplication under which sm is multiplicative) satisfy                  *)
(* lb x * sm t = sum_y nn t x y * lb y with integer matrices nn t, and let   *)
(* chi : rs -> C be multiplicative with chi eu = 1 and such that every       *)
(* integer relation among the nn t holds among the chi t. Then chi or its    *)
(* complex conjugate occurs: there is v, not 0, with sm t v = chi t v for    *)
(* all t, or with sm t v = cnj(chi t) v for all t. (Both cases happen: the   *)
(* Gaussian integers acting on C with chi the conjugation.) Proof: the       *)
(* theorem above for the block matrices diag(sm t, cnj(sm t)) of size n + n: *)
(* a complex relation among them is a relation among the nn t, because a     *)
(* row m with m * lb = 0 and m * cnj lb = 0 has real and imaginary part 0.   *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_LATTICE_MATRICES_CHARACTER_EIGENVECTOR = prove
 (`!n (rs:X->bool) (mul:X->X->X) (eu:X) (sm:X->num->num->complex)
     (nn:X->num->num->int) (lb:num->num->complex) (chi:X->complex).
        eu IN rs /\ chi eu = Cx(&1) /\
        (!i j. i < n /\ j < n
               ==> sm eu i j = if i = j then Cx(&1) else Cx(&0)) /\
        (!t u. t IN rs /\ u IN rs
               ==> mul t u IN rs /\ mul t u = mul u t /\
                   chi(mul t u) = chi t * chi u /\
                   (!i j. i < n /\ j < n
                          ==> sm (mul t u) i j =
                              vsum {l | l < n} (\l. sm t i l * sm u l j))) /\
        (!r:num->real.
              (!i. i < n
                   ==> vsum {x | x < n + n} (\x. Cx(r x) * lb x i) = Cx(&0))
              ==> !x. x < n + n ==> r x = &0) /\
        (!t x j. t IN rs /\ x < n + n /\ j < n
                 ==> vsum {l | l < n} (\l. lb x l * sm t l j) =
                     vsum {y | y < n + n}
                       (\y. Cx(real_of_int(nn t x y)) * lb y j)) /\
        (!r (z:num->int) (f:num->X).
              (!p. p < r ==> f p IN rs) /\
              (!x y. x < n + n /\ y < n + n
                     ==> isum {p | p < r} (\p. z p * nn (f p) x y) = &0)
              ==> vsum {p | p < r} (\p. Cx(real_of_int(z p)) * chi (f p)) =
                  Cx(&0))
        ==> ?v. ~(!j. j < n ==> v j = Cx(&0)) /\
                ((!t i. t IN rs /\ i < n
                        ==> vsum {j | j < n} (\j. sm t i j * v j) =
                            chi t * v i) \/
                 (!t i. t IN rs /\ i < n
                        ==> vsum {j | j < n} (\j. sm t i j * v j) =
                            cnj(chi t) * v i))`,
  REPEAT GEN_TAC THEN INTRO_TAC "eu chieu smeu mulc ind lat irel" THEN
  REMOVE_THEN "ind" (LABEL_TAC "ind" o MATCH_MP (TAUT `p ==> ~ ~p`)) THEN
  ABBREV_TAC
   `bm = \(t:X) (i:num) (j:num).
            if i < n /\ j < n then (sm:X->num->num->complex) t i j
            else if n <= i /\ n <= j then cnj(sm t (i - n) (j - n))
            else Cx(&0)` THEN
  SUBGOAL_THEN
   `(!t i j. i < n /\ j < n
             ==> (bm:X->num->num->complex) t i j = sm t i j) /\
    (!t i j. i < n ==> bm t i (n + j) = Cx(&0)) /\
    (!t i j. j < n ==> bm t (n + i) j = Cx(&0)) /\
    (!t i j. bm t (n + i) (n + j) = cnj(sm t i j))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "bm" THEN
    SIMP_TAC[ARITH_RULE `~(n + j:num < n)`; LE_ADD; ADD_SUB2;
             ARITH_RULE `i < n ==> ~(n <= i:num)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < n + n ==> i < n \/ ?k. k < n /\ i = n + k`
  (LABEL_TAC "ixs") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i:num < n` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `i - n:num` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t u i j. i < n /\ j < n
               ==> vsum {l | l < n}
                     (\l. (bm:X->num->num->complex) t i l * bm u l j) =
                   vsum {l | l < n} (\l. sm t i l * sm u l j)) /\
    (!t u i j. vsum {l | l < n} (\l. bm t i l * bm u l (n + j)) = Cx(&0)) /\
    (!t u i j. vsum {l | l < n} (\l. bm t (n + i) l * bm u l j) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
    FIRST
     [MATCH_MP_TAC VSUM_EQ;
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0] THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t u i j. t IN rs /\ u IN rs /\ i < n + n /\ j < n + n
              ==> (bm:X->num->num->complex) (mul t u) i j =
                  vsum {l | l < n + n} (\l. bm t i l * bm u l j)`
  (LABEL_TAC "bmul") THENL
   [MAP_EVERY X_GEN_TAC [`t:X`; `u:X`; `i:num`; `j:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN (fun th -> USE_THEN "ixs" (fun ixs ->
        STRIP_ASSUME_TAC(MATCH_MP ixs th)))))) THEN
    USE_THEN "mulc" (MP_TAC o SPECL [`t:X`; `u:X`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[];
       DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)]) THEN
    ASM_SIMP_TAC[VSUM_LT_ADD_SPLIT; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                 CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_LID; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n + n /\ j < n + n
          ==> (bm:X->num->num->complex) eu i j =
              if i = j then Cx(&1) else Cx(&0)`
  (LABEL_TAC "bunit") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN (fun th -> USE_THEN "ixs" (fun ixs ->
      STRIP_ASSUME_TAC(MATCH_MP ixs th)))) THEN
    ASM_SIMP_TAC[EQ_ADD_LCANCEL; ARITH_RULE `i < n ==> ~(i = n + k:num)`;
                 ARITH_RULE `j < n ==> ~(n + k:num = j)`] THEN
    TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CX]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r (c:num->complex) (f:num->X).
        (!p. p < r ==> f p IN rs) /\
        (!i j. i < n + n /\ j < n + n
               ==> vsum {p | p < r}
                     (\p. c p * (bm:X->num->num->complex) (f p) i j) = Cx(&0))
        ==> vsum {p | p < r} (\p. c p * (chi:X->complex) (f p)) = Cx(&0)`
  (LABEL_TAC "brt") THENL
   [MAP_EVERY X_GEN_TAC [`r:num`; `c:num->complex`; `f:num->X`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "brel")) THEN
    SUBGOAL_THEN
     `(!l i. l < n /\ i < n
             ==> vsum {p | p < r}
                  (\p. (c:num->complex) p *
                       (sm:X->num->num->complex) (f p) l i) = Cx(&0)) /\
      (!l i. l < n /\ i < n
             ==> vsum {p | p < r} (\p. c p * cnj(sm (f p) l i)) = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`l:num`; `i:num`] THEN STRIP_TAC THENL
       [REMOVE_THEN "brel" (MP_TAC o SPECL [`l:num`; `i:num`]) THEN
        ASM_SIMP_TAC[ARITH_RULE `l < n ==> l < n + n:num`];
        REMOVE_THEN "brel" (MP_TAC o SPECL [`n + l:num`; `n + i:num`]) THEN
        ASM_SIMP_TAC[LT_ADD_LCANCEL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE({x:num | x < n + n} CROSS {y:num | y < n + n})`
     (fun th -> MP_TAC(ISPECL
       [`{p:num | p < r}`;
        `\(p:num) (e:num#num).
            (nn:X->num->num->int) (f p) (FST e) (SND e)`;
        `\p:num. (chi:X->complex) (f p)`]
       (MATCH_MP INTEGER_RELATIONS_IMP_COMPLEX_RELATIONS th)))
    THENL [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                FST; SND] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `z:num->int` THEN DISCH_TAC THEN
      USE_THEN "irel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y0:num`] THEN STRIP_TAC THEN
    ABBREV_TAC
     `mrow = \y:num. vsum {p | p < r}
                (\p. (c:num->complex) p *
                     Cx(real_of_int((nn:X->num->num->int) (f p) x y)))` THEN
    SUBGOAL_THEN `!y. y < n + n ==> (mrow:num->complex) y = Cx(&0)`
    MP_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `y0:num`) THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "mrow" THEN REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> vsum {y | y < n + n}
                (\y. (mrow:num->complex) y * (lb:num->num->complex) y i) =
              Cx(&0)`
    (LABEL_TAC "cl1") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "mrow" THEN
      MATCH_MP_TAC VSUM_COMPLEX_COMBINATION_ZERO THEN
      MAP_EVERY EXISTS_TAC
       [`n:num`; `\(p:num) (l:num). (sm:X->num->num->complex) (f p) l i`;
        `\l:num. (lb:num->num->complex) x l`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "lat" (MP_TAC o SPECL [`(f:num->X) p`; `x:num`; `i:num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> vsum {y | y < n + n}
                (\y. cnj((mrow:num->complex) y) *
                     (lb:num->num->complex) y i) = Cx(&0)`
    (LABEL_TAC "cl2") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `vsum {y | y < n + n}
          (\y. (mrow:num->complex) y * cnj((lb:num->num->complex) y i)) =
        Cx(&0)`
      (MP_TAC o AP_TERM `cnj`) THENL
       [ALL_TAC;
        SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CNJ; CNJ_CX]] THEN
      EXPAND_TAC "mrow" THEN
      MATCH_MP_TAC VSUM_COMPLEX_COMBINATION_ZERO THEN
      MAP_EVERY EXISTS_TAC
       [`n:num`;
        `\(p:num) (l:num). cnj((sm:X->num->num->complex) (f p) l i)`;
        `\l:num. cnj((lb:num->num->complex) x l)`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "lat" (MP_TAC o SPECL [`(f:num->X) p`; `x:num`; `i:num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
      SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CX] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> vsum {y | y < n + n}
               (\y. Cx(Re((mrow:num->complex) y)) *
                    (lb:num->num->complex) y i) = Cx(&0) /\
              vsum {y | y < n + n} (\y. Cx(Im(mrow y)) * lb y i) = Cx(&0)`
    (LABEL_TAC "pq") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "cl1" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
      USE_THEN "cl2" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
      SUBGOAL_THEN
       `vsum {y | y < n + n}
          (\y. (mrow:num->complex) y * (lb:num->num->complex) y i) =
        vsum {y | y < n + n} (\y. Cx(Re(mrow y)) * lb y i) +
        ii * vsum {y | y < n + n} (\y. Cx(Im(mrow y)) * lb y i) /\
        vsum {y | y < n + n} (\y. cnj(mrow y) * lb y i) =
        vsum {y | y < n + n} (\y. Cx(Re(mrow y)) * lb y i) -
        ii * vsum {y | y < n + n} (\y. Cx(Im(mrow y)) * lb y i)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; GSYM VSUM_SUB;
                 FINITE_NUMSEG_LT] THEN
        CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:num` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        SPEC_TAC(`(mrow:num->complex) y`,`w:complex`) THEN GEN_TAC THENL
         [MP_TAC(SPEC `w:complex` COMPLEX_EXPAND);
          MP_TAC(AP_TERM `cnj` (SPEC `w:complex` COMPLEX_EXPAND)) THEN
          REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX]] THEN
        CONV_TAC COMPLEX_RING;
        ABBREV_TAC
         `pr = vsum {y | y < n + n}
                 (\y. Cx(Re((mrow:num->complex) y)) *
                      (lb:num->num->complex) y i)` THEN
        ABBREV_TAC
         `qi = vsum {y | y < n + n}
                 (\y. Cx(Im((mrow:num->complex) y)) *
                      (lb:num->num->complex) y i)` THEN
        MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    USE_THEN "ind" (fun th ->
      MP_TAC(SPEC `\y:num. Re((mrow:num->complex) y)`
               (REWRITE_RULE[] th)) THEN
      MP_TAC(SPEC `\y:num. Im((mrow:num->complex) y)`
               (REWRITE_RULE[] th))) THEN
    ASM_SIMP_TAC[COMPLEX_EQ; RE_CX; IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t i (v:num->complex).
          i < n
          ==> vsum {j | j < n} (\j. (bm:X->num->num->complex) t i j * v j) =
              vsum {j | j < n} (\j. sm t i j * v j)) /\
    (!t i (v:num->complex).
          vsum {j | j < n} (\j. bm t (n + i) j * v j) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN
    FIRST
     [MATCH_MP_TAC VSUM_EQ;
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0] THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n + n:num`; `rs:X->bool`; `mul:X->X->X`; `eu:X`;
    `bm:X->num->num->complex`; `chi:X->complex`]
   COMPLEX_MATRICES_CHARACTER_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`t:X`; `u:X`] THEN STRIP_TAC THEN
      USE_THEN "mulc" (MP_TAC o SPECL [`t:X`; `u:X`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
      REPEAT STRIP_TAC THEN USE_THEN "bmul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`t:X`; `u:X`; `i:num`; `j:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(bm:X->num->num->complex) (mul t u) i j =
        vsum {l | l < n + n} (\l. bm t i l * bm u l j) /\
        bm (mul u t) i j = vsum {l | l < n + n} (\l. bm u i l * bm t l j)`
      (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
       [CONJ_TAC THEN USE_THEN "bmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "vnz") (LABEL_TAC "ev"))) THEN
  ASM_CASES_TAC `!j. j < n ==> (v:num->complex) j = Cx(&0)` THENL
   [EXISTS_TAC `\j:num. cnj((v:num->complex) (n + j))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN REMOVE_THEN "vnz" MP_TAC THEN REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN
      DISCH_THEN(fun th -> USE_THEN "ixs" (fun ixs ->
        STRIP_ASSUME_TAC(MATCH_MP ixs th))) THEN
      ASM_SMT_TAC[CNJ_EQ_0];
      DISJ2_TAC THEN MAP_EVERY X_GEN_TAC [`t:X`; `i:num`] THEN STRIP_TAC THEN
      USE_THEN "ev" (MP_TAC o SPECL [`t:X`; `n + i:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[VSUM_LT_ADD_SPLIT; COMPLEX_ADD_LID] THEN
      DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
      SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG_LT; CNJ_MUL; CNJ_CNJ]];
    EXISTS_TAC `v:num->complex` THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    MAP_EVERY X_GEN_TAC [`t:X`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "ev" (MP_TAC o SPECL [`t:X`; `i:num`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < n + n:num`]; ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_LT_ADD_SPLIT; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ADD_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_tie_eigenchar_saved_interface;;
type_invention_error := mg_tie_eigenchar_saved_tie;;
