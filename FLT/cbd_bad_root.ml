(* ========================================================================= *)
(* cbd_bad_root.ml -- the n-th power map near 1 on GL2 of a local field,     *)
(* n = 2 or 3, in every residue characteristic (the matching functions at    *)
(* the non-split bad places of GL2; Langlands-Tunnell).                      *)
(*                                                                           *)
(* Setting: k a local field (ANT/local_fields.ml) with a nonarchimedean      *)
(* absolute value f whose unit ball is local_integers k                      *)
(* (local_field_absolute_value k f of cbd_bad_defs.ml), l = f(n) the         *)
(* absolute value of n. The tube gl2_unipotent_tube (k,f) e is the set of    *)
(* the g in GL2(k) with f(trace g - 2) <= e and f(det(g - 1)) <= e^2.        *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*   GL2_UNIPOTENT_TUBE_CLOPEN      the tube is open and closed (e > 0);     *)
(*   GL2_UNIPOTENT_TUBE_INVARIANT   it is invariant under conjugation and    *)
(*       under automorphisms that preserve f, increases with e and contains  *)
(*       1;                                                                  *)
(*   GL2_POWER_INJECTIVE_UNIPOTENT_TUBE   g |-> g^n is injective on the tube *)
(*       of radius r < l^2;                                                  *)
(*   GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE   for 0 < r < l^2 in the value   *)
(*       group, g |-> g^n is a homeomorphism from the tube of radius r onto  *)
(*       the tube of radius r l.                                             *)
(* Also (last section): the inverse commutes with the                        *)
(* conjugations and with the automorphisms that preserve f                   *)
(* (CBDROOT_ROOT_CONJUGATION, CBDROOT_ROOT_AUTOMORPHISM).                    *)
(*                                                                           *)
(* General lemmas (first three sections): the powers of a conjugate          *)
(* (GROUP_POW_CONJUGATION); over a ring that is complete for an ideal j, a   *)
(* map X |-> X + p(X) of the N x N matrices with p contracting for the       *)
(* j-adic filtration is bijective (RING_MATRIX_ADIC_PERTURBATION_BIJECTIVE:  *)
(* successive approximation, the limits by ADICALLY_COMPLETE of              *)
(* Algebra/completion.ml), in particular X |-> X + e2 X^2 + e3 X^3 for e2,   *)
(* e3 in j (RING_MATRIX_ADIC_CUBIC_PERTURBATION); this is the n-th power     *)
(* map on 1 + c M_N, because (1 + c X)^2 = 1 + 2c (X + (c/2) X^2) and        *)
(* (1 + c X)^3 = 1 + 3c (X + c X^2 + (c^2/3) X^3): square and cube roots of  *)
(* 1 + 2c Y and 1 + 3c Y exist in 1 + c M_N                                  *)
(* (RING_MATRIX_ADIC_SQUARE_ROOT_ONE_PLUS, RING_MATRIX_ADIC_CUBE_ROOT_ONE_   *)
(* PLUS) and are unique over a domain (..._ONE_PLUS_INJECTIVE).              *)
(*                                                                           *)
(* Route. (1) With t = trace g and d = det g: g^2 = t g - d and g^3 =        *)
(* (t^2 - d) g - t d, so trace and determinant of g^n are polynomials in     *)
(* (t,d), and for g, g' in the tube of radius r < l^2                        *)
(*      l f(d - d') = f(det g^n - det g'^n),                                 *)
(*      l^2 f(t - t') <= max (f(trace g^n - trace g'^n))                     *)
(*                           (f(det g^n - det g'^n))                         *)
(* (CBDROOT_POWER_LIPSCHITZ), and c1 g = g^n + c0 with c1 = t, c0 = d (n =   *)
(* 2), c1 = t^2 - d, c0 = t d (n = 3), f(c1) = l (CBDROOT_POWER_FORMULA).    *)
(* This gives injectivity, and the continuity of every right inverse with    *)
(* values in the tube (CBDROOT_ROOT_CONTINUOUS), without compactness.        *)
(* (2) K(c) = {1 + c X | X integral} lies in the tube of radius f c, and     *)
(* g |-> g^n maps K(c) onto K(n c) for f c < l^2, by the general lemma at    *)
(* local_integers k (CBDROOT_BALL_POWER_SURJECTIVE). (3) Every element of    *)
(* the tube of radius f c is conjugate to an element of K(c): for X = g - 1  *)
(* not scalar by y = [c v | X v] (CBDROOT_TUBE_CONJUGATE_BALL). (4) Hence    *)
(* the power map sends the tube of radius f c onto the tube of radius        *)
(* f(n c), and the inverse is chosen by the choice operator.                 *)
(*                                                                           *)
(* Nothing of cbd_bad_localpair.ml is used: the file needs                   *)
(* FLT/cbd_bad_defs.ml only (the definitions),                               *)
(* TOPOLOGICAL_RING_ABSOLUTE_VALUE of FLT/adeles_topology.ml, the            *)
(* continuity lemmas of FLT/localfield_topology.ml and FLT/gltopology.ml,    *)
(* and the library facts on local fields (ANT/local_fields.ml).              *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 64 theorems of this file are kept.  *)

let cbd_bad_root_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
needs "ANT/dedekind_absolute_lemmas.ml";;
type_invention_error := true;;

let cbd_bad_root_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The powers of a conjugate.                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_POW_CONJUGATION = prove
 (`!G (a:A) x n.
        a IN group_carrier G /\ x IN group_carrier G
        ==> group_pow G (group_conjugation G a x) n =
            group_conjugation G a (group_pow G x n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THENL
   [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RINV; GROUP_INV];
    SUBGOAL_THEN `group_pow G (x:A) n IN group_carrier G` MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SPEC_TAC(`group_pow G (x:A) n`,`p:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Matrices over a ring that is complete for an ideal j: congruences of      *)
(* products modulo an ideal; a map X |-> X + p(X) with p contracting for the *)
(* j-adic filtration is a bijection of the N x N matrices; the cases p(X) =  *)
(* e2 X^2 + e3 X^3 and p(X) = e X^2 with coefficients in j.                  *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_CONGRUENT = prove
 (`!r (j:A->bool) (x:A^N^N) (x':A^N^N) (y:A^N^N) (y':A^N^N).
        ring_ideal r j /\
        ring_matrix r x /\ ring_matrix r x' /\
        ring_matrix r y /\ ring_matrix r y' /\
        (!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
               ==> ring_sub r (x$a$b) (x'$a$b) IN j) /\
        (!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
               ==> ring_sub r (y$a$b) (y'$a$b) IN j)
        ==> !a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
                  ==> ring_sub r ((ring_matrix_mul r x y:A^N^N)$a$b)
                                 ((ring_matrix_mul r x' y':A^N^N)$a$b) IN j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `c:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB_MUL THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_ADIC_PERTURBATION_BIJECTIVE = prove
 (`!r (j:A->bool) (p:A^N^N->A^N^N).
        ring_ideal r j /\ adically_complete r j /\
        (!x. ring_matrix r x ==> ring_matrix r (p x)) /\
        (!x x' k.
           ring_matrix r x /\ ring_matrix r x' /\
           (!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
                  ==> ring_sub r (x$a$b) (x'$a$b) IN ideal_pow r j k)
           ==> !a b. 1 <= a /\ a <= dimindex(:N) /\
                     1 <= b /\ b <= dimindex(:N)
                     ==> ring_sub r ((p x:A^N^N)$a$b) ((p x':A^N^N)$a$b) IN
                         ideal_pow r j (k + 1))
        ==> !y. ring_matrix r y
                ==> ?!x. ring_matrix r x /\ ring_matrix_add r x (p x) = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ADICALLY_COMPLETE th]) THEN
  DISCH_THEN(fun th ->
    let sep = CONJUNCT1(CONJUNCT1 th) and lim = CONJUNCT2(CONJUNCT1 th) in
    MP_TAC(CONJUNCT2 th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pm") (LABEL_TAC "contr")) THEN
  X_GEN_TAC `y:A^N^N` THEN DISCH_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`y:A^N^N`;
      `\(u:A^N^N) (n:num).
          (lambda a b. ring_sub r ((y:A^N^N)$a$b)
                                  (((p:A^N^N->A^N^N) u)$a$b)):A^N^N`]
     num_RECURSION) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->A^N^N` (fun th ->
      SUBGOAL_THEN
       `(u:num->A^N^N) 0 = y /\
        !n a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
                ==> ((u (SUC n)):A^N^N)$a$b =
                    ring_sub r ((y:A^N^N)$a$b)
                               (((p:A^N^N->A^N^N) (u n))$a$b)`
      STRIP_ASSUME_TAC THENL [SIMP_TAC[th; LAMBDA_BETA]; ALL_TAC])) THEN
    SUBGOAL_THEN
     `!n a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
              ==> ((u:num->A^N^N) n)$a$b IN ring_carrier r`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
              ==> ring_sub r (((u:num->A^N^N) (SUC n))$a$b) ((u n)$a$b) IN
                  ideal_pow r j n`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[IDEAL_POW_0] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_sub r (((u:num->A^N^N) (SUC(SUC n)))$a$b) ((u (SUC n))$a$b) =
        ring_neg r (ring_sub r (((p:A^N^N->A^N^N) (u (SUC n)))$a$b)
                               ((p (u n))$a$b))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `ring_sub r (ring_sub r y p1) (ring_sub r y p0):A =
          ring_neg r (ring_sub r p1 p0)`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [ADD1] THEN
      USE_THEN "contr" (MP_TAC o SPECL
       [`(u:num->A^N^N) (SUC n)`; `(u:num->A^N^N) n`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?l:num->num->A.
        !a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
              ==> l a b IN ring_carrier r /\
                  !n. ring_sub r (l a b) (((u:num->A^N^N) n)$a$b) IN
                      ideal_pow r j n`
    (X_CHOOSE_TAC `l:num->num->A`) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      MP_TAC(SPEC `\n:num. ((u:num->A^N^N) n)$a$b` lim) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `x:A^N^N = lambda a b. (l:num->num->A) a b` THEN
    SUBGOAL_THEN
     `!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
            ==> (x:A^N^N)$a$b IN ring_carrier r /\
                !n. ring_sub r (x$a$b) (((u:num->A^N^N) n)$a$b) IN
                    ideal_pow r j n`
    ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN SIMP_TAC[LAMBDA_BETA] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `x:A^N^N` THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_ADD_COMPONENT] THEN
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:A^N^N)$a$b IN ring_carrier r /\
      ((p:A^N^N->A^N^N) x)$a$b IN ring_carrier r /\
      (y:A^N^N)$a$b IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `ring_add r ((x:A^N^N)$a$b) (((p:A^N^N->A^N^N) x)$a$b)`;
      `(y:A^N^N)$a$b`] RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[RING_ADD] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC sep THEN ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN
     `ring_sub r (ring_add r ((x:A^N^N)$a$b) (((p:A^N^N->A^N^N) x)$a$b))
                 ((y:A^N^N)$a$b) =
      ring_add r (ring_sub r (x$a$b) (((u:num->A^N^N) (SUC n))$a$b))
                 (ring_sub r ((p x)$a$b) ((p (u n))$a$b))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r x px) y:A =
        ring_add r (ring_sub r x (ring_sub r y pu)) (ring_sub r px pu)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `n:num`]
      IDEAL_POW_SUC_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ADD1] THEN
    USE_THEN "contr" (MP_TAC o SPECL
     [`x:A^N^N`; `(u:num->A^N^N) n`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A^N^N`; `x':A^N^N`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
            ==> ring_sub r ((x:A^N^N)$a$b) ((x':A^N^N)$a$b) IN
                ideal_pow r j n`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[IDEAL_POW_0] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub r ((x:A^N^N)$a$b) ((x':A^N^N)$a$b) =
      ring_neg r (ring_sub r (((p:A^N^N->A^N^N) x)$a$b) ((p x')$a$b))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `x:A^N^N`; `(p:A^N^N->A^N^N) x`;
                     `a:num`; `b:num`] RING_MATRIX_ADD_COMPONENT) THEN
      MP_TAC(ISPECL [`r:A ring`; `x':A^N^N`; `(p:A^N^N->A^N^N) x'`;
                     `a:num`; `b:num`] RING_MATRIX_ADD_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        MP_TAC(TRANS (SYM th1) th2))) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r x' px' = ring_add r x px
        ==> ring_sub r x x':A = ring_neg r (ring_sub r px px')`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; ADD1] THEN
    USE_THEN "contr" (MP_TAC o SPECL [`x:A^N^N`; `x':A^N^N`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(x:A^N^N)$a$b`; `(x':A^N^N)$a$b`]
    RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC sep THEN ASM_SIMP_TAC[RING_SUB]));;

let RING_MATRIX_ADIC_CUBIC_PERTURBATION = prove
 (`!r (j:A->bool) e2 e3 (y:A^N^N).
        ring_ideal r j /\ adically_complete r j /\
        e2 IN j /\ e3 IN j /\ ring_matrix r y
        ==> ?!x. ring_matrix r x /\
                 ring_matrix_add r x
                  (ring_matrix_add r
                    (ring_matrix_mul r (ring_matrix_scalar r e2)
                                       (ring_matrix_mul r x x))
                    (ring_matrix_mul r (ring_matrix_scalar r e3)
                       (ring_matrix_mul r x (ring_matrix_mul r x x)))) = y`,
  let entry = prove
   (`!r (x:A^N^N) y a b.
        1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
        ==> (ring_matrix_mul r x y:A^N^N)$a$b IN ring_carrier r`,
    REWRITE_TAC[REWRITE_RULE[ring_matrix] RING_MATRIX_MUL])
  and scal = prove
   (`!r (j:A->bool) e u u' k.
        ring_ideal r j /\ e IN j /\
        u IN ring_carrier r /\ u' IN ring_carrier r /\
        ring_sub r u u' IN ideal_pow r j k
        ==> ring_sub r (ring_mul r e u) (ring_mul r e u') IN
            ideal_pow r j (k + 1)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(j:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r e u) (ring_mul r e u'):A =
      ring_mul r e (ring_sub r u u')`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r e u) (ring_mul r e u'):A =
        ring_mul r e (ring_sub r u u')`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `k + 1 = 1 + k` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
    ASM_SIMP_TAC[IDEAL_POW_1]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e2:A) IN ring_carrier r /\ e3 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `j:A->bool`;
    `\x:A^N^N.
       ring_matrix_add r
        (ring_matrix_mul r (ring_matrix_scalar r e2)
                           (ring_matrix_mul r x x))
        (ring_matrix_mul r (ring_matrix_scalar r e3)
           (ring_matrix_mul r x (ring_matrix_mul r x x))):A^N^N`]
   RING_MATRIX_ADIC_PERTURBATION_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_MUL]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A^N^N`; `x':A^N^N`; `k:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
          ==> ring_sub r ((ring_matrix_mul r x x:A^N^N)$a$b)
                         ((ring_matrix_mul r x' x':A^N^N)$a$b) IN
              ideal_pow r j k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_CONGRUENT THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. 1 <= a /\ a <= dimindex(:N) /\ 1 <= b /\ b <= dimindex(:N)
          ==> ring_sub r
               ((ring_matrix_mul r x (ring_matrix_mul r x x):A^N^N)$a$b)
               ((ring_matrix_mul r x' (ring_matrix_mul r x' x'):A^N^N)$a$b)
              IN ideal_pow r j k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_CONGRUENT THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_MATRIX_MUL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_SCALAR;
               RING_MATRIX_MUL; LAMBDA_BETA] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB_ADD THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MUL; entry] THEN
  CONJ_TAC THEN MATCH_MP_TAC scal THEN ASM_SIMP_TAC[entry]);;

(* ------------------------------------------------------------------------- *)
(* The square and the cube on 1 + c M_N:                                     *)
(* (1 + c X)^2 = 1 + 2c (X + e X^2) when c = 2e, and (1 + c X)^3 =           *)
(* 1 + 3c (X + c X^2 + e X^3) when c^2 = 3e (any commutative ring). Over a   *)
(* ring that is complete for an ideal j: every 1 + 2c Y is the square of     *)
(* some 1 + c X when e is in j, and every 1 + 3c Y the cube of some 1 + c X  *)
(* when c and e are in j; over a domain where 2c (3c) is not zero, X is      *)
(* determined by the square (the cube) of 1 + c X.                           *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MUL_RSCALAR = prove
 (`!r (u:A^N^N) (v:A^N^N) d.
        d IN ring_carrier r /\ ring_matrix r u /\ ring_matrix r v
        ==> ring_matrix_mul r u
              (ring_matrix_mul r (ring_matrix_scalar r d) v) =
            ring_matrix_mul r (ring_matrix_scalar r d)
                              (ring_matrix_mul r u v)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Groups: second and third powers; powers of a conjugate.                   *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_GROUP_POW_2_3 = prove
 (`!G (x:A).
        group_pow G x 2 = group_mul G x (group_mul G x (group_id G)) /\
        group_pow G x 3 =
        group_mul G x (group_mul G x (group_mul G x (group_id G)))`,
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; group_pow]);;

let CBDROOT_GL_POW_2_3 = prove
 (`!r (g:A^N^N).
        ring_matrix r g
        ==> group_pow (general_linear_group r) g 2 = ring_matrix_mul r g g /\
            group_pow (general_linear_group r) g 3 =
            ring_matrix_mul r g (ring_matrix_mul r g g)`,
  SIMP_TAC[CBDROOT_GROUP_POW_2_3; GENERAL_LINEAR_GROUP;
           RING_MATRIX_MUL_RID]);;

let CBDROOT_GROUP_POW_CONJ = prove
 (`!G (x:A) g n.
        x IN group_carrier G /\ g IN group_carrier G
        ==> group_pow G (group_mul G (group_inv G x) (group_mul G g x)) n =
            group_mul G (group_inv G x) (group_mul G (group_pow G g n) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `group_inv G (x:A)`; `g:A`; `n:num`]
    GROUP_POW_CONJUGATION) THEN
  ASM_SIMP_TAC[group_conjugation; GROUP_INV; GROUP_INV_INV]);;

let CBDROOT_CONTINUOUS_MAP_GROUP_POW = prove
 (`!G (top:A topology) n.
        topological_group G top
        ==> continuous_map (top,top) (\x. group_pow G x n)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_MESON_TAC[topological_group; GROUP_ID];
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices over a commutative ring: sums, scalar matrices, and the    *)
(* trace, the determinant and the Cayley-Hamilton reduction of the square    *)
(* and of the cube.                                                          *)
(* ------------------------------------------------------------------------- *)

let cbdroot_mat2_tac th =
  REPEAT(W(fun (asl,w) ->
    let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
    MP_TAC(PART_MATCH (lhand o rand) th t) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
                    DISCH_THEN SUBST1_TAC]));;

let CBDROOT_RING_MATRIX_ADD_MAT2 = prove
 (`!r a b c d a' b' c' d':A.
        ring_matrix_add r (ring_mat2 a b c d) (ring_mat2 a' b' c' d') =
        ring_mat2 (ring_add r a a') (ring_add r b b')
                  (ring_add r c c') (ring_add r d d')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MAT2_COMPONENT; DIMINDEX_2;
           ARITH]);;

let CBDROOT_SQUARE_TRACE_DET = prove
 (`!r (g:A^2^2).
        ring_matrix r g
        ==> ring_matrix_trace r (ring_matrix_mul r g g) =
            ring_sub r (ring_mul r (ring_matrix_trace r g)
                                   (ring_matrix_trace r g))
                       (ring_mul r (ring_of_num r 2) (ring_matrix_det r g)) /\
            ring_matrix_det r (ring_matrix_mul r g g) =
            ring_mul r (ring_matrix_det r g) (ring_matrix_det r g) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> ring_mul r (ring_matrix_trace r g) (g$i$j) =
                       ring_add r ((ring_matrix_mul r g g)$i$j)
                                  (if i = j then ring_matrix_det r g
                                   else ring_0 r))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  SUBST1_TAC(ISPEC `g:A^2^2` RING_MAT2_EXPAND) THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  cbdroot_mat2_tac RING_MATRIX_DET_MAT2 THEN
  cbdroot_mat2_tac RING_MATRIX_TRACE_MAT2 THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let CBDROOT_CUBE_TRACE_DET = prove
 (`!r (g:A^2^2).
        ring_matrix r g
        ==> ring_matrix_trace r
              (ring_matrix_mul r g (ring_matrix_mul r g g)) =
            ring_sub r
             (ring_mul r (ring_matrix_trace r g)
                (ring_mul r (ring_matrix_trace r g) (ring_matrix_trace r g)))
             (ring_mul r (ring_of_num r 3)
                (ring_mul r (ring_matrix_trace r g) (ring_matrix_det r g))) /\
            ring_matrix_det r (ring_matrix_mul r g (ring_matrix_mul r g g)) =
            ring_mul r (ring_matrix_det r g)
               (ring_mul r (ring_matrix_det r g) (ring_matrix_det r g)) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> ring_mul r
                        (ring_sub r (ring_mul r (ring_matrix_trace r g)
                                                (ring_matrix_trace r g))
                                    (ring_matrix_det r g))
                        (g$i$j) =
                       ring_add r
                        ((ring_matrix_mul r g (ring_matrix_mul r g g))$i$j)
                        (if i = j
                         then ring_mul r (ring_matrix_trace r g)
                                         (ring_matrix_det r g)
                         else ring_0 r))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  SUBST1_TAC(ISPEC `g:A^2^2` RING_MAT2_EXPAND) THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  cbdroot_mat2_tac RING_MATRIX_DET_MAT2 THEN
  cbdroot_mat2_tac RING_MATRIX_TRACE_MAT2 THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let CBDROOT_POW_TRACE_DET = prove
 (`!r (g:A^2^2) n.
        ring_matrix r g /\ (n = 2 \/ n = 3)
        ==> ring_matrix_trace r (group_pow (general_linear_group r) g n) =
            (if n = 2
             then ring_sub r (ring_mul r (ring_matrix_trace r g)
                                         (ring_matrix_trace r g))
                    (ring_mul r (ring_of_num r 2) (ring_matrix_det r g))
             else ring_sub r
                   (ring_mul r (ring_matrix_trace r g)
                     (ring_mul r (ring_matrix_trace r g)
                                 (ring_matrix_trace r g)))
                   (ring_mul r (ring_of_num r 3)
                     (ring_mul r (ring_matrix_trace r g)
                                 (ring_matrix_det r g)))) /\
            ring_matrix_det r (group_pow (general_linear_group r) g n) =
            (if n = 2
             then ring_mul r (ring_matrix_det r g) (ring_matrix_det r g)
             else ring_mul r (ring_matrix_det r g)
                   (ring_mul r (ring_matrix_det r g) (ring_matrix_det r g))) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> ring_mul r
                        (if n = 2 then ring_matrix_trace r g
                         else ring_sub r
                               (ring_mul r (ring_matrix_trace r g)
                                           (ring_matrix_trace r g))
                               (ring_matrix_det r g))
                        (g$i$j) =
                       ring_add r
                        ((group_pow (general_linear_group r) g n)$i$j)
                        (if i = j
                         then (if n = 2 then ring_matrix_det r g
                               else ring_mul r (ring_matrix_trace r g)
                                               (ring_matrix_det r g))
                         else ring_0 r))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN SUBST1_TAC)) THEN
  ASM_SIMP_TAC[CBDROOT_GL_POW_2_3] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THENL
   [MATCH_MP_TAC CBDROOT_SQUARE_TRACE_DET THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDROOT_CUBE_TRACE_DET THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Nonarchimedean estimates: f(E) <= b for a polynomial expression E each    *)
(* of whose monomials has a factor bounded by b and integral cofactors.      *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_NA_ADD = prove
 (`!(k:A ring) f x y b.
        field k /\ nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ f x <= b /\ f y <= b
        ==> f(ring_add k x y) <= b`,
  MESON_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND]);;

let CBDROOT_NA_SUB = prove
 (`!(k:A ring) f x y b.
        field k /\ nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ f x <= b /\ f y <= b
        ==> f(ring_sub k x y) <= b`,
  MESON_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND]);;

let CBDROOT_NA_NEG = prove
 (`!(k:A ring) f x b.
        field k /\ nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ f x <= b
        ==> f(ring_neg k x) <= b`,
  MESON_TAC[ABSOLUTE_VALUE_NEG; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let CBDROOT_NA_LMUL = prove
 (`!(k:A ring) f x y b.
        field k /\ nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ f x <= &1 /\ f y <= b
        ==> f(ring_mul k x y) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_MESON_TAC[ABSOLUTE_VALUE_POS]);;

let CBDROOT_NA_RMUL = prove
 (`!(k:A ring) f x y b.
        field k /\ nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ f x <= b /\ f y <= &1
        ==> f(ring_mul k x y) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_MESON_TAC[ABSOLUTE_VALUE_POS]);;

(* The goal f(E) <= b is reduced along the sums and products of E to the     *)
(* assumptions (bounds of atoms: f x <= b, f x <= &1, !n. f(ring_of_num k n) *)
(* <= &1); the assumptions must contain field k, nonarchimedean_absolute_    *)
(* value k f and the carrier memberships of the atoms. It fails if it        *)
(* cannot finish.                                                            *)

let cbdroot_na_tac =
  let acc = FIRST_ASSUM ACCEPT_TAC
  and car = RING_CARRIER_TAC THEN NO_TAC in
  let rec tac g =
   (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
    (MATCH_MP_TAC CBDROOT_NA_ADD THEN REPEAT CONJ_TAC THENL
      [acc; acc; car; car; tac; tac]) ORELSE
    (MATCH_MP_TAC CBDROOT_NA_SUB THEN REPEAT CONJ_TAC THENL
      [acc; acc; car; car; tac; tac]) ORELSE
    (MATCH_MP_TAC CBDROOT_NA_NEG THEN REPEAT CONJ_TAC THENL
      [acc; acc; car; tac]) ORELSE
    (MATCH_MP_TAC CBDROOT_NA_LMUL THEN REPEAT CONJ_TAC THENL
      [acc; acc; car; car; tac; tac]) ORELSE
    (MATCH_MP_TAC CBDROOT_NA_RMUL THEN REPEAT CONJ_TAC THENL
      [acc; acc; car; car; tac; tac])) g in
  tac;;

(* f(x + y) = f x for the goal, when f y < f x: leaves f y < f x.            *)

let cbdroot_strict_tac =
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC THEN NO_TAC;
    RING_CARRIER_TAC THEN NO_TAC;
    ALL_TAC];;

(* Every f(x * y) in the goal becomes f x * f y; the carrier conditions by   *)
(* RING_CARRIER_TAC (the simplifier gives up on deep carrier conditions).    *)

let cbdroot_abs_mul_tac =
  REPEAT(W(fun (asl,w) ->
    let t = find_term
     (can (PART_MATCH (lhand o rand) ABSOLUTE_VALUE_MUL)) w in
    MP_TAC(PART_MATCH (lhand o rand) ABSOLUTE_VALUE_MUL t) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (RING_CARRIER_TAC THEN NO_TAC));
      DISCH_THEN SUBST1_TAC]));;

let CBDROOT_ABS_DIV_LE = prove
 (`!(k:A ring) f x c ci b.
        field k /\ absolute_value k f /\
        x IN ring_carrier k /\ c IN ring_carrier k /\
        ci IN ring_carrier k /\ ring_mul k c ci = ring_1 k /\
        f x <= f c * b
        ==> f(ring_mul k x ci) <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->real) c * f(ci:A) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `c:A`; `ci:A`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (f:A->real) ci` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((f:A->real) c * b) * f(ci:A)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((f:A->real) c * b) * f(ci:A) = b * (f c * f ci)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RID; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Continuity for the topology of an absolute value.                         *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_CONTINUOUS_RING_CONST = prove
 (`!(k:A ring) (top:A topology) (top':B topology) c.
        topological_ring k top /\ c IN ring_carrier k
        ==> continuous_map (top',top) (\x. c)`,
  REWRITE_TAC[topological_ring] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST]);;

(* continuous_map (top',top) (\x. E[x]) for a ring expression E in maps      *)
(* whose continuity is among the assumptions; the assumptions must contain   *)
(* topological_ring k top.                                                   *)

let (cbdroot_cont_tac:tactic) =
  fun (asl,w) ->
    let tr = snd(find (fun (_,th) ->
               can (term_match [] `topological_ring (k:A ring) top`)
                   (concl th)) asl) in
    let kt = lhand(concl tr) in
    let acc = ACCEPT_TAC tr in
    let rec tac g =
     (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
      (MATCH_MP_TAC CBDROOT_CONTINUOUS_RING_CONST THEN EXISTS_TAC kt THEN
       CONJ_TAC THENL [acc; RING_CARRIER_TAC THEN NO_TAC]) ORELSE
      (MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN REPEAT CONJ_TAC THENL
        [acc; tac; tac]) ORELSE
      (MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN REPEAT CONJ_TAC THENL
        [acc; tac; tac]) ORELSE
      (MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN REPEAT CONJ_TAC THENL
        [acc; tac; tac]) ORELSE
      (MATCH_MP_TAC CONTINUOUS_MAP_RING_NEG THEN REPEAT CONJ_TAC THENL
        [acc; tac])) g in
    tac (asl,w);;

let CBDROOT_CONTINUOUS_RING_INV = prove
 (`!(k:A ring) f (top':B topology) u.
        field k /\ absolute_value k f /\
        continuous_map (top',mtopology(absolute_value_metric k f)) u /\
        (!x. x IN topspace top' ==> ~(u x = ring_0 k))
        ==> continuous_map (top',mtopology(absolute_value_metric k f))
                           (\x. ring_inv k (u x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN topspace top' ==> (u:B->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `continuous_map (top',mtopology(absolute_value_metric k f))
                     (u:B->A)` THEN
    REWRITE_TAC[continuous_map; TOPSPACE_MTOPOLOGY] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:B. ring_inv k ((u:B->A) x)) = ring_inv k o u`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `subtopology (mtopology(absolute_value_metric k (f:A->real)))
                (ring_carrier k DELETE ring_0 k)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_ABSOLUTE_VALUE_INV;
               CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN ASM_SIMP_TAC[]);;

let CBDROOT_CONTINUOUS_LIPSCHITZ = prove
 (`!(k:A ring) f (top:B topology) (ph:B->A) (p1:B->A) (p2:B->A) c.
        field k /\ absolute_value k f /\ &0 < c /\
        continuous_map (top,mtopology(absolute_value_metric k f)) p1 /\
        continuous_map (top,mtopology(absolute_value_metric k f)) p2 /\
        (!x. x IN topspace top ==> ph x IN ring_carrier k) /\
        (!x x'. x IN topspace top /\ x' IN topspace top
                ==> c * f(ring_sub k (ph x) (ph x')) <=
                    max (f(ring_sub k (p1 x) (p1 x')))
                        (f(ring_sub k (p2 x) (p2 x'))))
        ==> continuous_map (top,mtopology(absolute_value_metric k f)) ph`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_TO_METRIC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "p1")
     (CONJUNCTS_THEN2 (LABEL_TAC "p2")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lip"))))))) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < c * e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  REMOVE_THEN "p1" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c * e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:B->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "p2" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c * e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u1 INTER u2:B->bool` THEN
  ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:B) IN topspace top` ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "lip" (MP_TAC o SPECL [`x:B`; `y:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(p1:B->A) y IN mball (absolute_value_metric k f) (p1 x,c * e) /\
    (p2:B->A) y IN mball (absolute_value_metric k f) (p2 x,c * e)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_MBALL] THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `c * f(ring_sub k ((ph:B->A) x) (ph y)) < c * e` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LT_LMUL_EQ]]);;

let CBDROOT_CONTINUOUS_GL2 = prove
 (`!(k:A ring) f.
        field k /\ absolute_value k f
        ==> (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> continuous_map
                        (general_linear_topology k
                          (mtopology(absolute_value_metric k f)),
                         mtopology(absolute_value_metric k f))
                        (\g:A^2^2. g$i$j)) /\
            continuous_map
             (general_linear_topology k
               (mtopology(absolute_value_metric k f)),
              mtopology(absolute_value_metric k f))
             (\g:A^2^2. ring_matrix_trace k g) /\
            continuous_map
             (general_linear_topology k
               (mtopology(absolute_value_metric k f)),
              mtopology(absolute_value_metric k f))
             (\g:A^2^2. ring_matrix_det k g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `top = mtopology(absolute_value_metric k (f:A->real))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `topspace top = ring_carrier(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `top:A topology`; `i:num`; `j:num`]
     (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
   [EXISTS_TAC `\g:A^2^2. ring_add k (g$1$1) (g$2$2)`;
    EXISTS_TAC
     `\g:A^2^2. ring_sub k (ring_mul k (g$1$1) (g$2$2))
                           (ring_mul k (g$1$2) (g$2$1))`] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
                 IN_ELIM_THM] THEN
     SIMP_TAC[RING_MATRIX_TRACE_DET_2];
     cbdroot_cont_tac]));;

let CBDROOT_CONTINUOUS_INTO_GL_FIELD = prove
 (`!(k:A ring) f (top':B topology) (h:B->A^N^N).
        field k /\ absolute_value k f /\
        (!x. x IN topspace top'
             ==> h x IN group_carrier(general_linear_group k)) /\
        (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
               ==> continuous_map
                    (top',mtopology(absolute_value_metric k f))
                    (\x. (h x)$i$j))
        ==> continuous_map
             (top',general_linear_topology k
                     (mtopology(absolute_value_metric k f))) h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `mtopology(absolute_value_metric k (f:A->real))`]
    (INST_TYPE [`:N`,`:N`] GENERAL_LINEAR_TOPOLOGY_FIELD)) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_ABSOLUTE_VALUE_INV] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_INTO_SUBBASE_TOPOLOGY] THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `v:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:B. ((h:B->A^N^N) x)$i$j`; `top':B topology`;
    `mtopology(absolute_value_metric k (f:A->real))`; `v:A->bool`]
   OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A local field with an absolute value: what the definition gives.          *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE = prove
 (`!(k:A ring) f.
        local_field_absolute_value k f
        ==> field k /\ local_field k /\
            nonarchimedean_absolute_value k f /\ absolute_value k f /\
            f(ring_1 k) <= &1 /\
            (!n. f(ring_of_num k n) <= &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_field_absolute_value] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL; REAL_LE_REFL;
               NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM]);;

let CBDROOT_LOCAL_INTEGERS_CARRIER = prove
 (`!(k:A ring) f.
        local_field_absolute_value k f
        ==> (!x. x IN ring_carrier(local_integers k) <=>
                 x IN ring_carrier k /\ f x <= &1) /\
            (!x. x IN local_maximal_ideal k <=>
                 x IN ring_carrier k /\ f x < &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_field_absolute_value] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `local_maximal_ideal k = {x:A | x IN ring_carrier k /\ f x < &1}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `{x:A | x IN ring_carrier k /\ (f:A->real) x < &1}`]
     MAXIMAL_IDEAL_LOCAL_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[LOCAL_INTEGERS_SUBRING_GENERATED] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let CBDROOT_LOCAL_INTEGERS = prove
 (`!(k:A ring) f.
        local_field_absolute_value k f
        ==> ring_ideal (local_integers k) (local_maximal_ideal k) /\
            adically_complete (local_integers k) (local_maximal_ideal k) /\
            (!x. x IN local_maximal_ideal k
                 ==> x IN ring_carrier(local_integers k)) /\
            (!x:A^2^2. ring_matrix (local_integers k) x
                       ==> ring_matrix k x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[ring_matrix; MATCH_MP CBDROOT_LOCAL_INTEGERS_CARRIER th]) THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE_LOCAL_INTEGERS; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
  ASM_SIMP_TAC[MAXIMAL_IDEAL_LOCAL_MAXIMAL_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The tube gl2_unipotent_tube (k,f) e: membership, invariance, open and     *)
(* closed.                                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_IN_TUBE = prove
 (`!(k:A ring) f e (g:A^2^2).
        g IN gl2_unipotent_tube (k,f) e <=>
        g IN group_carrier(general_linear_group k) /\
        f(ring_sub k (ring_matrix_trace k g) (ring_of_num k 2)) <= e /\
        f(ring_add k (ring_sub k (ring_1 k) (ring_matrix_trace k g))
                     (ring_matrix_det k g)) <= e pow 2`,
  REWRITE_TAC[gl2_unipotent_tube; IN_ELIM_THM]);;

let GL2_UNIPOTENT_TUBE_INVARIANT = prove
 (`!(rl:B ring) (fl:B->real) (e:real).
        local_field_absolute_value rl fl
        ==> (!g x. g IN gl2_unipotent_tube (rl,fl) e /\
                   x IN group_carrier(general_linear_group rl:(B^2^2)group)
                   ==> group_mul (general_linear_group rl:(B^2^2)group)
                         (group_inv (general_linear_group rl:(B^2^2)group) x)
                         (group_mul (general_linear_group rl:(B^2^2)group)
                                    g x) IN
                       gl2_unipotent_tube (rl,fl) e) /\
            (!g a. g IN gl2_unipotent_tube (rl,fl) e /\
                   ring_automorphism rl a /\
                   (!x. x IN ring_carrier rl ==> fl(a x) = fl x)
                   ==> ring_matrix_map a g IN gl2_unipotent_tube (rl,fl) e) /\
            (!e'. e <= e'
                  ==> gl2_unipotent_tube (rl,fl) e SUBSET
                      gl2_unipotent_tube (rl,fl) e') /\
            (&0 <= e
             ==> group_id (general_linear_group rl:(B^2^2)group) IN
                 gl2_unipotent_tube (rl,fl) e)`,
  let lemma1 = RING_RULE
   `ring_sub r (ring_add r (ring_1 r) (ring_1 r)) (ring_of_num r 2):A =
    ring_0 r`
  and lemma2 = RING_RULE
   `ring_add r (ring_sub r (ring_1 r) (ring_add r (ring_1 r) (ring_1 r)))
               (ring_sub r (ring_mul r (ring_1 r) (ring_1 r))
                           (ring_mul r (ring_0 r) (ring_0 r))):A =
    ring_0 r` in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  REWRITE_TAC[SUBSET; CBDROOT_IN_TUBE] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:B^2^2`; `x:B^2^2`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `ring_matrix_trace rl
       (group_mul (general_linear_group rl)
         (group_inv (general_linear_group rl) (x:B^2^2))
         (group_mul (general_linear_group rl) g x)) =
      ring_matrix_trace rl g /\
      ring_matrix_det rl
       (group_mul (general_linear_group rl)
         (group_inv (general_linear_group rl) (x:B^2^2))
         (group_mul (general_linear_group rl) g x)) =
      ring_matrix_det rl g`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`; `x:B^2^2`]
      GROUP_INV) THEN
    MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`; `x:B^2^2`]
      GROUP_INV_INV) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `z:B^2^2 = group_inv (general_linear_group rl) x` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(g:B^2^2) IN group_carrier(general_linear_group rl)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE];
    MAP_EVERY X_GEN_TAC [`g:B^2^2`; `a:B->B`] THEN
    REWRITE_TAC[ring_automorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `ring_matrix rl (g:B^2^2)` ASSUME_TAC THENL
     [UNDISCH_TAC `(g:B^2^2) IN group_carrier(general_linear_group rl)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `a:B->B`]
       (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `a:B->B`; `g:B^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `a:B->B`; `g:B^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ABBREV_TAC `t = ring_matrix_trace rl (g:B^2^2)` THEN
    ABBREV_TAC `d = ring_matrix_det rl (g:B^2^2)` THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier rl /\ (d:B) IN ring_carrier rl`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["t"; "d"] THEN
      REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub rl ((a:B->B) t) (ring_of_num rl 2) =
      a(ring_sub rl t (ring_of_num rl 2)) /\
      ring_add rl (ring_sub rl (ring_1 rl) (a t)) (a d) =
      a(ring_add rl (ring_sub rl (ring_1 rl) t) d)`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_ADD th;
                     MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                     MATCH_MP RING_HOMOMORPHISM_1 th;
                     RING_SUB; RING_ADD; RING_OF_NUM; RING_1]);
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_OF_NUM; RING_1]];
    X_GEN_TAC `e':real` THEN DISCH_TAC THEN X_GEN_TAC `g:B^2^2` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= e` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`;
        `ring_sub rl (ring_matrix_trace rl (g:B^2^2)) (ring_of_num rl 2)`]
       ABSOLUTE_VALUE_POS) THEN
      ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_MATRIX_TRACE_IN_CARRIER] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `e pow 2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    REWRITE_TAC[GROUP_ID; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0;
             RING_1] THEN
    REWRITE_TAC[lemma1; lemma2] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_POW_LE]]);;

let GL2_UNIPOTENT_TUBE_CLOPEN = prove
 (`!(rl:B ring) (fl:B->real) (e:real).
        local_field_absolute_value rl fl /\ &0 < e
        ==> open_in
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
             (gl2_unipotent_tube (rl,fl) e) /\
            closed_in
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
             (gl2_unipotent_tube (rl,fl) e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] CBDROOT_CONTINUOUS_GL2) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `top = mtopology(absolute_value_metric rl (fl:B->real))` THEN
  DISCH_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `continuous_map (general_linear_topology rl top,top)
      (\g:B^2^2. ring_sub rl (ring_matrix_trace rl g) (ring_of_num rl 2)) /\
    continuous_map (general_linear_topology rl top,top)
      (\g:B^2^2. ring_add rl (ring_sub rl (ring_1 rl)
                                (ring_matrix_trace rl g))
                             (ring_matrix_det rl g))`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN cbdroot_cont_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   `gl2_unipotent_tube (rl,fl) e =
    {g:B^2^2 | g IN topspace(general_linear_topology rl top) /\
               ring_sub rl (ring_matrix_trace rl g) (ring_of_num rl 2) IN
               mcball (absolute_value_metric rl fl) (ring_0 rl,e)} INTER
    {g:B^2^2 | g IN topspace(general_linear_topology rl top) /\
               ring_add rl (ring_sub rl (ring_1 rl)
                              (ring_matrix_trace rl g))
                           (ring_matrix_det rl g) IN
               mcball (absolute_value_metric rl fl) (ring_0 rl,e pow 2)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; CBDROOT_IN_TUBE;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_MCBALL] THEN
    X_GEN_TAC `g:B^2^2` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_0; RING_SUB; RING_ADD;
                 RING_OF_NUM; RING_1; RING_MATRIX_DET;
                 RING_MATRIX_TRACE_IN_CARRIER; RING_SUB_LZERO;
                 ABSOLUTE_VALUE_NEG] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in top (mcball (absolute_value_metric rl fl) (ring_0 rl:B,e)) /\
    open_in top
      (mcball (absolute_value_metric rl fl) (ring_0 rl:B,e pow 2)) /\
    closed_in top (mcball (absolute_value_metric rl fl) (ring_0 rl:B,e)) /\
    closed_in top
      (mcball (absolute_value_metric rl fl) (ring_0 rl:B,e pow 2))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "top" THEN REWRITE_TAC[CLOSED_IN_MCBALL] THEN CONJ_TAC THEN
    MATCH_MP_TAC OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CLOSED_IN_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tube of radius r < |n|^2: what membership gives.                      *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_TUBE_SETUP = prove
 (`!(k:A ring) f n r (g:A^2^2).
        local_field_absolute_value k f /\
        r < f(ring_of_num k n) pow 2 /\
        g IN gl2_unipotent_tube (k,f) r
        ==> &0 <= r /\ r < &1 /\ &0 < f(ring_of_num k n) /\
            r < f(ring_of_num k n) /\ ~(ring_of_num k n = ring_0 k) /\
            g IN group_carrier(general_linear_group k) /\ ring_matrix k g /\
            ring_matrix_trace k g IN ring_carrier k /\
            ring_matrix_det k g IN ring_carrier k /\
            f(ring_sub k (ring_matrix_trace k g) (ring_of_num k 2)) <= r /\
            f(ring_sub k (ring_matrix_det k g) (ring_1 k)) <= r /\
            f(ring_sub k (ring_matrix_trace k g) (ring_of_num k 2)) <= &1 /\
            f(ring_sub k (ring_matrix_det k g) (ring_1 k)) <= &1 /\
            f(ring_matrix_trace k g) <= &1 /\ f(ring_matrix_det k g) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDROOT_IN_TUBE] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ABBREV_TAC `t = ring_matrix_trace k (g:A^2^2)` THEN
  ABBREV_TAC `d = ring_matrix_det k (g:A^2^2)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "d"] THEN
    REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `f:A->real`; `ring_sub k t (ring_of_num k 2):A`]
     ABSOLUTE_VALUE_POS) THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (f:A->real) (ring_of_num k n)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k n:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `r < (f:A->real) (ring_of_num k n) pow 2` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) (ring_of_num k n) <= &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `l = (f:A->real) (ring_of_num k n)` THEN
  SUBGOAL_THEN `&0 < l` ASSUME_TAC THENL
   [ASM_CASES_TAC `l = &0` THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    UNDISCH_TAC `r < l pow 2` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l pow 2 <= l` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `r < l /\ r < &1 /\ r <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r pow 2 <= r` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) (ring_sub k d (ring_1 k)) <= r` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k d (ring_1 k):A =
      ring_add k (ring_sub k t (ring_of_num k 2))
                 (ring_add k (ring_sub k (ring_1 k) t) d)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub k d (ring_1 k):A =
        ring_add k (ring_sub k t (ring_of_num k 2))
                   (ring_add k (ring_sub k (ring_1 k) t) d)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_OF_NUM; RING_1] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix k (g:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `t:A = ring_add k (ring_sub k t (ring_of_num k 2)) (ring_of_num k 2)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `t:A = ring_add k (ring_sub k t (ring_of_num k 2))
                         (ring_of_num k 2)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `d:A = ring_add k (ring_sub k d (ring_1 k)) (ring_1 k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `d:A = ring_add k (ring_sub k d (ring_1 k)) (ring_1 k)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The power map on the tube, in terms of trace and determinant: the         *)
(* estimates behind injectivity and behind the continuity of the root.       *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_POWER_LIPSCHITZ = prove
 (`!(k:A ring) f n r (g:A^2^2) (g':A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        r < f(ring_of_num k n) pow 2 /\
        g IN gl2_unipotent_tube (k,f) r /\
        g' IN gl2_unipotent_tube (k,f) r
        ==> f(ring_of_num k n) *
            f(ring_sub k (ring_matrix_det k g) (ring_matrix_det k g')) =
            f(ring_sub k
               (ring_matrix_det k (group_pow (general_linear_group k) g n))
               (ring_matrix_det k
                 (group_pow (general_linear_group k) g' n))) /\
            f(ring_of_num k n) pow 2 *
            f(ring_sub k (ring_matrix_trace k g) (ring_matrix_trace k g')) <=
            max (f(ring_sub k
                    (ring_matrix_trace k
                      (group_pow (general_linear_group k) g n))
                    (ring_matrix_trace k
                      (group_pow (general_linear_group k) g' n))))
                (f(ring_sub k
                    (ring_matrix_det k
                      (group_pow (general_linear_group k) g n))
                    (ring_matrix_det k
                      (group_pow (general_linear_group k) g' n))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "n")
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `r:real`; `g:A^2^2`]
    CBDROOT_TUBE_SETUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `r:real`; `g':A^2^2`]
    CBDROOT_TUBE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A^2^2`; `n:num`] CBDROOT_POW_TRACE_DET) THEN
  MP_TAC(ISPECL [`k:A ring`; `g':A^2^2`; `n:num`] CBDROOT_POW_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o CONJUNCT1)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o CONJUNCT1)) THEN
  ABBREV_TAC `t = ring_matrix_trace k (g:A^2^2)` THEN
  ABBREV_TAC `d = ring_matrix_det k (g:A^2^2)` THEN
  ABBREV_TAC `t' = ring_matrix_trace k (g':A^2^2)` THEN
  ABBREV_TAC `d' = ring_matrix_det k (g':A^2^2)` THEN
  REMOVE_THEN "n" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THENL
   [(* ---- n = 2 ---- *)
    SUBGOAL_THEN
     `(f:A->real) (ring_add k d d') = f(ring_of_num k 2)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_add k d d':A =
        ring_add k (ring_of_num k 2)
         (ring_add k (ring_sub k d (ring_1 k)) (ring_sub k d' (ring_1 k)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_add k d d':A =
          ring_add k (ring_of_num k 2)
           (ring_add k (ring_sub k d (ring_1 k))
                       (ring_sub k d' (ring_1 k)))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      cbdroot_strict_tac THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[] THEN cbdroot_na_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real) (ring_of_num k 2) * f(ring_sub k d d') =
      f(ring_sub k (ring_mul k d d) (ring_mul k d' d'))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k (ring_mul k d d) (ring_mul k d' d'):A =
        ring_mul k (ring_sub k d d') (ring_add k d d')`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub k (ring_mul k d d) (ring_mul k d' d'):A =
          ring_mul k (ring_sub k d d') (ring_add k d d')`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_ADD] THEN
      MATCH_ACCEPT_TAC REAL_MUL_SYM;
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real) (ring_add k t t') =
      f(ring_of_num k 2) * f(ring_of_num k 2)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_add k t t':A =
        ring_add k (ring_mul k (ring_of_num k 2) (ring_of_num k 2))
         (ring_add k (ring_sub k t (ring_of_num k 2))
                     (ring_sub k t' (ring_of_num k 2)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_add k t t':A =
          ring_add k (ring_mul k (ring_of_num k 2) (ring_of_num k 2))
           (ring_add k (ring_sub k t (ring_of_num k 2))
                       (ring_sub k t' (ring_of_num k 2)))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(f:A->real) (ring_mul k (ring_of_num k 2) (ring_of_num k 2))` THEN
      CONJ_TAC THENL
       [ALL_TAC; ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_OF_NUM]] THEN
      cbdroot_strict_tac THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_OF_NUM] THEN
      REWRITE_TAC[GSYM REAL_POW_2] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[] THEN cbdroot_na_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real) (ring_of_num k 2) pow 2 * f(ring_sub k t t') =
      f(ring_add k
         (ring_sub k
           (ring_sub k (ring_mul k t t) (ring_mul k (ring_of_num k 2) d))
           (ring_sub k (ring_mul k t' t')
                       (ring_mul k (ring_of_num k 2) d')))
         (ring_mul k (ring_of_num k 2) (ring_sub k d d')))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_add k
         (ring_sub k
           (ring_sub k (ring_mul k t t) (ring_mul k (ring_of_num k 2) d))
           (ring_sub k (ring_mul k t' t')
                       (ring_mul k (ring_of_num k 2) d')))
         (ring_mul k (ring_of_num k 2) (ring_sub k d d')):A =
        ring_mul k (ring_sub k t t') (ring_add k t t')`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_add k
           (ring_sub k
             (ring_sub k (ring_mul k t t) (ring_mul k (ring_of_num k 2) d))
             (ring_sub k (ring_mul k t' t')
                         (ring_mul k (ring_of_num k 2) d')))
           (ring_mul k (ring_of_num k 2) (ring_sub k d d')):A =
          ring_mul k (ring_sub k t t') (ring_add k t t')`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_ADD] THEN
      REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `max ((f:A->real)
            (ring_sub k
              (ring_sub k (ring_mul k t t) (ring_mul k (ring_of_num k 2) d))
              (ring_sub k (ring_mul k t' t')
                          (ring_mul k (ring_of_num k 2) d'))))
          (f(ring_mul k (ring_of_num k 2) (ring_sub k d d')))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_OF_NUM];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_OF_NUM] THEN
      REAL_ARITH_TAC];
    (* ---- n = 3 ---- *)
    SUBGOAL_THEN
     `(f:A->real)
       (ring_add k (ring_mul k d d)
                   (ring_add k (ring_mul k d d') (ring_mul k d' d'))) =
      f(ring_of_num k 3)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_add k (ring_mul k d d)
                   (ring_add k (ring_mul k d d') (ring_mul k d' d')):A =
        ring_add k (ring_of_num k 3)
         (ring_add k
           (ring_mul k (ring_of_num k 3)
             (ring_add k (ring_sub k d (ring_1 k))
                         (ring_sub k d' (ring_1 k))))
           (ring_add k
             (ring_mul k (ring_sub k d (ring_1 k)) (ring_sub k d (ring_1 k)))
             (ring_add k
               (ring_mul k (ring_sub k d (ring_1 k))
                           (ring_sub k d' (ring_1 k)))
               (ring_mul k (ring_sub k d' (ring_1 k))
                           (ring_sub k d' (ring_1 k))))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_add k (ring_mul k d d)
                     (ring_add k (ring_mul k d d') (ring_mul k d' d')):A =
          ring_add k (ring_of_num k 3)
           (ring_add k
             (ring_mul k (ring_of_num k 3)
               (ring_add k (ring_sub k d (ring_1 k))
                           (ring_sub k d' (ring_1 k))))
             (ring_add k
               (ring_mul k (ring_sub k d (ring_1 k))
                           (ring_sub k d (ring_1 k)))
               (ring_add k
                 (ring_mul k (ring_sub k d (ring_1 k))
                             (ring_sub k d' (ring_1 k)))
                 (ring_mul k (ring_sub k d' (ring_1 k))
                             (ring_sub k d' (ring_1 k))))))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      cbdroot_strict_tac THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[] THEN cbdroot_na_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real) (ring_of_num k 3) * f(ring_sub k d d') =
      f(ring_sub k (ring_mul k d (ring_mul k d d))
                   (ring_mul k d' (ring_mul k d' d')))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k (ring_mul k d (ring_mul k d d))
                   (ring_mul k d' (ring_mul k d' d')):A =
        ring_mul k (ring_sub k d d')
         (ring_add k (ring_mul k d d)
                     (ring_add k (ring_mul k d d') (ring_mul k d' d')))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub k (ring_mul k d (ring_mul k d d))
                     (ring_mul k d' (ring_mul k d' d')):A =
          ring_mul k (ring_sub k d d')
           (ring_add k (ring_mul k d d)
                       (ring_add k (ring_mul k d d')
                                   (ring_mul k d' d')))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      cbdroot_abs_mul_tac THEN ASM_REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC REAL_MUL_SYM;
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real)
       (ring_sub k
         (ring_add k (ring_mul k t t)
                     (ring_add k (ring_mul k t t') (ring_mul k t' t')))
         (ring_mul k (ring_of_num k 3) d)) =
      f(ring_of_num k 3) * f(ring_of_num k 3)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k
         (ring_add k (ring_mul k t t)
                     (ring_add k (ring_mul k t t') (ring_mul k t' t')))
         (ring_mul k (ring_of_num k 3) d):A =
        ring_add k (ring_mul k (ring_of_num k 3) (ring_of_num k 3))
         (ring_sub k
           (ring_add k
             (ring_mul k (ring_of_num k 6)
               (ring_add k (ring_sub k t (ring_of_num k 2))
                           (ring_sub k t' (ring_of_num k 2))))
             (ring_add k
               (ring_mul k (ring_sub k t (ring_of_num k 2))
                           (ring_sub k t (ring_of_num k 2)))
               (ring_add k
                 (ring_mul k (ring_sub k t (ring_of_num k 2))
                             (ring_sub k t' (ring_of_num k 2)))
                 (ring_mul k (ring_sub k t' (ring_of_num k 2))
                             (ring_sub k t' (ring_of_num k 2))))))
           (ring_mul k (ring_of_num k 3) (ring_sub k d (ring_1 k))))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub k
           (ring_add k (ring_mul k t t)
                       (ring_add k (ring_mul k t t') (ring_mul k t' t')))
           (ring_mul k (ring_of_num k 3) d):A =
          ring_add k (ring_mul k (ring_of_num k 3) (ring_of_num k 3))
           (ring_sub k
             (ring_add k
               (ring_mul k (ring_of_num k 6)
                 (ring_add k (ring_sub k t (ring_of_num k 2))
                             (ring_sub k t' (ring_of_num k 2))))
               (ring_add k
                 (ring_mul k (ring_sub k t (ring_of_num k 2))
                             (ring_sub k t (ring_of_num k 2)))
                 (ring_add k
                   (ring_mul k (ring_sub k t (ring_of_num k 2))
                               (ring_sub k t' (ring_of_num k 2)))
                   (ring_mul k (ring_sub k t' (ring_of_num k 2))
                               (ring_sub k t' (ring_of_num k 2))))))
             (ring_mul k (ring_of_num k 3) (ring_sub k d (ring_1 k))))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(f:A->real) (ring_mul k (ring_of_num k 3) (ring_of_num k 3))` THEN
      CONJ_TAC THENL
       [ALL_TAC; ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_OF_NUM]] THEN
      cbdroot_strict_tac THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_OF_NUM] THEN
      REWRITE_TAC[GSYM REAL_POW_2] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[] THEN cbdroot_na_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real) (ring_of_num k 3) pow 2 * f(ring_sub k t t') =
      f(ring_add k
         (ring_sub k
           (ring_sub k (ring_mul k t (ring_mul k t t))
                       (ring_mul k (ring_of_num k 3) (ring_mul k t d)))
           (ring_sub k (ring_mul k t' (ring_mul k t' t'))
                       (ring_mul k (ring_of_num k 3) (ring_mul k t' d'))))
         (ring_mul k (ring_of_num k 3)
                     (ring_mul k t' (ring_sub k d d'))))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_add k
         (ring_sub k
           (ring_sub k (ring_mul k t (ring_mul k t t))
                       (ring_mul k (ring_of_num k 3) (ring_mul k t d)))
           (ring_sub k (ring_mul k t' (ring_mul k t' t'))
                       (ring_mul k (ring_of_num k 3) (ring_mul k t' d'))))
         (ring_mul k (ring_of_num k 3)
                     (ring_mul k t' (ring_sub k d d'))):A =
        ring_mul k (ring_sub k t t')
         (ring_sub k
           (ring_add k (ring_mul k t t)
                       (ring_add k (ring_mul k t t') (ring_mul k t' t')))
           (ring_mul k (ring_of_num k 3) d))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_add k
           (ring_sub k
             (ring_sub k (ring_mul k t (ring_mul k t t))
                         (ring_mul k (ring_of_num k 3) (ring_mul k t d)))
             (ring_sub k (ring_mul k t' (ring_mul k t' t'))
                         (ring_mul k (ring_of_num k 3) (ring_mul k t' d'))))
           (ring_mul k (ring_of_num k 3)
                       (ring_mul k t' (ring_sub k d d'))):A =
          ring_mul k (ring_sub k t t')
           (ring_sub k
             (ring_add k (ring_mul k t t)
                         (ring_add k (ring_mul k t t') (ring_mul k t' t')))
             (ring_mul k (ring_of_num k 3) d))`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      cbdroot_abs_mul_tac THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `max ((f:A->real)
            (ring_sub k
              (ring_sub k (ring_mul k t (ring_mul k t t))
                          (ring_mul k (ring_of_num k 3) (ring_mul k t d)))
              (ring_sub k (ring_mul k t' (ring_mul k t' t'))
                          (ring_mul k (ring_of_num k 3) (ring_mul k t' d')))))
          (f(ring_mul k (ring_of_num k 3)
                        (ring_mul k t' (ring_sub k d d'))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; RING_CARRIER_TAC; RING_CARRIER_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (term_match [] `(a:real) * b`) (lhand(concl th)) &&
      not(can (term_match [] `(a:real) * b`) (rand(concl th))))) THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> max a b <= max a (c:real)`) THEN
    cbdroot_abs_mul_tac THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_SUB]]);;

let CBDROOT_POWER_FORMULA = prove
 (`!(k:A ring) f n r (g:A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        r < f(ring_of_num k n) pow 2 /\
        g IN gl2_unipotent_tube (k,f) r
        ==> f(if n = 2 then ring_matrix_trace k g
              else ring_sub k
                    (ring_mul k (ring_matrix_trace k g)
                                (ring_matrix_trace k g))
                    (ring_matrix_det k g)) =
            f(ring_of_num k n) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> ring_mul k
                        (if n = 2 then ring_matrix_trace k g
                         else ring_sub k
                               (ring_mul k (ring_matrix_trace k g)
                                           (ring_matrix_trace k g))
                               (ring_matrix_det k g))
                        (g$i$j) =
                       ring_add k
                        ((group_pow (general_linear_group k) g n)$i$j)
                        (if i = j
                         then (if n = 2 then ring_matrix_det k g
                               else ring_mul k (ring_matrix_trace k g)
                                               (ring_matrix_det k g))
                         else ring_0 k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "n")
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `r:real`; `g:A^2^2`]
    CBDROOT_TUBE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A^2^2`; `n:num`] CBDROOT_POW_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  ABBREV_TAC `t = ring_matrix_trace k (g:A^2^2)` THEN
  ABBREV_TAC `d = ring_matrix_det k (g:A^2^2)` THEN
  REMOVE_THEN "n" (DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `t:A = ring_add k (ring_of_num k 2) (ring_sub k t (ring_of_num k 2))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `t:A = ring_add k (ring_of_num k 2)
                         (ring_sub k t (ring_of_num k 2))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_SUB] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `ring_sub k (ring_mul k t t) d:A =
      ring_add k (ring_of_num k 3)
       (ring_sub k
         (ring_add k
           (ring_mul k (ring_of_num k 4) (ring_sub k t (ring_of_num k 2)))
           (ring_mul k (ring_sub k t (ring_of_num k 2))
                       (ring_sub k t (ring_of_num k 2))))
         (ring_sub k d (ring_1 k)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub k (ring_mul k t t) d:A =
        ring_add k (ring_of_num k 3)
         (ring_sub k
           (ring_add k
             (ring_mul k (ring_of_num k 4) (ring_sub k t (ring_of_num k 2)))
             (ring_mul k (ring_sub k t (ring_of_num k 2))
                         (ring_sub k t (ring_of_num k 2))))
           (ring_sub k d (ring_1 k)))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    cbdroot_strict_tac THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `r:real` THEN
    ASM_REWRITE_TAC[] THEN cbdroot_na_tac]);;

(* ------------------------------------------------------------------------- *)
(* Injectivity of the power map on the tube.                                 *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_POWER_INJECTIVE = prove
 (`!(rl:B ring) (fl:B->real) (n:num) (r:real) (g:B^2^2) (g':B^2^2).
        local_field_absolute_value rl fl /\ (n = 2 \/ n = 3) /\
        r < fl(ring_of_num rl n) pow 2 /\
        g IN gl2_unipotent_tube (rl,fl) r /\
        g' IN gl2_unipotent_tube (rl,fl) r /\
        group_pow (general_linear_group rl:(B^2^2)group) g n =
        group_pow (general_linear_group rl:(B^2^2)group) g' n
        ==> g = g'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "pow")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`; `g:B^2^2`]
    CBDROOT_TUBE_SETUP) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`; `g':B^2^2`]
    CBDROOT_TUBE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det rl (g:B^2^2) = ring_matrix_det rl (g':B^2^2) /\
    ring_matrix_trace rl g = ring_matrix_trace rl g'`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`; `g:B^2^2`; `g':B^2^2`]
     CBDROOT_POWER_LIPSCHITZ) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER;
                 ABSOLUTE_VALUE_0] THEN
    REWRITE_TAC[REAL_ARITH `max (&0) (&0) = &0`] THEN
    ABBREV_TAC `l = (fl:B->real) (ring_of_num rl n)` THEN
    SUBGOAL_THEN `&0 < l pow 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`rl:B ring`; `ring_matrix_det rl (g:B^2^2)`;
        `ring_matrix_det rl (g':B^2^2)`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`;
        `ring_sub rl (ring_matrix_det rl (g:B^2^2))
                     (ring_matrix_det rl (g':B^2^2))`]
       ABSOLUTE_VALUE_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `l * (fl:B->real)
             (ring_sub rl (ring_matrix_det rl (g:B^2^2))
                          (ring_matrix_det rl (g':B^2^2))) = &0` THEN
      ASM_SIMP_TAC[REAL_ENTIRE; REAL_LT_IMP_NZ];
      MP_TAC(ISPECL
       [`rl:B ring`; `ring_matrix_trace rl (g:B^2^2)`;
        `ring_matrix_trace rl (g':B^2^2)`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`;
        `ring_sub rl (ring_matrix_trace rl (g:B^2^2))
                     (ring_matrix_trace rl (g':B^2^2))`]
       ABSOLUTE_VALUE_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `rl:B ring` THEN
        ASM_SIMP_TAC[RING_SUB];
        DISCH_TAC THEN
        SUBGOAL_THEN
         `&0 < l pow 2 *
               (fl:B->real)
                (ring_sub rl (ring_matrix_trace rl (g:B^2^2))
                             (ring_matrix_trace rl (g':B^2^2)))`
        MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`; `g:B^2^2`]
    CBDROOT_POWER_FORMULA) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`; `g':B^2^2`]
    CBDROOT_POWER_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c1 = if n = 2 then ring_matrix_trace rl (g':B^2^2)
         else ring_sub rl
               (ring_mul rl (ring_matrix_trace rl g')
                            (ring_matrix_trace rl g'))
               (ring_matrix_det rl g')` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e'")) THEN
  DISCH_THEN(LABEL_TAC "e" o CONJUNCT2) THEN
  SUBGOAL_THEN `(c1:B) IN ring_carrier rl` ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c1:B = ring_0 rl)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(fl:B->real) (ring_0 rl) = fl(ring_of_num rl n)` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> (g:B^2^2)$i$j IN ring_carrier rl /\
              (g':B^2^2)$i$j IN ring_carrier rl`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix rl (g:B^2^2)` THEN
    UNDISCH_TAC `ring_matrix rl (g':B^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`rl:B ring`; `c1:B`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let GL2_POWER_INJECTIVE_UNIPOTENT_TUBE = prove
 (`!(rl:B ring) (fl:B->real) (n:num) (r:real) (g:B^2^2) (g':B^2^2).
        local_field_absolute_value rl fl /\ ring_char rl = 0 /\
        (n = 2 \/ n = 3) /\
        r < fl(ring_of_num rl n) pow 2 /\
        g IN gl2_unipotent_tube (rl,fl) r /\
        g' IN gl2_unipotent_tube (rl,fl) r /\
        group_pow (general_linear_group rl:(B^2^2)group) g n =
        group_pow (general_linear_group rl:(B^2^2)group) g' n
        ==> g = g'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC CBDROOT_POWER_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The balls K(c) = {1 + c X | X an integral 2 x 2 matrix}: they lie in the  *)
(* tube of radius |c|, the n-th power map sends K(c) onto K(n c) for         *)
(* |c| < |n|^2 (n = 2, 3), and every element of the tube of radius |c| is    *)
(* conjugate to an element of K(c).                                          *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_ONE_PLUS_SCALAR_MAT2 = prove
 (`!r c (x:A^2^2).
        c IN ring_carrier r /\ ring_matrix r x
        ==> ring_matrix_add r (ring_matrix_1 r)
              (ring_matrix_mul r (ring_matrix_scalar r c) x) =
            ring_mat2 (ring_add r (ring_1 r) (ring_mul r c (x$1$1)))
                      (ring_mul r c (x$1$2))
                      (ring_mul r c (x$2$1))
                      (ring_add r (ring_1 r) (ring_mul r c (x$2$2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_1_MAT2] THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  REWRITE_TAC[CBDROOT_RING_MATRIX_ADD_MAT2; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let CBDROOT_BALL_IN_TUBE = prove
 (`!(k:A ring) f c (x:A^2^2).
        local_field_absolute_value k f /\
        c IN ring_carrier k /\ f c < &1 /\
        ring_matrix (local_integers k) x
        ==> ring_matrix_add k (ring_matrix_1 k)
              (ring_matrix_mul k (ring_matrix_scalar k c) x) IN
            gl2_unipotent_tube (k,f) (f c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `ring_matrix k (x:A^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CBDROOT_LOCAL_INTEGERS]; ALL_TAC] THEN
  ASM_SIMP_TAC[CBDROOT_ONE_PLUS_SCALAR_MAT2] THEN
  UNDISCH_TAC `ring_matrix (local_integers k) (x:A^2^2)` THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2;
                MATCH_MP CBDROOT_LOCAL_INTEGERS_CARRIER th]) THEN
  MAP_EVERY ABBREV_TAC
   [`x11 = (x:A^2^2)$1$1`; `x12 = (x:A^2^2)$1$2`;
    `x21 = (x:A^2^2)$2$1`; `x22 = (x:A^2^2)$2$2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->real) c <= &1 /\ f c <= f c` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) (ring_mul k c c) <= f c pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_POW_2; REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) (ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[CBDROOT_IN_TUBE; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; RING_MATRIX_TRACE_MAT2;
               RING_MATRIX_DET_MAT2; FIELD_UNIT; RING_SUB] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    SUBGOAL_THEN
     `ring_sub k
       (ring_mul k (ring_add k (ring_1 k) (ring_mul k c x11))
                   (ring_add k (ring_1 k) (ring_mul k c x22)))
       (ring_mul k (ring_mul k c x12) (ring_mul k c x21)):A =
      ring_add k (ring_1 k)
       (ring_mul k c
         (ring_add k (ring_add k x11 x22)
           (ring_mul k c (ring_sub k (ring_mul k x11 x22)
                                     (ring_mul k x12 x21)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub k
         (ring_mul k (ring_add k (ring_1 k) (ring_mul k c x11))
                     (ring_add k (ring_1 k) (ring_mul k c x22)))
         (ring_mul k (ring_mul k c x12) (ring_mul k c x21)):A =
        ring_add k (ring_1 k)
         (ring_mul k c
           (ring_add k (ring_add k x11 x22)
             (ring_mul k c (ring_sub k (ring_mul k x11 x22)
                                       (ring_mul k x12 x21)))))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:A->real)
       (ring_add k (ring_1 k)
         (ring_mul k c
           (ring_add k (ring_add k x11 x22)
             (ring_mul k c (ring_sub k (ring_mul k x11 x22)
                                       (ring_mul k x12 x21)))))) =
      f(ring_1 k)`
    MP_TAC THENL
     [cbdroot_strict_tac THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(f:A->real) c` THEN
      ASM_REWRITE_TAC[] THEN cbdroot_na_tac;
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN
     `ring_sub k
       (ring_add k (ring_add k (ring_1 k) (ring_mul k c x11))
                   (ring_add k (ring_1 k) (ring_mul k c x22)))
       (ring_of_num k 2):A =
      ring_mul k c (ring_add k x11 x22)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub k
         (ring_add k (ring_add k (ring_1 k) (ring_mul k c x11))
                     (ring_add k (ring_1 k) (ring_mul k c x22)))
         (ring_of_num k 2):A =
        ring_mul k c (ring_add k x11 x22)`) THEN
      ASM_REWRITE_TAC[];
      cbdroot_na_tac];
    SUBGOAL_THEN
     `ring_add k
       (ring_sub k (ring_1 k)
         (ring_add k (ring_add k (ring_1 k) (ring_mul k c x11))
                     (ring_add k (ring_1 k) (ring_mul k c x22))))
       (ring_sub k
         (ring_mul k (ring_add k (ring_1 k) (ring_mul k c x11))
                     (ring_add k (ring_1 k) (ring_mul k c x22)))
         (ring_mul k (ring_mul k c x12) (ring_mul k c x21))):A =
      ring_mul k (ring_mul k c c)
       (ring_sub k (ring_mul k x11 x22) (ring_mul k x12 x21))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_add k
         (ring_sub k (ring_1 k)
           (ring_add k (ring_add k (ring_1 k) (ring_mul k c x11))
                       (ring_add k (ring_1 k) (ring_mul k c x22))))
         (ring_sub k
           (ring_mul k (ring_add k (ring_1 k) (ring_mul k c x11))
                       (ring_add k (ring_1 k) (ring_mul k c x22)))
           (ring_mul k (ring_mul k c x12) (ring_mul k c x21))):A =
        ring_mul k (ring_mul k c c)
         (ring_sub k (ring_mul k x11 x22) (ring_mul k x12 x21))`) THEN
      ASM_REWRITE_TAC[];
      cbdroot_na_tac]]);;

let CBDROOT_BALL_POW = prove
 (`!r n c e (x:A^2^2) (y:A^2^2).
        (n = 2 \/ n = 3) /\
        c IN ring_carrier r /\ e IN ring_carrier r /\
        ring_matrix r x /\
        ring_mul r (ring_of_num r n) e = c /\
        ring_matrix_add r x
         (ring_matrix_add r
           (ring_matrix_mul r
             (ring_matrix_scalar r (if n = 2 then e else c))
             (ring_matrix_mul r x x))
           (ring_matrix_mul r
             (ring_matrix_scalar r
               (if n = 2 then ring_0 r else ring_mul r c e))
             (ring_matrix_mul r x (ring_matrix_mul r x x)))) = y
        ==> group_pow (general_linear_group r)
              (ring_matrix_add r (ring_matrix_1 r)
                (ring_matrix_mul r (ring_matrix_scalar r c) x)) n =
            ring_matrix_add r (ring_matrix_1 r)
              (ring_matrix_mul r
                (ring_matrix_scalar r (ring_mul r (ring_of_num r n) c)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_matrix r (y:A^2^2)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `y:A^2^2`)) THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CBDROOT_ONE_PLUS_SCALAR_MAT2; RING_MUL; RING_OF_NUM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `y:A^2^2`)) THEN
  UNDISCH_TAC `ring_matrix r (x:A^2^2)` THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  SUBST1_TAC(ISPEC `x:A^2^2` RING_MAT2_EXPAND) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[CBDROOT_GROUP_POW_2_3; GENERAL_LINEAR_GROUP;
              RING_MATRIX_1_MAT2; RING_MATRIX_SCALAR_EQ_MAT2;
              RING_MAT2_COMPONENT] THEN
  REPEAT(CHANGED_TAC
   (cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
    REWRITE_TAC[CBDROOT_RING_MATRIX_ADD_MAT2; RING_MAT2_COMPONENT])) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let CBDROOT_LOCAL_INTEGERS_MATRIX_OPS = prove
 (`(!k:A ring. ring_matrix_add (local_integers k) =
               (ring_matrix_add k:A^2^2->A^2^2->A^2^2)) /\
   (!(k:A ring) c. ring_matrix_scalar (local_integers k) c:A^2^2 =
                   ring_matrix_scalar k c) /\
   (!(k:A ring) (x:A^2^2) (y:A^2^2).
        local_field k /\
        ring_matrix (local_integers k) x /\ ring_matrix (local_integers k) y
        ==> ring_matrix_mul (local_integers k) x y = ring_matrix_mul k x y)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_add; ring_matrix_scalar;
              LOCAL_INTEGERS_OPERATIONS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix k (x:A^2^2) /\ ring_matrix k (y:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET o
      MATCH_MP LOCAL_INTEGERS_SUBRING_OF) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `ring_matrix (r:A ring) (m:A^2^2)`) (concl th)))) THEN
    REWRITE_TAC[ring_matrix; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; LOCAL_INTEGERS_OPERATIONS]);;

let CBDROOT_LAMBDA = prove
 (`!(k:A ring) f n r.
        local_field_absolute_value k f /\
        &0 <= r /\ r < f(ring_of_num k n) pow 2
        ==> &0 < f(ring_of_num k n) /\ f(ring_of_num k n) <= &1 /\
            r < f(ring_of_num k n) /\ r < &1 /\
            ~(ring_of_num k n = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `&0 <= (f:A->real) (ring_of_num k n)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k n:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `r < (f:A->real) (ring_of_num k n) pow 2` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) (ring_of_num k n) <= &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = (f:A->real) (ring_of_num k n)` THEN
  SUBGOAL_THEN `&0 < l` ASSUME_TAC THENL
   [ASM_CASES_TAC `l = &0` THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    UNDISCH_TAC `r < l pow 2` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l pow 2 <= l` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let CBDROOT_BALL_SETUP = prove
 (`!(k:A ring) f n c.
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        c IN ring_carrier k /\ f c < f(ring_of_num k n) pow 2
        ==> ?e. e IN ring_carrier k /\
                ring_mul k (ring_of_num k n) e = c /\
                (if n = 2 then e else c) IN local_maximal_ideal k /\
                (if n = 2 then ring_0 k else ring_mul k c e) IN
                local_maximal_ideal k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CBDROOT_LOCAL_INTEGERS_CARRIER th]) THEN
  SUBGOAL_THEN `&0 <= (f:A->real) c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `(f:A->real) c`]
    CBDROOT_LAMBDA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `nn:A = ring_of_num k n` THEN
  SUBGOAL_THEN `(nn:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (nn:A) IN ring_carrier k /\
    ring_mul k nn (ring_inv k nn) = ring_1 k /\
    (f:A->real) (ring_inv k nn) = inv(f nn)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; ABSOLUTE_VALUE_INV]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k c (ring_inv k nn):A` THEN
  SUBGOAL_THEN
   `(f:A->real) (ring_mul k c (ring_inv k nn)) < f(nn:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (f:A->real) (ring_mul k c (ring_inv k nn)) /\
    f(ring_mul k c (ring_inv k nn)) < &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_MUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k c (ring_inv k nn):A IN ring_carrier k /\
    ring_mul k nn (ring_mul k c (ring_inv k nn)):A = c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul k nn ni = ring_1 k
      ==> ring_mul k nn (ring_mul k c ni):A = c`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e:A = ring_mul k c (ring_inv k nn)` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_MUL; ABSOLUTE_VALUE_0; REAL_LT_01;
               ABSOLUTE_VALUE_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC[]);;

let CBDROOT_BALL_POW_LOCAL = prove
 (`!(k:A ring) f n c e (x:A^2^2) (y:A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        c IN ring_carrier k /\ e IN ring_carrier k /\
        ring_mul k (ring_of_num k n) e = c /\
        (if n = 2 then e else c) IN local_maximal_ideal k /\
        (if n = 2 then ring_0 k else ring_mul k c e) IN
        local_maximal_ideal k /\
        ring_matrix (local_integers k) x /\
        ring_matrix_add (local_integers k) x
         (ring_matrix_add (local_integers k)
           (ring_matrix_mul (local_integers k)
             (ring_matrix_scalar (local_integers k)
               (if n = 2 then e else c))
             (ring_matrix_mul (local_integers k) x x))
           (ring_matrix_mul (local_integers k)
             (ring_matrix_scalar (local_integers k)
               (if n = 2 then ring_0 k else ring_mul k c e))
             (ring_matrix_mul (local_integers k) x
               (ring_matrix_mul (local_integers k) x x)))) = y
        ==> group_pow (general_linear_group k)
              (ring_matrix_add k (ring_matrix_1 k)
                (ring_matrix_mul k (ring_matrix_scalar k c) x)) n =
            ring_matrix_add k (ring_matrix_1 k)
              (ring_matrix_mul k
                (ring_matrix_scalar k (ring_mul k (ring_of_num k n) c)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDROOT_LOCAL_INTEGERS) THEN
  SUBGOAL_THEN `ring_matrix k (x:A^2^2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CBDROOT_BALL_POW THEN EXISTS_TAC `e:A` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e2:A = if n = 2 then e else c` THEN
  ABBREV_TAC `e3:A = if n = 2 then ring_0 k else ring_mul k c e` THEN
  SUBGOAL_THEN
   `(e2:A) IN ring_carrier(local_integers k) /\
    (e3:A) IN ring_carrier(local_integers k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[CBDROOT_LOCAL_INTEGERS_MATRIX_OPS; RING_MATRIX_MUL;
               RING_MATRIX_SCALAR]);;

let CBDROOT_BALL_POWER_SURJECTIVE = prove
 (`!(k:A ring) f n c (y:A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        c IN ring_carrier k /\ f c < f(ring_of_num k n) pow 2 /\
        ring_matrix (local_integers k) y
        ==> ?x. ring_matrix (local_integers k) x /\
                group_pow (general_linear_group k)
                  (ring_matrix_add k (ring_matrix_1 k)
                    (ring_matrix_mul k (ring_matrix_scalar k c) x)) n =
                ring_matrix_add k (ring_matrix_1 k)
                  (ring_matrix_mul k
                    (ring_matrix_scalar k
                      (ring_mul k (ring_of_num k n) c)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `c:A`]
    CBDROOT_BALL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDROOT_LOCAL_INTEGERS) THEN
  MP_TAC(ISPECL
   [`local_integers (k:A ring)`; `local_maximal_ideal (k:A ring)`;
    `if n = 2 then e else c:A`;
    `if n = 2 then ring_0 k else ring_mul k c e:A`; `y:A^2^2`]
   RING_MATRIX_ADIC_CUBIC_PERTURBATION) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC `x:A^2^2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDROOT_BALL_POW_LOCAL THEN
  MAP_EVERY EXISTS_TAC [`f:A->real`; `e:A`] THEN ASM_REWRITE_TAC[]);;

let CBDROOT_BALL_POWER = prove
 (`!(k:A ring) f n c (x:A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        c IN ring_carrier k /\ f c < f(ring_of_num k n) pow 2 /\
        ring_matrix (local_integers k) x
        ==> ?y. ring_matrix (local_integers k) y /\
                group_pow (general_linear_group k)
                  (ring_matrix_add k (ring_matrix_1 k)
                    (ring_matrix_mul k (ring_matrix_scalar k c) x)) n =
                ring_matrix_add k (ring_matrix_1 k)
                  (ring_matrix_mul k
                    (ring_matrix_scalar k
                      (ring_mul k (ring_of_num k n) c)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `c:A`]
    CBDROOT_BALL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDROOT_LOCAL_INTEGERS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ABBREV_TAC
   `y:A^2^2 =
    ring_matrix_add (local_integers k) x
     (ring_matrix_add (local_integers k)
       (ring_matrix_mul (local_integers k)
         (ring_matrix_scalar (local_integers k) (if n = 2 then e else c))
         (ring_matrix_mul (local_integers k) x x))
       (ring_matrix_mul (local_integers k)
         (ring_matrix_scalar (local_integers k)
           (if n = 2 then ring_0 k else ring_mul k c e))
         (ring_matrix_mul (local_integers k) x
           (ring_matrix_mul (local_integers k) x x))))` THEN
  EXISTS_TAC `y:A^2^2` THEN CONJ_TAC THENL
   [EXPAND_TAC "y" THEN
    MATCH_MP_TAC RING_MATRIX_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_ADD THEN REWRITE_TAC[RING_MATRIX_MUL];
    MATCH_MP_TAC CBDROOT_BALL_POW_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`f:A->real`; `e:A`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tube is the union of the conjugates of K(c): a non-scalar X = g - 1   *)
(* is taken to the companion form by y = [c v | X v].                        *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_CONJ_INTERTWINE = prove
 (`!r (g:A^N^N) y z.
        g IN group_carrier(general_linear_group r) /\
        y IN group_carrier(general_linear_group r) /\
        ring_matrix r z /\
        ring_matrix_mul r g y = ring_matrix_mul r y z
        ==> group_mul (general_linear_group r)
              (group_inv (general_linear_group r) y)
              (group_mul (general_linear_group r) g y) = z`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID]);;

let CBDROOT_COMPANION = prove
 (`!r a1 a2 a3 a4 c ci v1 v2:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a3 IN ring_carrier r /\ a4 IN ring_carrier r /\
        c IN ring_carrier r /\ ci IN ring_carrier r /\
        v1 IN ring_carrier r /\ v2 IN ring_carrier r /\
        ring_mul r c ci = ring_1 r
        ==> ring_matrix_mul r (ring_mat2 a1 a2 a3 a4)
             (ring_mat2 (ring_mul r c v1)
                (ring_add r (ring_mul r (ring_sub r a1 (ring_1 r)) v1)
                            (ring_mul r a2 v2))
                (ring_mul r c v2)
                (ring_add r (ring_mul r a3 v1)
                            (ring_mul r (ring_sub r a4 (ring_1 r)) v2))) =
            ring_matrix_mul r
             (ring_mat2 (ring_mul r c v1)
                (ring_add r (ring_mul r (ring_sub r a1 (ring_1 r)) v1)
                            (ring_mul r a2 v2))
                (ring_mul r c v2)
                (ring_add r (ring_mul r a3 v1)
                            (ring_mul r (ring_sub r a4 (ring_1 r)) v2)))
             (ring_mat2
                (ring_add r (ring_1 r) (ring_mul r c (ring_0 r)))
                (ring_mul r c
                  (ring_neg r
                    (ring_mul r
                      (ring_mul r
                        (ring_add r
                          (ring_sub r (ring_1 r) (ring_add r a1 a4))
                          (ring_sub r (ring_mul r a1 a4) (ring_mul r a2 a3)))
                        ci)
                      ci)))
                (ring_mul r c (ring_1 r))
                (ring_add r (ring_1 r)
                  (ring_mul r c
                    (ring_mul r
                      (ring_sub r (ring_add r a1 a4) (ring_of_num r 2))
                      ci)))) /\
            ring_sub r
             (ring_mul r (ring_mul r c v1)
                (ring_add r (ring_mul r a3 v1)
                            (ring_mul r (ring_sub r a4 (ring_1 r)) v2)))
             (ring_mul r
                (ring_add r (ring_mul r (ring_sub r a1 (ring_1 r)) v1)
                            (ring_mul r a2 v2))
                (ring_mul r c v2)) =
            ring_mul r c
             (ring_sub r
               (ring_add r (ring_mul r a3 (ring_mul r v1 v1))
                           (ring_mul r (ring_sub r a4 a1) (ring_mul r v1 v2)))
               (ring_mul r a2 (ring_mul r v2 v2)))`,
  REPEAT STRIP_TAC THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let CBDROOT_CYCLIC_VECTOR = prove
 (`!(k:A ring) a1 a2 a3 a4.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        ~(a2 = ring_0 k /\ a3 = ring_0 k /\ a1 = a4)
        ==> ?v1 v2. v1 IN ring_carrier k /\ v2 IN ring_carrier k /\
                    ~(ring_sub k
                       (ring_add k (ring_mul k a3 (ring_mul k v1 v1))
                          (ring_mul k (ring_sub k a4 a1) (ring_mul k v1 v2)))
                       (ring_mul k a2 (ring_mul k v2 v2)) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `a3:A = ring_0 k` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_MUL_LID; RING_MUL_RID; RING_ADD_RZERO; RING_SUB_RZERO;
                 RING_SUB]] THEN
  ASM_CASES_TAC `a2:A = ring_0 k` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_1 k:A`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_MUL_LID; RING_MUL_RID; RING_ADD_RZERO; RING_SUB_LZERO;
                 RING_SUB; RING_NEG_EQ_0]] THEN
  MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `ring_1 k:A`] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO; RING_SUB_RZERO;
               RING_SUB; RING_SUB_EQ_0] THEN
  ASM_MESON_TAC[]);;

let CBDROOT_TUBE_CONJUGATE_BALL = prove
 (`!(k:A ring) f c (g:A^2^2).
        local_field_absolute_value k f /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        g IN gl2_unipotent_tube (k,f) (f c)
        ==> ?y x. y IN group_carrier(general_linear_group k) /\
                  ring_matrix (local_integers k) x /\
                  group_mul (general_linear_group k)
                    (group_inv (general_linear_group k) y)
                    (group_mul (general_linear_group k) g y) =
                  ring_matrix_add k (ring_matrix_1 k)
                    (ring_matrix_mul k (ring_matrix_scalar k c) x)`,
  let lemma1 = REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r c ci = ring_1 r
    ==> ring_add r (ring_1 r)
          (ring_mul r c (ring_mul r (ring_sub r a (ring_1 r)) ci)):A = a`)
  and lemma2 = REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r c ci = ring_1 r
    ==> ring_mul r c (ring_mul r a ci):A = a`) in
  REPEAT GEN_TAC THEN SUBST1_TAC(ISPEC `g:A^2^2` RING_MAT2_EXPAND) THEN
  MAP_EVERY (fun (v,t) -> SPEC_TAC(t,v))
   [`a4:A`,`(g:A^2^2)$2$2`; `a3:A`,`(g:A^2^2)$2$1`;
    `a2:A`,`(g:A^2^2)$1$2`; `a1:A`,`(g:A^2^2)$1$1`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CBDROOT_IN_TUBE] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`]
    RING_MATRIX_TRACE_MAT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`]
    RING_MATRIX_DET_MAT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  ABBREV_TAC `ci:A = ring_inv k c` THEN
  SUBGOAL_THEN `(ci:A) IN ring_carrier k /\ ring_mul k c ci = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ci" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  ABBREV_TAC
   `ta:A = ring_sub k (ring_add k a1 a4) (ring_of_num k 2)` THEN
  ABBREV_TAC
   `tb:A = ring_add k (ring_sub k (ring_1 k) (ring_add k a1 a4))
                      (ring_sub k (ring_mul k a1 a4) (ring_mul k a2 a3))` THEN
  SUBGOAL_THEN `(ta:A) IN ring_carrier k /\ (tb:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ta"; "tb"] THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_OF_NUM; RING_1];
    ALL_TAC] THEN
  ASM_CASES_TAC `a2:A = ring_0 k /\ a3:A = ring_0 k /\ a1:A = a4` THENL
   [(* the scalar case *)
    FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`group_id (general_linear_group k):A^2^2`;
      `ring_mat2 (ring_mul k (ring_sub k a4 (ring_1 k)) ci)
                 (ring_mul k (ring_0 k) ci)
                 (ring_mul k (ring_0 k) ci)
                 (ring_mul k (ring_sub k a4 (ring_1 k)) ci):A^2^2`] THEN
    SUBGOAL_THEN
     `(f:A->real) (ring_sub k a4 (ring_1 k)) <= f(c:A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `f:A->real`; `ring_sub k a4 (ring_1 k):A`;
        `ring_sub k a4 (ring_1 k):A`; `(f:A->real) c`]
       NONARCHIMEDEAN_ABSOLUTE_VALUE_MUL_ADD_BOUND) THEN
      ASM_SIMP_TAC[RING_SUB; RING_1] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(f:A->real) ta <= f(c:A)` THEN
      UNDISCH_TAC `(f:A->real) tb <= f(c:A) pow 2` THEN
      MAP_EVERY EXPAND_TAC ["ta"; "tb"] THEN REWRITE_TAC[REAL_POW_2] THEN
      MATCH_MP_TAC(TAUT `(a <=> a') /\ (b <=> b')
                         ==> a ==> b ==> a' /\ b'`) THEN
      CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_add k (ring_sub k (ring_1 k) (ring_add k a4 a4))
           (ring_sub k (ring_mul k a4 a4)
                       (ring_mul k (ring_0 k) (ring_0 k))):A =
          ring_mul k (ring_sub k a4 (ring_1 k))
                     (ring_sub k a4 (ring_1 k))`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC(RING_RULE
         `ring_sub k (ring_add k a4 a4) (ring_of_num k 2):A =
          ring_add k (ring_sub k a4 (ring_1 k))
                     (ring_sub k a4 (ring_1 k))`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix k
       (ring_mat2 (ring_mul k (ring_sub k a4 (ring_1 k)) ci)
                  (ring_mul k (ring_0 k) ci)
                  (ring_mul k (ring_0 k) ci)
                  (ring_mul k (ring_sub k a4 (ring_1 k)) ci):A^2^2)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MUL; RING_SUB; RING_0; RING_1];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[RING_MATRIX_MAT2;
                    MATCH_MP CBDROOT_LOCAL_INTEGERS_CARRIER th]) THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_0; RING_1; RING_MUL_LZERO;
                   ABSOLUTE_VALUE_0; REAL_POS] THEN
      MATCH_MP_TAC CBDROOT_ABS_DIV_LE THEN EXISTS_TAC `c:A` THEN
      ASM_SIMP_TAC[RING_SUB; RING_1; REAL_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID] THEN
    ASM_SIMP_TAC[CBDROOT_ONE_PLUS_SCALAR_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_MAT2_EQ; lemma1; lemma2; RING_0];
    ALL_TAC] THEN
  (* the general case *)
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`]
    CBDROOT_CYCLIC_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v1:A` (X_CHOOSE_THEN `v2:A`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `q:A = ring_sub k
           (ring_add k (ring_mul k a3 (ring_mul k v1 v1))
                       (ring_mul k (ring_sub k a4 a1) (ring_mul k v1 v2)))
           (ring_mul k a2 (ring_mul k v2 v2))` THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `c:A`; `ci:A`; `v1:A`; `v2:A`]
   CBDROOT_COMPANION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 (ring_mul k c v1)
       (ring_add k (ring_mul k (ring_sub k a1 (ring_1 k)) v1)
                   (ring_mul k a2 v2))
       (ring_mul k c v2)
       (ring_add k (ring_mul k a3 v1)
                   (ring_mul k (ring_sub k a4 (ring_1 k)) v2)):A^2^2`;
    `ring_mat2 (ring_0 k)
       (ring_neg k (ring_mul k (ring_mul k tb ci) ci))
       (ring_1 k)
       (ring_mul k ta ci):A^2^2`] THEN
  SUBGOAL_THEN
   `ring_matrix k
     (ring_mat2 (ring_0 k)
       (ring_neg k (ring_mul k (ring_mul k tb ci) ci))
       (ring_1 k)
       (ring_mul k ta ci):A^2^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MUL; RING_NEG; RING_0; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL; RING_ADD; RING_SUB; RING_1;
                 FIELD_MUL_EQ_0];
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[RING_MATRIX_MAT2;
                  MATCH_MP CBDROOT_LOCAL_INTEGERS_CARRIER th]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_0; RING_1; ABSOLUTE_VALUE_0;
                 ABSOLUTE_VALUE_NEG; REAL_POS] THEN
    CONJ_TAC THEN MATCH_MP_TAC CBDROOT_ABS_DIV_LE THEN
    EXISTS_TAC `c:A` THEN ASM_SIMP_TAC[RING_MUL; REAL_MUL_RID] THEN
    MATCH_MP_TAC CBDROOT_ABS_DIV_LE THEN EXISTS_TAC `c:A` THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_2];
    DISCH_TAC THEN MATCH_MP_TAC CBDROOT_CONJ_INTERTWINE THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_1; RING_MATRIX_MUL;
                 CBDROOT_ONE_PLUS_SCALAR_MAT2; RING_MAT2_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* The power map from the tube of radius |c| into and onto the tube of       *)
(* radius |c| |n|, for |c| < |n|^2.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_TUBE_POWER = prove
 (`!(k:A ring) f n c (g:A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        f c < f(ring_of_num k n) pow 2 /\
        g IN gl2_unipotent_tube (k,f) (f c)
        ==> group_pow (general_linear_group k) g n IN
            gl2_unipotent_tube (k,f) (f c * f(ring_of_num k n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `&0 <= (f:A->real) c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `(f:A->real) c`]
    CBDROOT_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^2^2) IN gl2_unipotent_tube (k,f) (f(c:A))` THEN
    SIMP_TAC[CBDROOT_IN_TUBE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `c:A`; `g:A^2^2`]
    CBDROOT_TUBE_CONJUGATE_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (X_CHOOSE_THEN `x:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `c:A`; `x:A^2^2`]
    CBDROOT_BALL_POWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':A^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`general_linear_group k:(A^2^2)group`; `y:A^2^2`;
                 `g:A^2^2`; `n:num`] CBDROOT_GROUP_POW_CONJ) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p:A^2^2 = group_pow (general_linear_group k) g n` THEN
  SUBGOAL_THEN `(p:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(f:A->real) c * f(ring_of_num k n:A) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x * y <= x * &1 /\ x < &1 ==> x * y < &1`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k n) c:A IN ring_carrier k /\
    (f:A->real) (ring_mul k (ring_of_num k n) c) =
    f c * f(ring_of_num k n:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; ABSOLUTE_VALUE_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `nc:A = ring_mul k (ring_of_num k n) c` THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `nc:A`; `x':A^2^2`]
    CBDROOT_BALL_IN_TUBE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:A->real`; `(f:A->real) c * f(ring_of_num k n:A)`]
   GL2_UNIPOTENT_TUBE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`group_mul (general_linear_group k)
      (group_inv (general_linear_group k) (y:A^2^2))
      (group_mul (general_linear_group k) p y)`;
    `group_inv (general_linear_group k) (y:A^2^2)`] o CONJUNCT1) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GROUP_TAC);;

let CBDROOT_TUBE_ROOT_EXISTS = prove
 (`!(k:A ring) f n c (h:A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        f c < f(ring_of_num k n) pow 2 /\
        h IN gl2_unipotent_tube (k,f) (f c * f(ring_of_num k n))
        ==> ?g. g IN gl2_unipotent_tube (k,f) (f c) /\
                group_pow (general_linear_group k) g n = h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `&0 <= (f:A->real) c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `(f:A->real) c`]
    CBDROOT_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k n) c:A IN ring_carrier k /\
    ~(ring_mul k (ring_of_num k n) c:A = ring_0 k) /\
    (f:A->real) (ring_mul k (ring_of_num k n) c) =
    f c * f(ring_of_num k n:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; ABSOLUTE_VALUE_MUL;
                 FIELD_MUL_EQ_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `nc:A = ring_mul k (ring_of_num k n) c` THEN
  SUBGOAL_THEN `(h:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(h:A^2^2) IN
      gl2_unipotent_tube (k,f) (f(c:A) * f(ring_of_num k n:A))` THEN
    SIMP_TAC[CBDROOT_IN_TUBE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `nc:A`; `h:A^2^2`]
    CBDROOT_TUBE_CONJUGATE_BALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (X_CHOOSE_THEN `x':A^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `c:A`; `x':A^2^2`]
    CBDROOT_BALL_POWER_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `c:A`; `x:A^2^2`]
    CBDROOT_BALL_IN_TUBE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `b:A^2^2 = ring_matrix_add k (ring_matrix_1 k)
                (ring_matrix_mul k (ring_matrix_scalar k c) x)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(b:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(b:A^2^2) IN gl2_unipotent_tube (k,f) (f(c:A))` THEN
    SIMP_TAC[CBDROOT_IN_TUBE];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (general_linear_group k)
     (group_inv (general_linear_group k)
       (group_inv (general_linear_group k) (y:A^2^2)))
     (group_mul (general_linear_group k) b
       (group_inv (general_linear_group k) y))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(f:A->real) c`]
      GL2_UNIPOTENT_TUBE_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group k:(A^2^2)group`;
                 `group_inv (general_linear_group k) (y:A^2^2)`;
                 `b:A^2^2`; `n:num`] CBDROOT_GROUP_POW_CONJ) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> t = `h:A^2^2`)) (lhand(concl th)))) THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Any right inverse of the power map with values in the tube is continuous. *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_ROOT_CONTINUOUS = prove
 (`!(k:A ring) f n r (rt:A^2^2->A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        &0 <= r /\ r < f(ring_of_num k n) pow 2 /\
        (!h. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n))
             ==> rt h IN gl2_unipotent_tube (k,f) r /\
                 group_pow (general_linear_group k) (rt h) n = h)
        ==> continuous_map
             (subtopology
               (general_linear_topology k
                 (mtopology(absolute_value_metric k f)))
               (gl2_unipotent_tube (k,f) (r * f(ring_of_num k n))),
              general_linear_topology k
               (mtopology(absolute_value_metric k f))) rt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rt"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `n:num`; `r:real`]
    CBDROOT_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDROOT_CONTINUOUS_GL2) THEN
  ASM_REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN
  ABBREV_TAC
   `ytop = subtopology
          (general_linear_topology k (mtopology(absolute_value_metric k f)))
          (gl2_unipotent_tube (k,f) (r * f(ring_of_num k n:A))):
        (A^2^2)topology` THEN
  SUBGOAL_THEN
   `!h:A^2^2. h IN topspace ytop
              ==> rt h IN gl2_unipotent_tube (k,f) r /\
                  group_pow (general_linear_group k) (rt h) n = h`
  ASSUME_TAC THENL
   [EXPAND_TAC "ytop" THEN REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\g:A^2^2. g$1$1) /\
    continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\g:A^2^2. g$1$2) /\
    continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\g:A^2^2. g$2$1) /\
    continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\g:A^2^2. g$2$2) /\
    continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\g:A^2^2. ring_matrix_trace k g) /\
    continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\g:A^2^2. ring_matrix_det k g)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ytop" THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\h:A^2^2. ring_matrix_det k ((rt:A^2^2->A^2^2) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDROOT_CONTINUOUS_LIPSCHITZ THEN
    MAP_EVERY EXISTS_TAC
     [`\h:A^2^2. ring_matrix_det k h`; `\h:A^2^2. ring_matrix_det k h`;
      `(f:A->real) (ring_of_num k n)`] THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
    MAP_EVERY X_GEN_TAC [`h:A^2^2`; `h':A^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:A->real`; `n:num`; `r:real`;
      `(rt:A^2^2->A^2^2) h`; `(rt:A^2^2->A^2^2) h'`]
     CBDROOT_POWER_LIPSCHITZ) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\h:A^2^2. ring_matrix_trace k ((rt:A^2^2->A^2^2) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDROOT_CONTINUOUS_LIPSCHITZ THEN
    MAP_EVERY EXISTS_TAC
     [`\h:A^2^2. ring_matrix_trace k h`; `\h:A^2^2. ring_matrix_det k h`;
      `(f:A->real) (ring_of_num k n) pow 2`] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; REAL_POW_LT] THEN
    MAP_EVERY X_GEN_TAC [`h:A^2^2`; `h':A^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:A->real`; `n:num`; `r:real`;
      `(rt:A^2^2->A^2^2) h`; `(rt:A^2^2->A^2^2) h'`]
     CBDROOT_POWER_LIPSCHITZ) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\h:A^2^2.
          if n = 2 then ring_matrix_trace k ((rt:A^2^2->A^2^2) h)
          else ring_sub k
                (ring_mul k (ring_matrix_trace k (rt h))
                            (ring_matrix_trace k (rt h)))
                (ring_matrix_det k (rt h))) /\
    continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\h:A^2^2.
          if n = 2 then ring_matrix_det k ((rt:A^2^2->A^2^2) h)
          else ring_mul k (ring_matrix_trace k (rt h))
                          (ring_matrix_det k (rt h)))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    cbdroot_cont_tac;
    ALL_TAC] THEN
  MATCH_MP_TAC CBDROOT_CONTINUOUS_INTO_GL_FIELD THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN CONJ_TAC THENL
   [X_GEN_TAC `h:A^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:A^2^2`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[CBDROOT_IN_TUBE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (ytop,mtopology(absolute_value_metric k f))
      (\g:A^2^2. g$i$j)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\h:A^2^2.
      ring_mul k
       (ring_inv k
         (if n = 2 then ring_matrix_trace k ((rt:A^2^2->A^2^2) h)
          else ring_sub k
                (ring_mul k (ring_matrix_trace k (rt h))
                            (ring_matrix_trace k (rt h)))
                (ring_matrix_det k (rt h))))
       (ring_add k (h$i$j)
         (if i = j
          then (if n = 2 then ring_matrix_det k (rt h)
                else ring_mul k (ring_matrix_trace k (rt h))
                                (ring_matrix_det k (rt h)))
          else ring_0 k))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!h:A^2^2.
        h IN topspace ytop
        ==> (if n = 2 then ring_matrix_trace k ((rt:A^2^2->A^2^2) h)
             else ring_sub k
                   (ring_mul k (ring_matrix_trace k (rt h))
                               (ring_matrix_trace k (rt h)))
                   (ring_matrix_det k (rt h))) IN ring_carrier k /\
            ~((if n = 2 then ring_matrix_trace k (rt h)
               else ring_sub k
                     (ring_mul k (ring_matrix_trace k (rt h))
                                 (ring_matrix_trace k (rt h)))
                     (ring_matrix_det k (rt h))) = ring_0 k) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> ring_mul k
                        (if n = 2 then ring_matrix_trace k (rt h)
                         else ring_sub k
                               (ring_mul k (ring_matrix_trace k (rt h))
                                           (ring_matrix_trace k (rt h)))
                               (ring_matrix_det k (rt h)))
                        ((rt h)$i$j) =
                       ring_add k (h$i$j)
                        (if i = j
                         then (if n = 2 then ring_matrix_det k (rt h)
                               else ring_mul k (ring_matrix_trace k (rt h))
                                               (ring_matrix_det k (rt h)))
                         else ring_0 k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:A->real`; `n:num`; `r:real`; `(rt:A^2^2->A^2^2) h`]
     CBDROOT_POWER_FORMULA) THEN
    ASM_SIMP_TAC[] THEN
    ABBREV_TAC
     `c1:A = if n = 2 then ring_matrix_trace k ((rt:A^2^2->A^2^2) h)
             else ring_sub k
                   (ring_mul k (ring_matrix_trace k (rt h))
                               (ring_matrix_trace k (rt h)))
                   (ring_matrix_det k (rt h))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "c1" THEN COND_CASES_TAC THEN
      SIMP_TAC[RING_SUB; RING_MUL; RING_MATRIX_DET;
               RING_MATRIX_TRACE_IN_CARRIER];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(f:A->real) (ring_0 k) = f(ring_of_num k n)` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `h:A^2^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `h:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `c1:A = if n = 2 then ring_matrix_trace k ((rt:A^2^2->A^2^2) h)
             else ring_sub k
                   (ring_mul k (ring_matrix_trace k (rt h))
                               (ring_matrix_trace k (rt h)))
                   (ring_matrix_det k (rt h))` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPECL [`i:num`; `j:num`]))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r ai a = ring_1 r
      ==> ring_mul r ai (ring_mul r a x):A = x`)) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV] THEN
    SUBGOAL_THEN
     `ring_matrix k ((rt:A^2^2->A^2^2) h)` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `h:A^2^2` o check (fun th ->
        can (find_term (fun t -> t = `gl2_unipotent_tube (k:A ring,f) r`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[CBDROOT_IN_TUBE; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDROOT_CONTINUOUS_RING_INV THEN ASM_SIMP_TAC[];
    ASM_CASES_TAC `i:num = j` THENL
     [FIRST_X_ASSUM(SUBST1_TAC o EQT_INTRO o check (fun th ->
        concl th = `i:num = j`)) THEN
      REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    cbdroot_cont_tac]);;

(* ------------------------------------------------------------------------- *)
(* The power map is a homeomorphism from the tube of radius r onto the tube  *)
(* of radius r |n|, for r < |n|^2 in the value group.                        *)
(* ------------------------------------------------------------------------- *)

let GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE = prove
 (`!(rl:B ring) (fl:B->real) (n:num) (r:real).
        local_field_absolute_value rl fl /\ ring_char rl = 0 /\
        (n = 2 \/ n = 3) /\ &0 < r /\
        r < fl(ring_of_num rl n) pow 2 /\
        (?c. c IN ring_carrier rl /\ fl c = r)
        ==> ?root. homeomorphic_maps
                    (subtopology
                      (general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl)):
                       (B^2^2)topology)
                      (gl2_unipotent_tube (rl,fl) r),
                     subtopology
                      (general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl)):
                       (B^2^2)topology)
                      (gl2_unipotent_tube (rl,fl)
                        (r * fl(ring_of_num rl n))))
                    ((\g. group_pow (general_linear_group rl:(B^2^2)group)
                                    g n),
                     root)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `~(c:B = ring_0 rl)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(fl:B->real) (ring_0 rl) = r` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h:B^2^2.
        h IN gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))
        ==> ?g. g IN gl2_unipotent_tube (rl,fl) r /\
                group_pow (general_linear_group rl) g n = h) /\
    (!g:B^2^2.
        g IN gl2_unipotent_tube (rl,fl) r
        ==> group_pow (general_linear_group rl) g n IN
            gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `r:real`)) THEN
    CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC CBDROOT_TUBE_ROOT_EXISTS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDROOT_TUBE_POWER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `rt = \h:B^2^2. @g:B^2^2. g IN gl2_unipotent_tube (rl,fl) r /\
                             group_pow (general_linear_group rl) g n = h` THEN
  SUBGOAL_THEN
   `!h:B^2^2.
        h IN gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))
        ==> (rt:B^2^2->B^2^2) h IN gl2_unipotent_tube (rl,fl) r /\
            group_pow (general_linear_group rl) (rt h) n = h`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "rt" THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `rt:B^2^2->B^2^2` THEN
  REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    MATCH_MP_TAC CBDROOT_CONTINUOUS_MAP_GROUP_POW THEN
    MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
      TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[topological_ring];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CBDROOT_ROOT_CONTINUOUS THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
    MATCH_MP_TAC GL2_POWER_INJECTIVE_UNIPOTENT_TUBE THEN
    MAP_EVERY EXISTS_TAC
     [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The root (R5 of the design study). What an inverse                        *)
(* rt as in GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE satisfies, and: a right   *)
(* inverse rt of the power map with values in the tube commutes with every   *)
(* map a that preserves the two tubes and commutes with the n-th power, in   *)
(* particular with the conjugations and with the automorphisms of the field  *)
(* that preserve the absolute value.                                         *)
(* ------------------------------------------------------------------------- *)

let CBDROOT_HOMEOMORPHIC_MAPS_ROOT = prove
 (`!(k:A ring) f n r e (rt:A^2^2->A^2^2).
        homeomorphic_maps
         (subtopology
           (general_linear_topology k (mtopology(absolute_value_metric k f)))
           (gl2_unipotent_tube (k,f) r),
          subtopology
           (general_linear_topology k (mtopology(absolute_value_metric k f)))
           (gl2_unipotent_tube (k,f) e))
         ((\g. group_pow (general_linear_group k) g n),rt)
        ==> (!h. h IN gl2_unipotent_tube (k,f) e
                 ==> rt h IN gl2_unipotent_tube (k,f) r /\
                     group_pow (general_linear_group k) (rt h) n = h) /\
            (!g. g IN gl2_unipotent_tube (k,f) r
                 ==> rt(group_pow (general_linear_group k) g n) = g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_IN_SUBTOPOLOGY;
              TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
  SMT_TAC[CBDROOT_IN_TUBE]);;

let CBDROOT_ROOT_EQUIVARIANT = prove
 (`!(k:A ring) f n r (rt:A^2^2->A^2^2) (a:A^2^2->A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        r < f(ring_of_num k n) pow 2 /\
        (!h. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n))
             ==> rt h IN gl2_unipotent_tube (k,f) r /\
                 group_pow (general_linear_group k) (rt h) n = h) /\
        (!g. g IN gl2_unipotent_tube (k,f) r
             ==> a g IN gl2_unipotent_tube (k,f) r /\
                 group_pow (general_linear_group k) (a g) n =
                 a(group_pow (general_linear_group k) g n)) /\
        (!h. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n))
             ==> a h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n)))
        ==> !h. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n))
                ==> rt(a h) = a(rt h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `h:A^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDROOT_POWER_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `f:A->real`; `n:num`; `r:real`] THEN
  ASM_SIMP_TAC[]);;

let CBDROOT_ROOT_CONJUGATION = prove
 (`!(k:A ring) f n r (rt:A^2^2->A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        r < f(ring_of_num k n) pow 2 /\
        (!h. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n))
             ==> rt h IN gl2_unipotent_tube (k,f) r /\
                 group_pow (general_linear_group k) (rt h) n = h)
        ==> !h x. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n)) /\
                  x IN group_carrier(general_linear_group k)
                  ==> rt(group_mul (general_linear_group k)
                          (group_inv (general_linear_group k) x)
                          (group_mul (general_linear_group k) h x)) =
                      group_mul (general_linear_group k)
                        (group_inv (general_linear_group k) x)
                        (group_mul (general_linear_group k) (rt h) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`h:A^2^2`; `x:A^2^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:A->real`; `n:num`; `r:real`; `rt:A^2^2->A^2^2`;
    `\g:A^2^2. group_mul (general_linear_group k)
                (group_inv (general_linear_group k) x)
                (group_mul (general_linear_group k) g x)`]
   CBDROOT_ROOT_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!e (g:A^2^2).
        g IN gl2_unipotent_tube (k,f) e
        ==> group_mul (general_linear_group k)
              (group_inv (general_linear_group k) x)
              (group_mul (general_linear_group k) g x) IN
            gl2_unipotent_tube (k,f) e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `e:real`]
      GL2_UNIPOTENT_TUBE_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDROOT_GROUP_POW_CONJ THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(g:A^2^2) IN gl2_unipotent_tube (k,f) r` THEN
  SIMP_TAC[CBDROOT_IN_TUBE]);;

let CBDROOT_ROOT_AUTOMORPHISM = prove
 (`!(k:A ring) f n r (rt:A^2^2->A^2^2).
        local_field_absolute_value k f /\ (n = 2 \/ n = 3) /\
        r < f(ring_of_num k n) pow 2 /\
        (!h. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n))
             ==> rt h IN gl2_unipotent_tube (k,f) r /\
                 group_pow (general_linear_group k) (rt h) n = h)
        ==> !h a. h IN gl2_unipotent_tube (k,f) (r * f(ring_of_num k n)) /\
                  ring_automorphism k a /\
                  (!x. x IN ring_carrier k ==> f(a x) = f x)
                  ==> rt(ring_matrix_map a h) = ring_matrix_map a (rt h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`h:A^2^2`; `a:A->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:A->real`; `n:num`; `r:real`; `rt:A^2^2->A^2^2`;
    `ring_matrix_map (a:A->A):A^2^2->A^2^2`]
   CBDROOT_ROOT_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!e (g:A^2^2).
        g IN gl2_unipotent_tube (k,f) e
        ==> ring_matrix_map (a:A->A) g IN gl2_unipotent_tube (k,f) e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `e:real`]
      GL2_UNIPOTENT_TUBE_INVARIANT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`general_linear_group k:(A^2^2)group`;
    `general_linear_group k:(A^2^2)group`;
    `ring_matrix_map (a:A->A):A^2^2->A^2^2`]
   GROUP_HOMOMORPHISM_POW) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(g:A^2^2) IN gl2_unipotent_tube (k,f) r` THEN
    SIMP_TAC[CBDROOT_IN_TUBE]]);;

the_interface := cbd_bad_root_saved_interface;;
type_invention_error := cbd_bad_root_saved_tie;;
