(* ========================================================================= *)
(* The generic length bounds for the tame crossed-homomorphism families      *)
(* (numcrit.ml has the kernel bounds they use).                              *)
(*                                                                           *)
(* - COTANGENT_FUNCTION_VANISHES_KERNEL: for th onto, a function on the      *)
(*   cotangent classes b + I^2 (I = ker(x0 o th)) given on I by a map        *)
(*   killing ker th vanishes on the classes with th b IN (ker x0)^2, the     *)
(*   kernel K of Phi_R' -> Phi_R.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/galrepfrob.ml";;
needs "FLT/galrepdeform.ml";;
needs "FLT/maxunramified.ml";;
needs "FLT/numcrit.ml";;

(* ------------------------------------------------------------------------- *)
(* Cotangent functionals.                                                    *)
(* ------------------------------------------------------------------------- *)

let COTANGENT_FUNCTION_VANISHES_KERNEL = prove
 (`!(l:L ring) (r:A ring) (t:B ring) th x0 (g:A->E) (fi:(A->bool)->E) e0.
        ring_homomorphism(r,t) th /\ ring_homomorphism(t,l) x0 /\
        IMAGE th (ring_carrier r) = ring_carrier t /\
        (!a. a IN ring_carrier r /\ th a = ring_0 t ==> g a = e0) /\
        (!a. a IN ring_kernel(r,l) (x0 o th)
             ==> fi(right_coset
                      (subgroup_generated (ring_additive_group r)
                         (ring_kernel(r,l) (x0 o th)))
                      (ideal_pow r (ring_kernel(r,l) (x0 o th)) 2) a) = g a)
        ==> !a. a IN ring_kernel(r,l) (x0 o th) /\
                th a IN ideal_pow t (ring_kernel(t,l) x0) 2
                ==> fi(right_coset
                         (subgroup_generated (ring_additive_group r)
                            (ring_kernel(r,l) (x0 o th)))
                         (ideal_pow r (ring_kernel(r,l) (x0 o th)) 2) a) = e0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  ABBREV_TAC `K = ring_kernel(r,l) ((x0:B->L) o (th:A->B))` THEN
  SUBGOAL_THEN `ring_ideal r (K:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (th:A->B) K = ring_kernel(t,l) (x0:B->L)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    REWRITE_TAC[ring_kernel; EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `b:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?y:A. y IN ring_carrier r /\ th y = (b:B)`
    (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THENL
     [UNDISCH_TAC `IMAGE (th:A->B) (ring_carrier r) = ring_carrier t` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `b:B`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (th:A->B) (ideal_pow r K 2) = ideal_pow t
    (ring_kernel(t,l) (x0:B->L)) 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_epimorphism(r,t) (th:A->B)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ring_epimorphism]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `th:A->B`; `K:A->bool`; `2`]
      IDEAL_POW_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    SUBGOAL_THEN `ring_ideal t (IMAGE (th:A->B) (ideal_pow r K 2)) /\
                  ring_ideal t (IMAGE (th:A->B) K)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_RING_IDEAL; RING_IDEAL_RING_KERNEL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?s:A. s IN ideal_pow r K 2 /\ th s = (th:A->B) a`
    STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC
     `IMAGE (th:A->B) (ideal_pow r K 2) = ideal_pow t
      (ring_kernel(t,l) (x0:B->L)) 2` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(th:A->B) a`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A) IN K` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `K:A->bool`; `1`; `2`] IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; ARITH; RING_IDEAL_IMP_SUBSET] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ (s:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub r a (s:A) IN K` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_RING_IDEAL_SUB]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(g:A->E) (ring_sub r a s)` THEN CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:B ring`; `th:A->B`]
           RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th' -> ASM_SIMP_TAC[th']) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]] THEN
  SUBGOAL_THEN
   `right_coset (subgroup_generated (ring_additive_group r) K)
               (ideal_pow r (K:A->bool) 2) a =
    right_coset (subgroup_generated (ring_additive_group r) K)
               (ideal_pow r K 2) (ring_sub r a s)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(K:A->bool) subgroup_of ring_additive_group r`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBGROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ideal_pow r (K:A->bool) 2) subgroup_of
      subgroup_generated (ring_additive_group r) K`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBGROUP; RING_IDEAL_IDEAL_POW] THEN
      MP_TAC(ISPECL [`r:A ring`; `K:A->bool`; `1`; `2`] IDEAL_POW_ANTIMONO) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; ARITH; RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated (ring_additive_group r) (K:A->bool)`;
                   `ideal_pow r (K:A->bool) 2`; `a:A`; `ring_sub r a (s:A)`]
      RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN DISCH_THEN
      SUBST1_TAC THEN
    REWRITE_TAC[group_div; SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RING_RULE
     `(a:A) IN ring_carrier r /\ s IN ring_carrier r
      ==> ring_add r a (ring_neg r (ring_sub r a s)) = s`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Length bounds for the tame crossed-homomorphism families.                 *)
(* ------------------------------------------------------------------------- *)

(* Entries of 2x2 and 3x3 matrices over a ring: products, membership, the    *)
(* symmetry of the matrix sum, products with the zero scalar matrix, a       *)
(* cocycle identity for 2x2 matrices (RING_MATRIX_COCYCLE_CONJ_2, used for   *)
(* Lambda on conjugates below), conjugation of powers                        *)
(* (CONJ_GROUP_POW_GENERAL_LINEAR_2), sums over 1..3 and the 3x3 determinant *)
(* by the Laplace expansion (RING_DET_PAIR for two indices).                 *)

let RING_MATRIX_MUL_COMPONENT_2 = prove
 (`!r (m1:A^2^2) (m2:A^2^2) i j.
        ring_matrix r m1 /\ ring_matrix r m2 /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> (ring_matrix_mul r m1 m2)$i$j =
            ring_add r (ring_mul r (m1$i$1) (m2$1$j))
                       (ring_mul r (m1$i$2) (m2$2$j))`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2] THEN
  CONV_TAC(LAND_CONV(RATOR_CONV(RAND_CONV NUMSEG_CONV))) THEN
  SUBGOAL_THEN
   `ring_mul r ((m1:A^2^2)$i$1) ((m2:A^2^2)$1$j) IN ring_carrier r /\
    ring_mul r (m1$i$2) (m2$2$j) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; ARITH_EQ; RING_SUM_SING]);;

let RING_MATRIX_2 = prove
 (`!r (m:A^2^2).
        ring_matrix r m <=>
        m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
        m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC;
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

let RING_MATRIX_ADD_SYM = prove
 (`!r (m1:A^N^M) m2.
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_add r m1 m2 = ring_matrix_add r m2 m1`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_ADD_COMPONENT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[]);;

let RING_MATRIX_MUL_SCALAR_0 = prove
 (`!r (m:A^N^N).
        ring_matrix r m
        ==> ring_matrix_mul r m (ring_matrix_scalar r (ring_0 r)) =
            ring_matrix_scalar r (ring_0 r) /\
            ring_matrix_mul r (ring_matrix_scalar r (ring_0 r)) m =
            ring_matrix_scalar r (ring_0 r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_0] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_SCALAR_COMPONENT; COND_ID] THEN
  SIMP_TAC[RING_MUL_LZERO]);;

let RING_MATRIX_COCYCLE_CONJ_2 = prove
 (`!(r:A ring) (F1:A^2^2) (F2:A^2^2) (L1:A^2^2) (L2:A^2^2) (T1:A^2^2).
     ring_matrix r F1 /\ ring_matrix r F2 /\ ring_matrix r L1 /\
     ring_matrix r L2 /\ ring_matrix r T1 /\
     ring_matrix_add r (ring_matrix_mul r F1 L2) (ring_matrix_mul r L1 F2) =
     ring_matrix_scalar r (ring_0 r)
     ==> ring_matrix_add r (ring_matrix_mul r F1 L2)
           (ring_matrix_mul r
             (ring_matrix_add r (ring_matrix_mul r F1 T1) L1) F2) =
         ring_matrix_mul r (ring_matrix_mul r F1 T1) F2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix r
      (ring_matrix_add r (ring_matrix_mul r (F1:A^2^2) (T1:A^2^2)) (L1:A^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_ADD THEN ASM_REWRITE_TAC[RING_MATRIX_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_COMPONENT_2;
               RING_MATRIX_MUL; DIMINDEX_2; ARITH;
               RING_MATRIX_SCALAR_COMPONENT; COND_ID] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MATRIX_2]) THEN
  RING_TAC);;

let RING_SUM_1_3 = prove
 (`!r (f:num->A).
        f 1 IN ring_carrier r /\ f 2 IN ring_carrier r /\
        f 3 IN ring_carrier r
        ==> ring_sum r (1..3) f = ring_add r (f 1) (ring_add r (f 2) (f 3))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NUMSEG_CONV `1..3`] THEN
  SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_ADD_RZERO]);;

let RING_DET_NUMSEG_3 = prove
 (`!r (f:num->num->A).
        (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
               ==> f i j IN ring_carrier r)
        ==> ring_det r (1..3) f =
            ring_sub r
             (ring_add r (ring_mul r (f 1 1) (ring_mul r (f 2 2) (f 3 3)))
               (ring_add r (ring_mul r (f 1 2) (ring_mul r (f 2 3) (f 3 1)))
                           (ring_mul r (f 1 3) (ring_mul r (f 2 1) (f 3 2)))))
             (ring_add r (ring_mul r (f 1 3) (ring_mul r (f 2 2) (f 3 1)))
               (ring_add r (ring_mul r (f 1 2) (ring_mul r (f 2 1) (f 3 3)))
                           (ring_mul r (f 1 1) (ring_mul r (f 2 3) (f 3 2)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `f 1 1 IN ring_carrier r /\ f 1 2 IN ring_carrier r /\
    f 1 3 IN ring_carrier r /\ f 2 1 IN ring_carrier r /\
    f 2 2 IN ring_carrier r /\ f 2 3 IN ring_carrier r /\
    f 3 1 IN ring_carrier r /\ f 3 2 IN ring_carrier r /\
    (f:num->num->A) 3 3 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1..3 = 1 INSERT {2,3}` SUBST1_TAC THENL
   [REWRITE_TAC[NUMSEG_CONV `1..3`]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{2,3}`; `f:num->num->A`; `1`]
                RING_DET_LAPLACE_INSERT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
                ARITH_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM(NUMSEG_CONV `1..3`)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_3 o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SIGN; RING_DET]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SIGN_SWAP; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_DET_PAIR; swap; ARITH_EQ] THEN
  RING_TAC);;

(* The group part of the families: a function f from an inertia subgroup     *)
(* isub into a ring R, additive on isub, with p^k = 0 in R.                  *)
(* Then f(t) is a multiple of f(gm) when t = gm^j x^(p^k) w^(p^k) (hgen),    *)
(* and f(sg t sg^-1) = q f(t) when w^(p^k) = sg t sg^-1 (t^q)^-1.            *)

let INERTIA_ADDITIVE_FUNCTION = prove
 (`!(G:E group) (R:A ring) isub sg gm p q k (f:E->A).
     isub subgroup_of G /\ sg IN group_carrier G /\ gm IN isub /\
     ring_of_num R (p EXP k) = ring_0 R /\
     (!t. t IN isub
          ==> ?w. w IN isub /\
                  group_pow G w (p EXP k) =
                  group_mul G (group_mul G (group_mul G sg t) (group_inv G sg))
                              (group_inv G (group_pow G t q))) /\
     (!t. t IN isub
          ==> ?j x w. x IN isub /\ w IN isub /\
                      t = group_mul G (group_mul G (group_pow G gm j)
                                                   (group_pow G x (p EXP k)))
                                      (group_pow G w (p EXP k))) /\
     (!t. t IN isub ==> f t IN ring_carrier R) /\
     (!x y. x IN isub /\ y IN isub
            ==> f (group_mul G x y) = ring_add R (f x) (f y))
     ==> (!t. t IN isub ==> ?j. f t = ring_mul R (ring_of_num R j) (f gm)) /\
         (!t. t IN isub
              ==> group_mul G (group_mul G sg t) (group_inv G sg) IN isub /\
                  f (group_mul G (group_mul G sg t) (group_inv G sg)) =
                  ring_mul R (ring_of_num R q) (f t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `isub SUBSET group_carrier (G:E group) /\
    (!x y. x IN isub /\ y IN isub ==> group_mul G x y IN isub) /\
    group_id G IN isub /\
    (!x n. x IN isub ==> group_pow G x n IN isub)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[subgroup_of]; ASM_MESON_TAC[IN_SUBGROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:E->A) (group_id G) = ring_0 R` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`group_id G:E`; `group_id G:E`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_add (R:A ring)`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (group_id G) (group_id G) = group_id (G:E group)`
    SUBST1_TAC THENL [SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) a. a IN ring_carrier r ==> a = ring_add r a a ==> a = ring_0
       r`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t n. t IN isub
          ==> (f:E->A) (group_pow G t n) = ring_mul R (ring_of_num R n) (f t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[group_pow; ring_of_num; RING_MUL_LZERO]; ALL_TAC] THEN
    REWRITE_TAC[group_pow; ring_of_num] THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term ((=) `ring_add (R:A ring)`)) (concl th) &&
         can (find_term ((=) `group_mul (G:E group)`)) (concl th)
      then MP_TAC(SPECL [`t:E`; `group_pow G (t:E) n`] th)
      else failwith "no") THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) a n. a IN ring_carrier r /\ n IN ring_carrier r
        ==> ring_add r a (ring_mul r n a) =
            ring_mul r (ring_add r n (ring_1 r)) a`) THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN isub ==> (f:E->A) (group_pow G w (p EXP k)) = ring_0 R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:E` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:E` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `gm:E`)) (concl th) &&
      can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `x:E`
      (X_CHOOSE_THEN `w:E` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `j:num` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `t:E`)) THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `t:E` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:E` o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th) &&
    can (find_term ((=) `p EXP k`)) (concl th) &&
    not (can (find_term ((=) `gm:E`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:E` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t:E) IN group_carrier G /\ (w:E) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `isub SUBSET group_carrier (G:E group)`) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_mul G sg t) (group_inv G sg) =
    group_mul G (group_pow G w (p EXP k)) (group_pow G (t:E) q)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `p EXP k`)) (lhs(concl th)))) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(prove
     (`!G (u:E) v. u IN group_carrier G /\ v IN group_carrier G
                  ==> group_mul G (group_mul G u (group_inv G v)) v = u`,
      SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID])) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL; RING_OF_NUM]);;

(* The conjugation by Fr on trace-zero matrices X = [[s,t],[u,-s]]:          *)
(* Fr X adj(Fr) has entries T (s,t,u) for a 3x3 matrix T in the entries of   *)
(* Fr. With Fr Fr' = 1 and det Fr = q, Fr X Fr' = q X gives T (s,t,u) = q^2  *)
(* (s,t,u) (CONJ_ADJUGATE_TRACE_ZERO_IDENTITY), and det(T - q^2 I) = q^3     *)
(* (q-1) (a^2-(q+1)^2) for a the trace (RING_DET_CONJ_ADJUGATE_SUB_SQ).      *)

let CONJ_ADJUGATE_TRACE_ZERO_IDENTITY = prove
 (`!(r:A ring) p11 p12 p21 p22 g11 g12 g21 g22 qn x11 x12 x21 x22.
      p11 IN ring_carrier r /\ p12 IN ring_carrier r /\
      p21 IN ring_carrier r /\ p22 IN ring_carrier r /\
      g11 IN ring_carrier r /\ g12 IN ring_carrier r /\
      g21 IN ring_carrier r /\ g22 IN ring_carrier r /\
      qn IN ring_carrier r /\ x11 IN ring_carrier r /\
      x12 IN ring_carrier r /\ x21 IN ring_carrier r /\
      x22 IN ring_carrier r /\
      ring_add r (ring_mul r p11 g11) (ring_mul r p12 g21) = ring_1 r /\
      ring_add r (ring_mul r p11 g12) (ring_mul r p12 g22) = ring_0 r /\
      ring_add r (ring_mul r p21 g11) (ring_mul r p22 g21) = ring_0 r /\
      ring_add r (ring_mul r p21 g12) (ring_mul r p22 g22) = ring_1 r /\
      ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21) = qn /\
      ring_add r x11 x22 = ring_0 r /\
      ring_add r
        (ring_mul r (ring_add r (ring_mul r p11 x11) (ring_mul r p12 x21)) g11)
        (ring_mul r (ring_add r (ring_mul r p11 x12) (ring_mul r p12 x22)) g21)
          =
      ring_mul r qn x11 /\
      ring_add r
        (ring_mul r (ring_add r (ring_mul r p11 x11) (ring_mul r p12 x21)) g12)
        (ring_mul r (ring_add r (ring_mul r p11 x12) (ring_mul r p12 x22)) g22)
          =
      ring_mul r qn x12 /\
      ring_add r
        (ring_mul r (ring_add r (ring_mul r p21 x11) (ring_mul r p22 x21)) g11)
        (ring_mul r (ring_add r (ring_mul r p21 x12) (ring_mul r p22 x22)) g21)
          =
      ring_mul r qn x21
      ==> ring_add r
            (ring_mul r (ring_add r (ring_mul r p11 p22) (ring_mul r p12 p21))
                        x11)
            (ring_add r (ring_mul r (ring_neg r (ring_mul r p11 p21)) x12)
                        (ring_mul r (ring_mul r p12 p22) x21)) =
          ring_mul r (ring_pow r qn 2) x11 /\
          ring_add r
            (ring_mul r (ring_neg r (ring_mul r (ring_of_num r 2)
                                       (ring_mul r p11 p12))) x11)
            (ring_add r (ring_mul r (ring_pow r p11 2) x12)
                        (ring_mul r (ring_neg r (ring_pow r p12 2)) x21)) =
          ring_mul r (ring_pow r qn 2) x12 /\
          ring_add r
            (ring_mul r (ring_mul r (ring_of_num r 2) (ring_mul r p22 p21)) x11)
            (ring_add r (ring_mul r (ring_neg r (ring_pow r p21 2)) x12)
                        (ring_mul r (ring_pow r p22 2) x21)) =
          ring_mul r (ring_pow r qn 2) x21`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p22 = ring_mul r qn g11 /\ p12 = ring_neg r (ring_mul r qn g12) /\
    p21 = ring_neg r (ring_mul r qn g21) /\ p11 = ring_mul r qn g22 /\
    x22 = ring_neg r (x11:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      not(can (find_term ((=) `x12:A`)) (concl th)) &&
      not(can (find_term ((=) `x21:A`)) (concl th))))) THEN
    W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = v)))
    [`p22:A`; `p12:A`; `p21:A`; `p11:A`; `x22:A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_mul r qn (x11:A)`));
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_mul r qn (x12:A)`));
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_mul r qn (x21:A)`))] THEN
  W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[]);;

let RING_DET_CONJ_ADJUGATE_SUB_SQ = prove
 (`!(r:A ring) f11 f12 f21 f22 q a.
     f11 IN ring_carrier r /\ f12 IN ring_carrier r /\
     f21 IN ring_carrier r /\ f22 IN ring_carrier r /\
     ring_sub r (ring_mul r f11 f22) (ring_mul r f12 f21) = q /\
     ring_add r f11 f22 = a
     ==> ring_det r (1..3)
          (\i j. if i = 1 then
                   (if j = 1
                    then ring_sub r (ring_add r (ring_mul r f11 f22)
                                                (ring_mul r f12 f21))
                                    (ring_pow r q 2)
                    else if j = 2
                    then ring_neg r (ring_mul r (ring_of_num r 2)
                                               (ring_mul r f11 f12))
                    else ring_mul r (ring_of_num r 2) (ring_mul r f22 f21))
                 else if i = 2 then
                   (if j = 1 then ring_neg r (ring_mul r f11 f21)
                    else if j = 2
                    then ring_sub r (ring_pow r f11 2) (ring_pow r q 2)
                    else ring_neg r (ring_pow r f21 2))
                 else
                   (if j = 1 then ring_mul r f12 f22
                    else if j = 2 then ring_neg r (ring_pow r f12 2)
                    else ring_sub r (ring_pow r f22 2) (ring_pow r q 2))) =
         ring_mul r (ring_pow r q 3)
          (ring_mul r (ring_sub r q (ring_1 r))
            (ring_sub r (ring_pow r a 2)
               (ring_pow r (ring_add r q (ring_1 r)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = v)))
    [`q:A`; `a:A`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_NUMSEG_3 o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN
    REPEAT COND_CASES_TAC THEN
    REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RING_ADD ORELSE
           MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
           MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_POW ORELSE
           MATCH_ACCEPT_TAC RING_OF_NUM ORELSE MATCH_ACCEPT_TAC RING_1) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_EQ] THEN
  RING_TAC);;

(* MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE.                               *)
(* O = l is a local PID that is not a field, with maximal ideal m, and Rk =  *)
(* l/m^k. lam assigns to x in the l-module H and g in G a 2x2 matrix over    *)
(* Rk, additively and l-linearly in x; on isub it is additive in g,          *)
(* conjugation by sg acts through Fr, Fr' (2x2 over O with Fr Fr' = 1, trace *)
(* a, det q a unit), and the trace vanishes. If K contains every x with lam  *)
(* x = 0 on isub, then H/K has length at most that of O/(d), d =             *)
(* (q-1)(a^2-(q+1)^2).                                                       *)
(* Here d is nonzero and finiteness is a conclusion. Proof: x |-> (X11, X12, *)
(* X21) for X = lam x gm maps H into the kernel of S = T - q^2 I acting on   *)
(* Rk^3 (ring_vector_group with scalars restricted along the coset map),     *)
(* with kernel inside K (hgen, trace zero and p^k = 0); then                 *)
(* MODULE_LENGTH_QUOTIENT_LE_KERNEL and MODULE_LENGTH_KERNEL_LE_DET          *)
(* (numcrit.ml), with det S = q^3 d and q^3 a unit.                          *)

let MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE = prove
 (`!(l:L ring) m (G:E group) isub sg gm p q k (Fr:L^2^2) (Fr':L^2^2) a
    (H:B group) (e:L->B->B) (lam:B->E->(L->bool)^2^2) K.
     PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
     isub subgroup_of G /\ sg IN group_carrier G /\ gm IN isub /\
     ring_of_num l p IN m /\
     (!t. t IN isub
          ==> ?w. w IN isub /\
                  group_pow G w (p EXP k) =
                  group_mul G (group_mul G (group_mul G sg t) (group_inv G sg))
                              (group_inv G (group_pow G t q))) /\
     (!t. t IN isub
          ==> ?j x w. x IN isub /\ w IN isub /\
                      t = group_mul G (group_mul G (group_pow G gm j)
                                                   (group_pow G x (p EXP k)))
                                      (group_pow G w (p EXP k))) /\
     ring_matrix l Fr /\ ring_matrix l Fr' /\
     ring_matrix_mul l Fr Fr' = ring_matrix_1 l /\
     ring_matrix_trace l Fr = a /\
     ring_matrix_det l Fr = ring_of_num l q /\
     ring_unit l (ring_of_num l q) /\
     module l (H,e) /\
     (!x g. x IN group_carrier H /\ g IN group_carrier G
            ==> ring_matrix (quotient_ring l (ideal_pow l m k)) (lam x g)) /\
     (!x y g. x IN group_carrier H /\ y IN group_carrier H /\
              g IN group_carrier G
              ==> lam (group_mul H x y) g =
                  ring_matrix_add (quotient_ring l (ideal_pow l m k))
                    (lam x g) (lam y g)) /\
     (!c x g. c IN ring_carrier l /\ x IN group_carrier H /\
              g IN group_carrier G
              ==> lam (e c x) g =
                  ring_matrix_mul (quotient_ring l (ideal_pow l m k))
                    (ring_matrix_scalar (quotient_ring l (ideal_pow l m k))
                       (ring_coset l (ideal_pow l m k) c))
                    (lam x g)) /\
     (!x s t. x IN group_carrier H /\ s IN isub /\ t IN isub
              ==> lam x (group_mul G s t) =
                  ring_matrix_add (quotient_ring l (ideal_pow l m k))
                    (lam x s) (lam x t)) /\
     (!x t. x IN group_carrier H /\ t IN isub
            ==> lam x (group_mul G (group_mul G sg t) (group_inv G sg)) =
                ring_matrix_mul (quotient_ring l (ideal_pow l m k))
                  (ring_matrix_mul (quotient_ring l (ideal_pow l m k))
                     (ring_matrix_map (ring_coset l (ideal_pow l m k)) Fr)
                     (lam x t))
                  (ring_matrix_map (ring_coset l (ideal_pow l m k)) Fr')) /\
     (!x t. x IN group_carrier H /\ t IN isub
            ==> ring_matrix_trace (quotient_ring l (ideal_pow l m k))
                  (lam x t) =
                ring_0 (quotient_ring l (ideal_pow l m k))) /\
     submodule l (H,e) K /\
     (!x. x IN group_carrier H /\
          (!t. t IN isub
               ==> lam x t =
                   ring_matrix_scalar (quotient_ring l (ideal_pow l m k))
                     (ring_0 (quotient_ring l (ideal_pow l m k))))
          ==> x IN K) /\
     ~(ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
         (ring_sub l (ring_pow l a 2)
            (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2)) =
       ring_0 l)
     ==> finite_length_module l (quotient_module (H,e) K) /\
         module_length l (quotient_module (H,e) K) <=
         module_length l
           (quotient_module (ring_module l)
              (ideal_generated l
                 {ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
                    (ring_sub l (ring_pow l a 2)
                       (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l))
                          2))}))`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `J = ideal_pow (l:L ring) m k` THEN
  ABBREV_TAC `R = quotient_ring (l:L ring) J` THEN
  SUBGOAL_THEN
   `integral_domain(l:L ring) /\ ring_ideal l J /\ ring_ideal l m /\
    ring_homomorphism(l,R) (ring_coset (l:L ring) J)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PID]) THEN SIMP_TAC[];
      EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "R" THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_length_module l (quotient_module (ring_module l)
    (J:L->bool))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `?w:L. w IN ring_carrier l /\ ideal_generated l {w} = m`
    (X_CHOOSE_THEN `w:L` STRIP_ASSUME_TAC) THENL
     [FIRST_ASSUM(MP_TAC o SPEC `m:L->bool` o CONJUNCT2 o
        GEN_REWRITE_RULE I [PID]) THEN
      ASM_SIMP_TAC[principal_ideal];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:L = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~field(l:L ring)` THEN REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
      SUBGOAL_THEN `{ring_0 l} = (m:L->bool)` (fun th -> ASM_REWRITE_TAC[th])
        THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
      ASM_REWRITE_TAC[IDEAL_GENERATED_0];
      ALL_TAC] THEN
    EXPAND_TAC "J" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `m:L->bool`)) THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL] THEN
    MATCH_MP_TAC PID_LOCAL_QUOTIENT_RING_FINITE_LENGTH THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num R (p EXP k) = ring_0 (R:(L->bool)ring)` ASSUME_TAC
    THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism(l,R) (ring_coset (l:L ring) J)`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM o SPEC `p EXP k`) THEN
    EXPAND_TAC "R" THEN
    SIMP_TAC[QUOTIENT_RING_0; ASSUME `ring_ideal l (J:L->bool)`] THEN
    SIMP_TAC[RING_COSET_EQ_IDEAL; ASSUME `ring_ideal l (J:L->bool)`;
      RING_OF_NUM] THEN
    REWRITE_TAC[RING_OF_NUM_EXP] THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `isub SUBSET group_carrier (G:E group) /\
    (!x y. x IN isub /\ y IN isub ==> group_mul G x y IN isub) /\
    (!x. x IN isub ==> group_inv G x IN isub) /\
    group_id G IN isub /\
    (!x n. x IN isub ==> group_pow G x n IN isub)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[subgroup_of]; ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[IN_SUBGROUP_POW]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `(Fr:L^2^2)$1$1 IN ring_carrier l /\ Fr$1$2 IN ring_carrier l /\
    Fr$2$1 IN ring_carrier l /\ Fr$2$2 IN ring_carrier l /\
    (Fr':L^2^2)$1$1 IN ring_carrier l /\ Fr'$1$2 IN ring_carrier l /\
    Fr'$2$1 IN ring_carrier l /\ Fr'$2$2 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_matrix (l:L ring) (Fr:L^2^2)`) THEN
    MP_TAC(ASSUME `ring_matrix (l:L ring) (Fr':L^2^2)`) THEN
    REWRITE_TAC[RING_MATRIX_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l ((Fr:L^2^2)$1$1) ((Fr':L^2^2)$1$1))
               (ring_mul l (Fr$1$2) (Fr'$2$1)) = ring_1 l /\
    ring_add l (ring_mul l (Fr$1$1) (Fr'$1$2))
               (ring_mul l (Fr$1$2) (Fr'$2$2)) = ring_0 l /\
    ring_add l (ring_mul l (Fr$2$1) (Fr'$1$1))
               (ring_mul l (Fr$2$2) (Fr'$2$1)) = ring_0 l /\
    ring_add l (ring_mul l (Fr$2$1) (Fr'$1$2))
               (ring_mul l (Fr$2$2) (Fr'$2$2)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `\M:L^2^2. M$1$1,M$1$2,M$2$1,M$2$2` o
      check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `ring_matrix_1 (l:L ring):L^2^2`)) THEN
    REWRITE_TAC[PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT_2; RING_MATRIX_1_COMPONENT;
                 DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l ((Fr:L^2^2)$1$1) (Fr$2$2))
               (ring_mul l (Fr$1$2) (Fr$2$1)) = ring_of_num l q /\
    ring_add l (Fr$1$1) (Fr$2$2) = a`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `ring_of_num (l:L ring) q`)) THEN
      REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
      MP_TAC(BETA_RULE(ISPECL [`l:L ring`; `\i j. (Fr:L^2^2)$i$j`]
        RING_DET_NUMSEG_2)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `a:L`)) THEN
      REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
      MP_TAC(BETA_RULE(ISPECL [`l:L ring`; `\i. (Fr:L^2^2)$i$i`]
        RING_SUM_1_2)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!t:E. t IN isub ==> t IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ASSUME `isub SUBSET group_carrier (G:E group)`) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x g. x IN group_carrier H /\ g IN group_carrier G
          ==> ((lam:B->E->(L->bool)^2^2) x g)$1$1 IN ring_carrier R /\
              (lam x g)$1$2 IN ring_carrier R /\
              (lam x g)$2$1 IN ring_carrier R /\
              (lam x g)$2$2 IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM RING_MATRIX_2] THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x i j. x IN group_carrier H /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> (!t. t IN isub
                ==> ?n. ((lam:B->E->(L->bool)^2^2) x t)$i$j =
                        ring_mul R (ring_of_num R n) ((lam x gm)$i$j)) /\
           (lam x (group_mul G (group_mul G sg gm) (group_inv G sg)))$i$j =
           ring_mul R (ring_of_num R q) ((lam x gm)$i$j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:E group`; `R:(L->bool)ring`; `isub:E->bool`; `sg:E`;
                   `gm:E`; `p:num`; `q:num`; `k:num`;
                   `\t. ((lam:B->E->(L->bool)^2^2) x t)$i$j`]
      INERTIA_ADDITIVE_FUNCTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `t:E` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_matrix R ((lam:B->E->(L->bool)^2^2) x t)` MP_TAC
        THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`y:E`; `z:E`] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2]];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `gm:E`) o
        BETA_RULE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x. x IN group_carrier H /\
        ((lam:B->E->(L->bool)^2^2) x gm)$1$1 = ring_0 R /\
        (lam x gm)$1$2 = ring_0 R /\ (lam x gm)$2$1 = ring_0 R
        ==> x IN K`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(gm:E) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `((lam:B->E->(L->bool)^2^2) x gm)$2$2 = ring_0 R`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `gm:E`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_trace"
                                 with _ -> false)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
      MP_TAC(BETA_RULE(ISPECL [`R:(L->bool)ring`;
        `\i. ((lam:B->E->(L->bool)^2^2) x gm)$i$i`] RING_SUM_1_2)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_ADD_LZERO];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_scalar"
                               with _ -> false)) (concl th) &&
      can (find_term ((=) `K:B->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:E` THEN DISCH_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[COND_ID] THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> ((lam:B->E->(L->bool)^2^2) x t)$i$j = ring_0 R`
    (fun th -> SIMP_TAC[th; ARITH]) THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `i:num`; `j:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_exists t)) (concl th) &&
      can (find_term ((=) `lam:B->E->(L->bool)^2^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `t:E` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    SUBGOAL_THEN `((lam:B->E->(L->bool)^2^2) x gm)$i$j = ring_0 R`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]];
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]];
    ALL_TAC]) THEN
  (MAP_EVERY (fun th -> ASSUME_TAC(MATCH_MP th
     (ASSUME `ring_homomorphism (l,R) (ring_coset (l:L ring) J)`)))
    [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_POW;
     RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_0;
     RING_HOMOMORPHISM_1] THEN
  SUBGOAL_THEN
   `!x:L. x IN ring_carrier l ==> ring_coset l J x IN ring_carrier R`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism (l,R) (ring_coset (l:L ring) J)`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R (ring_mul R (ring_coset l J ((Fr:L^2^2)$1$1))
                           (ring_coset l J ((Fr':L^2^2)$1$1)))
               (ring_mul R (ring_coset l J (Fr$1$2))
                           (ring_coset l J (Fr'$2$1))) = ring_1 R /\
    ring_add R (ring_mul R (ring_coset l J (Fr$1$1))
                           (ring_coset l J (Fr'$1$2)))
               (ring_mul R (ring_coset l J (Fr$1$2))
                           (ring_coset l J (Fr'$2$2))) = ring_0 R /\
    ring_add R (ring_mul R (ring_coset l J (Fr$2$1))
                           (ring_coset l J (Fr'$1$1)))
               (ring_mul R (ring_coset l J (Fr$2$2))
                           (ring_coset l J (Fr'$2$1))) = ring_0 R /\
    ring_add R (ring_mul R (ring_coset l J (Fr$2$1))
                           (ring_coset l J (Fr'$1$2)))
               (ring_mul R (ring_coset l J (Fr$2$2))
                           (ring_coset l J (Fr'$2$2))) = ring_1 R /\
    ring_sub R (ring_mul R (ring_coset l J (Fr$1$1))
                           (ring_coset l J (Fr$2$2)))
               (ring_mul R (ring_coset l J (Fr$1$2))
                           (ring_coset l J (Fr$2$1))) = ring_of_num R q`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(AP_TERM `ring_coset (l:L ring) J` th) THEN
      ASM_SIMP_TAC[RING_MUL] THEN NO_TAC);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x i j. x IN group_carrier H /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
       ==> (ring_matrix_mul R
              (ring_matrix_mul R
                 (ring_matrix_map (ring_coset l J) (Fr:L^2^2))
                 ((lam:B->E->(L->bool)^2^2) x gm))
              (ring_matrix_map (ring_coset l J) (Fr':L^2^2)))$i$j =
           ring_mul R (ring_of_num R q) ((lam x gm)$i$j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `gm:E`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_map"
                               with _ -> false)) (concl th) &&
      can (find_term ((=) `lam:B->E->(L->bool)^2^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `i:num`; `j:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_exists t)) (concl th) &&
      can (find_term ((=) `lam:B->E->(L->bool)^2^2`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `vm = \i j. if i = 1 then
                (if j = 1
                 then ring_sub l (ring_add l (ring_mul l ((Fr:L^2^2)$1$1)
                   (Fr$2$2))
                                             (ring_mul l (Fr$1$2) (Fr$2$1)))
                                 (ring_pow l (ring_of_num l q) 2)
                 else if j = 2
                 then ring_neg l (ring_mul l (ring_of_num l 2)
                                            (ring_mul l (Fr$1$1) (Fr$1$2)))
                 else ring_mul l (ring_of_num l 2) (ring_mul l (Fr$2$2)
                   (Fr$2$1)))
              else if i = 2 then
                (if j = 1 then ring_neg l (ring_mul l (Fr$1$1) (Fr$2$1))
                 else if j = 2
                 then ring_sub l (ring_pow l (Fr$1$1) 2)
                                 (ring_pow l (ring_of_num l q) 2)
                 else ring_neg l (ring_pow l (Fr$2$1) 2))
              else
                (if j = 1 then ring_mul l (Fr$1$2) (Fr$2$2)
                 else if j = 2 then ring_neg l (ring_pow l (Fr$1$2) 2)
                 else ring_sub l (ring_pow l (Fr$2$2) 2)
                                 (ring_pow l (ring_of_num l q) 2))` THEN
  SUBGOAL_THEN `!i j. (vm:num->num->L) i j IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "vm" THEN REPEAT GEN_TAC THEN BETA_TAC THEN
    REPEAT COND_CASES_TAC THEN
    REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RING_ADD ORELSE
           MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
           MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_POW ORELSE
           MATCH_ACCEPT_TAC RING_OF_NUM ORELSE MATCH_ACCEPT_TAC RING_1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det l (1..3) (vm:num->num->L) =
    ring_mul l (ring_pow l (ring_of_num l q) 3)
     (ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
        (ring_sub l (ring_pow l a 2)
           (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "vm" THEN MATCH_MP_TAC RING_DET_CONJ_ADJUGATE_SUB_SQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `(a:L) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `a:L`)) THEN
    MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
      (ring_sub l (ring_pow l a 2)
         (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2))
    IN ring_carrier l /\
    ring_pow l (ring_of_num (l:L ring) q) 3 IN ring_carrier l /\
    ring_unit l (ring_pow l (ring_of_num (l:L ring) q) 3)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_POW] THEN CONJ_TAC THEN
    REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RING_ADD ORELSE
           MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_MUL ORELSE
           MATCH_MP_TAC RING_NEG ORELSE MATCH_MP_TAC RING_POW ORELSE
           MATCH_ACCEPT_TAC RING_OF_NUM ORELSE MATCH_ACCEPT_TAC RING_1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_det l (1..3) (vm:num->num->L) = ring_0 l) /\
    ideal_generated l {ring_det l (1..3) (vm:num->num->L)} =
    ideal_generated l
     {ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
        (ring_sub l (ring_pow l a 2)
           (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2))}`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit l (ring_pow l (ring_of_num (l:L ring) q) 3)` THEN
      REWRITE_TAC[ring_unit] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `v:L` STRIP_ASSUME_TAC)) THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
        is_eq(rand(concl th)) && rhs(rand(concl th)) = `ring_0 (l:L ring)` &&
        can (find_term ((=) `a:L`)) (concl th))) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) u v d.
          u IN ring_carrier r /\ v IN ring_carrier r /\ d IN ring_carrier r /\
          ring_mul r u v = ring_1 r /\ ring_mul r u d = ring_0 r
          ==> d = ring_0 r`) THEN
      EXISTS_TAC `ring_pow l (ring_of_num (l:L ring) q) 3` THEN
      EXISTS_TAC `v:L` THEN ASM_REWRITE_TAC[];
      W(MP_TAC o PART_MATCH (lhand o rand) IDEALS_GENERATED_SING_EQ o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_ASSOCIATES_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `module (l:L ring)
      (ring_vector_group R:((L->bool)^3)group,
       (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                         (w$i)):(L->bool)^3))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `R:(L->bool)ring`; `ring_coset (l:L ring) J`;
                   `ring_vector_group R:((L->bool)^3)group`;
                   `\a (w:(L->bool)^3). (lambda i. ring_mul R a
                     (w$i)):(L->bool)^3`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM ring_vector_module; MODULE_RING_VECTOR_MODULE];
      REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `module_homomorphism (l:L ring)
      ((ring_vector_group R:((L->bool)^3)group,
        (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                          (w$i)):(L->bool)^3)),
       (ring_vector_group R:((L->bool)^3)group,
        (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                          (w$i)):(L->bool)^3)))
      (ring_matrix_vector_mul R
        ((lambda i j. ring_coset (l:L ring) J ((vm:num->num->L) j i))
          :(L->bool)^3^3))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `R:(L->bool)ring`; `ring_coset (l:L ring) J`;
                   `ring_vector_group R:((L->bool)^3)group`;
                   `\a (w:(L->bool)^3). (lambda i. ring_mul R a
                     (w$i)):(L->bool)^3`;
                   `ring_vector_group R:((L->bool)^3)group`;
                   `\a (w:(L->bool)^3). (lambda i. ring_mul R a
                     (w$i)):(L->bool)^3`;
                   `ring_matrix_vector_mul R
                     ((lambda i j. ring_coset (l:L ring) J ((vm:num->num->L) j
                       i))
                       :(L->bool)^3^3)`]
      MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM ring_vector_module] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL THEN
      SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_3] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `module_span (l:L ring)
      (ring_vector_group R:((L->bool)^3)group,
       (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                         (w$i)):(L->bool)^3))
      (IMAGE (ring_vector_basis R) (1..3)) =
    group_carrier (ring_vector_group R:((L->bool)^3)group)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `R:(L->bool)ring`; `ring_coset (l:L ring) J`;
                   `ring_vector_module R:((L->bool)^3)group#
                      ((L->bool)->(L->bool)^3->(L->bool)^3)`;
                   `IMAGE (ring_vector_basis R:num->(L->bool)^3) (1..3)`]
      MODULE_SPAN_RING_EPIMORPHISM) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "R" THEN ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET];
      ALL_TAC] THEN
    MP_TAC(INST_TYPE [`:3`,`:N`]
      (ISPEC `R:(L->bool)ring` MODULE_SPAN_RING_VECTOR_BASIS)) THEN
    REWRITE_TAC[DIMINDEX_3] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_vector_module] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `finite_length_module (l:L ring)
      (ring_vector_group R:((L->bool)^3)group,
       (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                         (w$i)):(L->bool)^3))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `J:L->bool`]
      FINITE_LENGTH_QUOTIENT_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `prod_module (ring_additive_group R,
                    (\a x. ring_mul R (ring_coset (l:L ring) J a) x))
         (prod_module (ring_additive_group R,
                       (\a x. ring_mul R (ring_coset (l:L ring) J a) x))
                      (ring_additive_group R,
                       (\a x. ring_mul R (ring_coset (l:L ring) J a) x)))`;
      `(ring_vector_group R:((L->bool)^3)group,
        (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                          (w$i)):(L->bool)^3))`;
      `\z:(L->bool)#(L->bool)#(L->bool).
         (lambda i. if i = 1 then FST z else if i = 2 then FST(SND z)
                    else SND(SND z)):(L->bool)^3`]
      MODULE_LENGTH_EPIMORPHISM) THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_LENGTH_PROD_MODULE] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[prod_module; module_epimorphism; group_epimorphism;
                module_homomorphism; GROUP_HOMOMORPHISM] THEN
    REWRITE_TAC[PROD_GROUP; RING_ADDITIVE_GROUP; RING_VECTOR_GROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_3] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_3] THEN
      REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
      X_GEN_TAC `w:(L->bool)^3` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:L->bool` (X_CHOOSE_THEN `y:L->bool`
          (X_CHOOSE_THEN `z:L->bool` STRIP_ASSUME_TAC))) THEN
        ASM_REWRITE_TAC[] THEN
        SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_3] THEN
        REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ring_vector; DIMINDEX_3] THEN DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`(w:(L->bool)^3)$1`; `(w:(L->bool)^3)$2`; `(w:(L->bool)^3)$3`] THEN
        REPEAT CONJ_TAC THENL
         [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN
          SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL
           [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]];
          FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!j u. 1 <= u /\ u <= 3
          ==> (ring_vector_basis R j:(L->bool)^3)$u IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:(L->bool)ring`; `j:num`]
      (INST_TYPE [`:3`,`:N`; `:L->bool`,`:A`] RING_VECTOR_RING_VECTOR_BASIS))
        THEN
    REWRITE_TAC[ring_vector; DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 1..3
        ==> ring_matrix_vector_mul R
              ((lambda i j. ring_coset (l:L ring) J ((vm:num->num->L) j i))
                :(L->bool)^3^3)
              (ring_vector_basis R i) =
            group_sum (ring_vector_group R:((L->bool)^3)group) (1..3)
              (\j. (lambda u. ring_mul R (ring_coset (l:L ring) J (vm i j))
                                ((ring_vector_basis R j:(L->bool)^3)$u))
                   :(L->bool)^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3] THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_VECTOR_MUL_BASIS o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIMINDEX_3] THEN
      SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_3] THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG; DIMINDEX_3; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_3] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum R (1..3)
        (\j. if j = u then ring_coset (l:L ring) J ((vm:num->num->L) i u)
             else ring_0 R)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; IN_NUMSEG];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ring_vector_basis] THEN
      ASM_CASES_TAC `j:num = u` THENL
       [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RID];
        SUBGOAL_THEN `~(u:num = j)` (fun th -> ASM_REWRITE_TAC[th]) THENL
         [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_MUL_RZERO]]]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `finite_length_module l
      (quotient_module (ring_module l)
         (ideal_generated l {ring_det l (1..3) (vm:num->num->L)}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PID_LOCAL_QUOTIENT_RING_FINITE_LENGTH THEN
    ASM_REWRITE_TAC[RING_DET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `ring_vector_group R:((L->bool)^3)group`;
    `\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                      (w$i)):(L->bool)^3`;
    `ring_matrix_vector_mul R
       ((lambda i j. ring_coset (l:L ring) J ((vm:num->num->L) j i))
          :(L->bool)^3^3)`;
    `1..3`; `ring_vector_basis R:num->(L->bool)^3`; `vm:num->num->L`]
    MODULE_LENGTH_KERNEL_LE_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM;
                RING_VECTOR_RING_VECTOR_BASIS];
    STRIP_TAC]) THEN
  (SUBGOAL_THEN
   `ring_matrix R (ring_matrix_map (ring_coset (l:L ring) J) (Fr:L^2^2)) /\
    ring_matrix R (ring_matrix_map (ring_coset (l:L ring) J) (Fr':L^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x. x IN group_carrier H
        ==> (lambda i. if i = 1 then ((lam:B->E->(L->bool)^2^2) x gm)$1$1
                       else if i = 2 then (lam x gm)$1$2
                       else (lam x gm)$2$1):(L->bool)^3 IN
            group_kernel (ring_vector_group R:((L->bool)^3)group,
                          ring_vector_group R)
              (ring_matrix_vector_mul R
                ((lambda i j. ring_coset (l:L ring) J ((vm:num->num->L) j i))
                   :(L->bool)^3^3))`
  ASSUME_TAC THENL
   [(X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(gm:E) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R ((lam:B->E->(L->bool)^2^2) x gm) /\
      (lam x gm)$1$1 IN ring_carrier R /\ (lam x gm)$1$2 IN ring_carrier R /\
      (lam x gm)$2$1 IN ring_carrier R /\ (lam x gm)$2$2 IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add R (((lam:B->E->(L->bool)^2^2) x gm)$1$1) ((lam x gm)$2$2) =
      ring_0 R`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `gm:E`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_trace"
                                 with _ -> false)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
      MP_TAC(BETA_RULE(ISPECL [`R:(L->bool)ring`;
        `\i. ((lam:B->E->(L->bool)^2^2) x gm)$i$i`] RING_SUM_1_2)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun (i,j) ->
      FIRST_ASSUM(MP_TAC o SPECL [`x:B`; i; j] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_map"
                                 with _ -> false)) (concl th) &&
        not (can (find_term (fun t -> try fst(dest_const t) = "group_inv"
                                      with _ -> false)) (concl th)))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
      SIMP_TAC[RING_MATRIX_MUL_COMPONENT_2; RING_MATRIX_MUL; DIMINDEX_2; ARITH;
               ASSUME `ring_matrix R ((lam:B->E->(L->bool)^2^2) x gm)`;
               ASSUME `ring_matrix R (ring_matrix_map (ring_coset (l:L ring) J)
                                        (Fr:L^2^2))`;
               ASSUME `ring_matrix R (ring_matrix_map (ring_coset (l:L ring) J)
                                        (Fr':L^2^2))`] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      DISCH_TAC)
     [`1`,`1`; `1`,`2`; `2`,`1`]) THEN
    (MP_TAC(ISPECL [`R:(L->bool)ring`;
                 `ring_coset (l:L ring) J ((Fr:L^2^2)$1$1)`;
                 `ring_coset (l:L ring) J ((Fr:L^2^2)$1$2)`;
                 `ring_coset (l:L ring) J ((Fr:L^2^2)$2$1)`;
                 `ring_coset (l:L ring) J ((Fr:L^2^2)$2$2)`;
                 `ring_coset (l:L ring) J ((Fr':L^2^2)$1$1)`;
                 `ring_coset (l:L ring) J ((Fr':L^2^2)$1$2)`;
                 `ring_coset (l:L ring) J ((Fr':L^2^2)$2$1)`;
                 `ring_coset (l:L ring) J ((Fr':L^2^2)$2$2)`;
                 `ring_of_num (R:(L->bool)ring) q`;
                 `((lam:B->E->(L->bool)^2^2) x gm)$1$1`;
                 `((lam:B->E->(L->bool)^2^2) x gm)$1$2`;
                 `((lam:B->E->(L->bool)^2^2) x gm)$2$1`;
                 `((lam:B->E->(L->bool)^2^2) x gm)$2$2`]
    CONJ_ADJUGATE_TRACE_ZERO_IDENTITY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_OF_NUM]; STRIP_TAC]) THEN
    (REWRITE_TAC[group_kernel; IN_ELIM_THM; RING_VECTOR_GROUP] THEN
  CONJ_TAC THENL
   [SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_3] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3;
           RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `u:num` THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_3 o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH]) THEN
    (SUBGOAL_THEN `u = 1 \/ u = 2 \/ u = 3` MP_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)] THEN
  EXPAND_TAC "vm" THEN REWRITE_TAC[ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_POW; RING_OF_NUM]
  THENL
   (map (fun t ->
      FIRST_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && rhs(concl th) =
        t)) THEN
      W(fun (asl,w) -> MATCH_MP_TAC(RING_RULE w)) THEN
      ASM_SIMP_TAC[RING_OF_NUM])
    [`ring_mul R (ring_pow R (ring_of_num (R:(L->bool)ring) q) 2)
        (((lam:B->E->(L->bool)^2^2) x gm)$1$1)`;
     `ring_mul R (ring_pow R (ring_of_num (R:(L->bool)ring) q) 2)
        (((lam:B->E->(L->bool)^2^2) x gm)$1$2)`;
     `ring_mul R (ring_pow R (ring_of_num (R:(L->bool)ring) q) 2)
        (((lam:B->E->(L->bool)^2^2) x gm)$2$1)`]));
    ALL_TAC]) THEN
  (ABBREV_TAC
   `KER = group_kernel (ring_vector_group R:((L->bool)^3)group,
                        ring_vector_group R)
            (ring_matrix_vector_mul R
              ((lambda i j. ring_coset (l:L ring) J ((vm:num->num->L) j i))
                 :(L->bool)^3^3))` THEN
  SUBGOAL_THEN
   `submodule (l:L ring)
      (ring_vector_group R:((L->bool)^3)group,
       (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                         (w$i)):(L->bool)^3))
      KER /\
    KER subgroup_of (ring_vector_group R:((L->bool)^3)group) /\
    module (l:L ring)
      (subgroup_generated (ring_vector_group R:((L->bool)^3)group) KER,
       (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                         (w$i)):(L->bool)^3))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
     [EXPAND_TAC "KER" THEN MATCH_MP_TAC SUBMODULE_GROUP_KERNEL THEN
      EXISTS_TAC
       `\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                         (w$i)):(L->bool)^3` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL
         [`l:L ring`; `ring_vector_group R:((L->bool)^3)group`;
          `\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                            (w$i)):(L->bool)^3`]
         SUBMODULE_IMP_SUBGROUP) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `module_homomorphism (l:L ring)
      ((H:B group,(e:L->B->B)),
       (subgroup_generated (ring_vector_group R:((L->bool)^3)group) KER,
        (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                          (w$i)):(L->bool)^3)))
      (\x. (lambda i. if i = 1 then ((lam:B->E->(L->bool)^2^2) x gm)$1$1
                      else if i = 2 then (lam x gm)$1$2
                      else (lam x gm)$2$1):(L->bool)^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM; GSYM CONJ_ASSOC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(gm:E) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_VECTOR_GROUP] THEN
      SUBGOAL_THEN
       `ring_matrix R ((lam:B->E->(L->bool)^2^2) x gm) /\
        ring_matrix R (lam y gm)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2; ARITH] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`c:L`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(gm:E) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix R ((lam:B->E->(L->bool)^2^2) x gm) /\
        ring_coset (l:L ring) J c IN ring_carrier R`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
   [`l:L ring`; `H:B group`; `e:L->B->B`;
    `subgroup_generated (ring_vector_group R:((L->bool)^3)group) KER`;
    `\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                      (w$i)):(L->bool)^3`;
    `\x. (lambda i. if i = 1 then ((lam:B->E->(L->bool)^2^2) x gm)$1$1
                    else if i = 2 then (lam x gm)$1$2
                    else (lam x gm)$2$1):(L->bool)^3`;
    `K:B->bool`] MODULE_LENGTH_QUOTIENT_LE_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; SUBGROUP_GENERATED;
                RING_VECTOR_GROUP] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `K:B->bool`)) (concl th) &&
      not (can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_scalar"
                                    with _ -> false)) (concl th)) &&
      not (can (find_term (fun t -> try fst(dest_const t) = "quotient_module"
                                    with _ -> false)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `(lambda i. ring_0 R):(L->bool)^3`)) THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
                         MP_TAC(SPEC `3` th)) THEN
    REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    STRIP_TAC]) THEN
  (ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "ring_det"
                             with _ -> false)) (lhs(concl th)) &&
    can (find_term (fun t -> try fst(dest_const t) = "ideal_generated"
                             with _ -> false)) (lhs(concl th)))) THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `module_length (l:L ring)
      (subgroup_generated (ring_vector_group R:((L->bool)^3)group) KER,
       (\c (w:(L->bool)^3). (lambda i. ring_mul R (ring_coset (l:L ring) J c)
                                         (w$i)):(L->bool)^3))` THEN
  ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The Lambda calculus.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Cotangent classes. For a ring b with a point x : b -> l and a section h   *)
(* of x, the class delta r of r - h(x r) in I/I^2 (I = ker x) is a           *)
(* derivation: delta(r s) = x(r) delta(s) + x(s) delta(r)                    *)
(* (COTANGENT_CLASS_MUL), delta is additive (COTANGENT_CLASS_ADD) and kills  *)
(* h(l) (COTANGENT_CLASS_CONST). A module map ph from the cotangent module   *)
(* to l/j turns delta into a derivation into the ring l/j                    *)
(* (COTANGENT_CLASS_FUNCTIONAL_DERIVATION); QUOTIENT_RING_MODULE_OPERATIONS  *)
(* of Library/modules.ml identifies the operations of quotient_module        *)
(* (ring_module l) j with those of quotient_ring l j on cosets.              *)

let COTANGENT_CLASS_MUL = prove
 (`!(l:L ring) (b:B ring) h x r s.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\
     r IN ring_carrier b /\ s IN ring_carrier b
     ==> ring_sub b r (h(x r)) IN ring_kernel(b,l) x /\
         right_coset
           (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
           (ideal_pow b (ring_kernel(b,l) x) 2)
           (ring_sub b (ring_mul b r s) (h(x(ring_mul b r s)))) =
         group_mul (FST(cotangent_module l (b,h) x))
          (SND(cotangent_module l (b,h) x) (x r)
            (right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b s (h(x s)))))
          (SND(cotangent_module l (b,h) x) (x s)
            (right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b r (h(x r)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier (b:B ring)
          ==> ring_sub b y ((h:L->B)(x y)) IN ring_kernel(b,(l:L ring)) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(x:B->L) y IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:L->B) (x(y:B)) IN ring_carrier b` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(b,l) (x:B->L)`)] THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B->L) r IN ring_carrier l /\ x s IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:L->B)((x:B->L) r) IN ring_carrier b /\ h(x s) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:L->B)((x:B->L)(ring_mul b r s)) = ring_mul b (h(x r)) (h(x s))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(b,l) (x:B->L)`)] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(l,b) (h:L->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal b (ring_kernel(b,l) (x:B->L)) /\
    ring_kernel(b,l) x SUBSET ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; RING_KERNEL_SUBSET_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub b r ((h:L->B)((x:B->L) r)) IN ring_kernel(b,l) x /\
    ring_sub b s (h(x s)) IN ring_kernel(b,l) x /\
    ring_sub b (ring_mul b r s) (ring_mul b (h(x r)) (h(x s))) IN
      ring_kernel(b,l) x /\
    ring_mul b (h(x r)) (ring_sub b s (h(x s))) IN ring_kernel(b,l) x /\
    ring_mul b (h(x s)) (ring_sub b r (h(x r))) IN ring_kernel(b,l) x`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        is_comb(lhs(concl th)) && rator(lhs(concl th)) = `h:L->B`)) THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_sub (b:B ring) (ring_mul b r s)
       (ring_mul b ((h:L->B)((x:B->L) r)) (h(x s)))`;
    `ring_add (b:B ring)
       (ring_mul b ((h:L->B)((x:B->L) r)) (ring_sub b s (h(x s))))
       (ring_mul b (h(x s)) (ring_sub b r (h(x r))))`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term
             (fun t -> try fst(dest_const t) = "ring_sub" with _ -> false))
        (concl th) &&
      can (find_term
             (fun t -> try fst(dest_const t) = "right_coset" with _ -> false))
        (concl th) &&
      not (can (find_term (fun t -> try fst(dest_const t) =
                           "group_mul" with _ -> false))
        (concl th)) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (b:B ring)
      (ring_sub b (ring_mul b r s) (ring_mul b ((h:L->B)((x:B->L) r)) (h(x s))))
      (ring_add b (ring_mul b (h(x r)) (ring_sub b s (h(x s))))
                  (ring_mul b (h(x s)) (ring_sub b r (h(x r))))) =
    ring_mul b (ring_sub b r (h(x r))) (ring_sub b s (h(x s)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!(b:B ring) r s u v.
        r IN ring_carrier b /\ s IN ring_carrier b /\
        u IN ring_carrier b /\ v IN ring_carrier b
        ==> ring_sub b (ring_sub b (ring_mul b r s) (ring_mul b u v))
              (ring_add b (ring_mul b u (ring_sub b s v))
                          (ring_mul b v (ring_sub b r u))) =
            ring_mul b (ring_sub b r u) (ring_sub b s v)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:B ring`; `ring_kernel(b,l) (x:B->L)`;
                 `ring_sub b r ((h:L->B)((x:B->L) r))`;
                 `ring_sub b s ((h:L->B)((x:B->L) s))`; `1`; `1`]
    RING_MUL_IN_IDEAL_POW) THEN
  ASM_SIMP_TAC[IDEAL_POW_1; ARITH]);;

let COTANGENT_CLASS_ADD = prove
 (`!(l:L ring) (b:B ring) h x r s.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\
     r IN ring_carrier b /\ s IN ring_carrier b
     ==> right_coset
           (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
           (ideal_pow b (ring_kernel(b,l) x) 2)
           (ring_sub b (ring_add b r s) (h(x(ring_add b r s)))) =
         group_mul (FST(cotangent_module l (b,h) x))
          (right_coset
            (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
            (ideal_pow b (ring_kernel(b,l) x) 2)
            (ring_sub b r (h(x r))))
          (right_coset
            (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
            (ideal_pow b (ring_kernel(b,l) x) 2)
            (ring_sub b s (h(x s))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `r:B`; `s:B`]
    COTANGENT_CLASS_MUL) THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `s:B`; `r:B`]
    COTANGENT_CLASS_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `(x:B->L) r IN ring_carrier l /\ x s IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:L->B)((x:B->L) r) IN ring_carrier b /\ h(x s) IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
    (ASSUME `ring_homomorphism(b,l) (x:B->L)`)] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
    (ASSUME `ring_homomorphism(l,b) (h:L->B)`)] THEN
  MATCH_MP_TAC(RING_RULE
   `!(b:B ring) r s u v.
      r IN ring_carrier b /\ s IN ring_carrier b /\
      u IN ring_carrier b /\ v IN ring_carrier b
      ==> ring_sub b (ring_add b r s) (ring_add b u v) =
          ring_add b (ring_sub b r u) (ring_sub b s v)`) THEN
  ASM_REWRITE_TAC[]);;

let COTANGENT_CLASS_CONST = prove
 (`!(l:L ring) (b:B ring) h x c.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ c IN ring_carrier l
     ==> right_coset
           (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
           (ideal_pow b (ring_kernel(b,l) x) 2)
           (ring_sub b (h c) (h(x(h c)))) =
         group_id(FST(cotangent_module l (b,h) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(h:L->B) c IN ring_carrier b` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_REFL] THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`]
    COTANGENT_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_0(b:B ring)` o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
    can (find_term
           (fun t -> try fst(dest_const t) = "right_coset" with _ -> false))
      (concl th))) THEN
  SUBGOAL_THEN `ring_0(b:B ring) IN ring_kernel(b,(l:L ring)) x /\
                ring_0 b IN ideal_pow b (ring_kernel(b,l) x) 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL];
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_RING_KERNEL]];
    ASM_REWRITE_TAC[]]);;

let COTANGENT_CLASS_FUNCTIONAL_DERIVATION = prove
 (`!(l:L ring) (b:B ring) h x j ph.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ ring_ideal l j /\
     module_homomorphism l
       (cotangent_module l (b,h) x,quotient_module (ring_module l) j) ph
     ==> (!r. r IN ring_carrier b
              ==> ph(right_coset
                      (subgroup_generated (ring_additive_group b)
                                          (ring_kernel(b,l) x))
                      (ideal_pow b (ring_kernel(b,l) x) 2)
                      (ring_sub b r (h(x r)))) IN
                  ring_carrier(quotient_ring l j)) /\
         (!r s. r IN ring_carrier b /\ s IN ring_carrier b
                ==> ph(right_coset
                        (subgroup_generated (ring_additive_group b)
                                            (ring_kernel(b,l) x))
                        (ideal_pow b (ring_kernel(b,l) x) 2)
                        (ring_sub b (ring_mul b r s) (h(x(ring_mul b r s))))) =
                    ring_add (quotient_ring l j)
                     (ring_mul (quotient_ring l j) (ring_coset l j (x r))
                        (ph(right_coset
                             (subgroup_generated (ring_additive_group b)
                                                 (ring_kernel(b,l) x))
                             (ideal_pow b (ring_kernel(b,l) x) 2)
                             (ring_sub b s (h(x s))))))
                     (ring_mul (quotient_ring l j) (ring_coset l j (x s))
                        (ph(right_coset
                             (subgroup_generated (ring_additive_group b)
                                                 (ring_kernel(b,l) x))
                             (ideal_pow b (ring_kernel(b,l) x) 2)
                             (ring_sub b r (h(x r))))))) /\
         (!r s. r IN ring_carrier b /\ s IN ring_carrier b
                ==> ph(right_coset
                        (subgroup_generated (ring_additive_group b)
                                            (ring_kernel(b,l) x))
                        (ideal_pow b (ring_kernel(b,l) x) 2)
                        (ring_sub b (ring_add b r s) (h(x(ring_add b r s))))) =
                    ring_add (quotient_ring l j)
                     (ph(right_coset
                          (subgroup_generated (ring_additive_group b)
                                              (ring_kernel(b,l) x))
                          (ideal_pow b (ring_kernel(b,l) x) 2)
                          (ring_sub b r (h(x r)))))
                     (ph(right_coset
                          (subgroup_generated (ring_additive_group b)
                                              (ring_kernel(b,l) x))
                          (ideal_pow b (ring_kernel(b,l) x) 2)
                          (ring_sub b s (h(x s)))))) /\
         (!c. c IN ring_carrier l
              ==> ph(right_coset
                      (subgroup_generated (ring_additive_group b)
                                          (ring_kernel(b,l) x))
                      (ideal_pow b (ring_kernel(b,l) x) 2)
                      (ring_sub b (h c) (h(x(h c))))) =
                  ring_0(quotient_ring l j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `j:L->bool`] QUOTIENT_RING_MODULE_OPERATIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier b
        ==> right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b r ((h:L->B)((x:B->L) r))) IN
            group_carrier(FST(cotangent_module l (b,h) x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `r:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`]
      COTANGENT_MODULE_CLAUSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_sub b r ((h:L->B)((x:B->L) r))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `r:B`; `r:B`]
      COTANGENT_CLASS_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c r. c IN ring_carrier l /\ r IN ring_carrier b
          ==> SND(cotangent_module l (b,h) x) c
               (right_coset
                 (subgroup_generated (ring_additive_group b)
                    (ring_kernel(b,l) x))
                 (ideal_pow b (ring_kernel(b,l) x) 2)
                 (ring_sub b r ((h:L->B)((x:B->L) r)))) IN
              group_carrier(FST(cotangent_module l (b,h) x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `FST(cotangent_module l (b,h) (x:B->L))`;
                   `SND(cotangent_module l (b,h) (x:B->L))`] MODULE_SMUL) THEN
    REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_COTANGENT_MODULE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `r:B`; `s:B`]
      COTANGENT_CLASS_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    SUBGOAL_THEN `(x:B->L) r IN ring_carrier l /\ x s IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `r:B`; `s:B`]
      COTANGENT_CLASS_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `c:L`]
      COTANGENT_CLASS_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[]]);;

(* The Lambda calculus. For ph as above and a representation rho : G ->      *)
(* GL_2(b), Lambda g = (ph(delta(rho(g)_ij))) is a 2x2 matrix over l/j. The  *)
(* Leibniz rule for matrices (COTANGENT_MATRIX_LEIBNIZ_2) gives the cocycle  *)
(* rule Lambda(g g') = Fbar(g) Lambda(g') + Lambda(g) Fbar(g'), with Fbar    *)
(* the coset image of x(rho); COTANGENT_MATRIX_TRACE_2 is tr Lambda(t) =     *)
(* delta(det rho(t)) = 0 when x(rho t) = 1 and det rho(t) = 1.               *)
(* COTANGENT_REPRESENTATION_INERTIA_CLAUSES collects the clauses for isub on *)
(* which x(rho) = 1 and det rho = 1: Lambda is additive on isub, Lambda(g t  *)
(* g^-1) = Fbar(g) Lambda(t) Fbar(g^-1) and tr Lambda(t) = 0. Lambda is      *)
(* linear in ph (COTANGENT_HOM_LAMBDA_LINEAR), and                           *)
(* COTANGENT_HOM_REPRESENTATION_CLAUSES restates all this for ph in the hom  *)
(* module, in the form of the hypotheses of                                  *)
(* MODULE_LENGTH_QUOTIENT_LE_INERTIA_ADDITIVE.                               *)

let COTANGENT_MATRIX_LEIBNIZ_2 = prove
 (`!(l:L ring) (b:B ring) h x j ph (A:B^2^2) (C:B^2^2).
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ ring_ideal l j /\
     module_homomorphism l
       (cotangent_module l (b,h) x,quotient_module (ring_module l) j) ph /\
     ring_matrix b A /\ ring_matrix b C
     ==> (lambda i k. ph(right_coset
            (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
            (ideal_pow b (ring_kernel(b,l) x) 2)
            (ring_sub b ((ring_matrix_mul b A C)$i$k)
                        (h(x((ring_matrix_mul b A C)$i$k)))))):(L->bool)^2^2 =
         ring_matrix_add (quotient_ring l j)
          (ring_matrix_mul (quotient_ring l j)
             (ring_matrix_map (ring_coset l j o x) A)
             ((lambda i k. ph(right_coset
                (subgroup_generated (ring_additive_group b)
                   (ring_kernel(b,l) x))
                (ideal_pow b (ring_kernel(b,l) x) 2)
                (ring_sub b (C$i$k) (h(x(C$i$k)))))):(L->bool)^2^2))
          (ring_matrix_mul (quotient_ring l j)
             ((lambda i k. ph(right_coset
                (subgroup_generated (ring_additive_group b)
                   (ring_kernel(b,l) x))
                (ideal_pow b (ring_kernel(b,l) x) 2)
                (ring_sub b (A$i$k) (h(x(A$i$k)))))):(L->bool)^2^2)
             (ring_matrix_map (ring_coset l j o x) C))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                 `ph:(B->bool)->(L->bool)`]
                   COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(b,quotient_ring l j) (ring_coset (l:L ring) j o (x:B->L))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:L ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i k. 1 <= i /\ i <= 2 /\ 1 <= k /\ k <= 2
           ==> (A:B^2^2)$i$k IN ring_carrier b /\
               (C:B^2^2)$i$k IN ring_carrier b) /\
    ring_matrix (quotient_ring l j)
      (ring_matrix_map (ring_coset (l:L ring) j o (x:B->L)) (A:B^2^2)) /\
    ring_matrix (quotient_ring l j)
      (ring_matrix_map (ring_coset (l:L ring) j o (x:B->L)) (C:B^2^2))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:B ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier b
        ==> ring_coset (l:L ring) j ((x:B->L) y) IN
            ring_carrier(quotient_ring l j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`b:B ring`; `quotient_ring (l:L ring) j`;
                   `ring_coset (l:L ring) j o (x:B->L)`; `y:B`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (quotient_ring l j)
      ((lambda i k. ph(right_coset
           (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
           (ideal_pow b (ring_kernel(b,l) x) 2)
           (ring_sub b ((A:B^2^2)$i$k)
              ((h:L->B)((x:B->L)(A$i$k)))))):(L->bool)^2^2) /\
    ring_matrix (quotient_ring l j)
      ((lambda i k. ph(right_coset
           (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
           (ideal_pow b (ring_kernel(b,l) x) 2)
           (ring_sub b ((C:B^2^2)$i$k)
              ((h:L->B)((x:B->L)(C$i$k)))))):(L->bool)^2^2)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_COMPONENT_2;
               DIMINDEX_2;
               RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA; o_THM; ARITH;
               RING_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `!(r:A ring) a1 a2 c1 c2 d1 d2 e1 e2.
      a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
      c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
      d1 IN ring_carrier r /\ d2 IN ring_carrier r /\
      e1 IN ring_carrier r /\ e2 IN ring_carrier r
      ==> ring_add r (ring_add r (ring_mul r a1 d1) (ring_mul r c1 e1))
                     (ring_add r (ring_mul r a2 d2) (ring_mul r c2 e2)) =
          ring_add r (ring_add r (ring_mul r a1 d1) (ring_mul r a2 d2))
                     (ring_add r (ring_mul r e1 c1) (ring_mul r e2 c2))`) THEN
  ASM_SIMP_TAC[ARITH]);;

let COTANGENT_MATRIX_TRACE_2 = prove
 (`!(l:L ring) (b:B ring) h x j ph (A:B^2^2).
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ ring_ideal l j /\
     module_homomorphism l
       (cotangent_module l (b,h) x,quotient_module (ring_module l) j) ph /\
     ring_matrix b A /\ ring_matrix_map x A = ring_matrix_1 l /\
     ring_matrix_det b A = ring_1 b
     ==> ring_matrix_trace (quotient_ring l j)
          ((lambda i k. ph(right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b (A$i$k) (h(x(A$i$k)))))):(L->bool)^2^2) =
         ring_0(quotient_ring l j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(A:B^2^2)$1$1 IN ring_carrier b /\ A$1$2 IN ring_carrier b /\
    A$2$1 IN ring_carrier b /\ A$2$2 IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (b:B ring)
      (ring_sub b (ring_mul b ((A:B^2^2)$1$1) (A$2$2))
         (ring_mul b (A$1$2) (A$2$1)))
      (ring_mul b (A$1$2) (A$2$1)) =
    ring_mul b (A$1$1) (A$2$2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!(r:B ring) u v. u IN ring_carrier r /\ v IN ring_carrier r
                       ==> ring_add r (ring_sub r u v) v = u`) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                 `ph:(B->bool)->(L->bool)`]
                   COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun dth ->
    let d1,d2,d3,
    d4 = (fun l -> el 0 l, el 1 l, el 2 l, el 3 l) (CONJUNCTS dth) in
    MP_TAC(SPECL [`(A:B^2^2)$1$1`; `(A:B^2^2)$2$2`] d2) THEN
    MP_TAC(SPECL [`(A:B^2^2)$1$2`; `(A:B^2^2)$2$1`] d2) THEN
    FIRST_ASSUM(fun idth -> if is_eq(concl idth) &&
        can (find_term
               (fun t -> try fst(dest_const t) = "ring_add" with _ -> false))
          (lhs(concl idth))
      then MP_TAC(REWRITE_RULE[idth]
             (SPECL [`ring_sub (b:B ring) (ring_mul b ((A:B^2^2)$1$1) (A$2$2))
                                         (ring_mul b (A$1$2) (A$2$1))`;
                     `ring_mul (b:B ring) ((A:B^2^2)$1$2) (A$2$1)`] d3))
      else failwith "no") THEN
    MP_TAC(SPEC `ring_1(l:L ring)` d4) THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t d1))
     [`(A:B^2^2)$1$1`; `(A:B^2^2)$2$2`; `(A:B^2^2)$1$2`; `(A:B^2^2)$2$1`;
      `ring_mul (b:B ring) ((A:B^2^2)$1$2) (A$2$1)`;
      `ring_mul (b:B ring) ((A:B^2^2)$1$1) (A$2$2)`;
      `ring_sub (b:B ring) (ring_mul b ((A:B^2^2)$1$1) (A$2$2))
                           (ring_mul b (A$1$2) (A$2$1))`]) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_2 o lhand o snd) THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sub b (ring_mul b ((A:B^2^2)$1$1) (A$2$2))
      (ring_mul b (A$1$2) (A$2$1)) =
    (h:L->B)(ring_1 l)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_1 (b:B ring)`)) THEN
    REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
    MP_TAC(BETA_RULE(ISPECL [`b:B ring`; `\i j. (A:B^2^2)$i$j`]
      RING_DET_NUMSEG_2)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B->L)((A:B^2^2)$1$1) = ring_1 l /\ x(A$2$2) = ring_1 l /\
    x(A$1$2) = ring_0 l /\ x(A$2$1) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `\M:L^2^2. M$1$1,M$2$2,M$1$2,M$2$1` o
      check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `ring_matrix_1 (l:L ring):L^2^2`)) THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT; DIMINDEX_2;
             ARITH; PAIR_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B->L)((h:L->B)(ring_1 l)) = ring_1 l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (l:L ring) j (ring_1 l) = ring_1(quotient_ring l j) /\
    ring_coset (l:L ring) j (ring_0 l) = ring_0(quotient_ring l j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1; MATCH_MP_TAC RING_HOMOMORPHISM_0] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_comb t &&
                         rator t = `ph:(B->bool)->(L->bool)`)) (concl th)
    then MP_TAC th else failwith "no")) THEN
  REWRITE_TAC[ASSUME
   `ring_sub b (ring_mul b ((A:B^2^2)$1$1) (A$2$2))
      (ring_mul b (A$1$2) (A$2$1)) =
    (h:L->B)(ring_1 l)`;
    ASSUME `(x:B->L)((h:L->B)(ring_1 l)) = ring_1 l`;
    ASSUME `(x:B->L)((A:B^2^2)$1$1) = ring_1 l`;
    ASSUME `(x:B->L)((A:B^2^2)$2$2) = ring_1 l`;
    ASSUME `(x:B->L)((A:B^2^2)$1$2) = ring_0 l`;
    ASSUME `(x:B->L)((A:B^2^2)$2$1) = ring_0 l`;
    ASSUME `ring_coset (l:L ring) j (ring_1 l) = ring_1(quotient_ring l j)`;
    ASSUME `ring_coset (l:L ring) j (ring_0 l) =
            ring_0(quotient_ring l j)`] THEN
  W(fun (asl,w) ->
    let ds = setify Term.(<=) (find_terms (fun t -> is_comb t &&
                         rator t = `ph:(B->bool)->(L->bool)`) w) in
    MAP_EVERY (fun d -> SPEC_TAC(d, genvar(type_of d))) ds) THEN
  SPEC_TAC(`quotient_ring (l:L ring) j`, `R:(L->bool)ring`) THEN
  W(fun (asl,w) -> MATCH_ACCEPT_TAC(RING_RULE w)));;

let COTANGENT_REPRESENTATION_INERTIA_CLAUSES = prove
 (`!(G:E group) (l:L ring) (b:B ring) h x j ph (rho:E->B^2^2) isub lam.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ ring_ideal l j /\
     module_homomorphism l
       (cotangent_module l (b,h) x,quotient_module (ring_module l) j) ph /\
     group_homomorphism (G,general_linear_group b) rho /\
     isub subgroup_of G /\
     (!t. t IN isub ==> ring_matrix_map x (rho t) = ring_matrix_1 l) /\
     (!t. t IN isub ==> ring_matrix_det b (rho t) = ring_1 b) /\
     (!g. lam g =
          (lambda i k. ph(right_coset
             (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
             (ideal_pow b (ring_kernel(b,l) x) 2)
             (ring_sub b ((rho g)$i$k) (h(x((rho g)$i$k)))))):(L->bool)^2^2)
     ==> (!g. g IN group_carrier G
              ==> ring_matrix (quotient_ring l j) (lam g)) /\
         (!g g'. g IN group_carrier G /\ g' IN group_carrier G
                 ==> lam (group_mul G g g') =
                     ring_matrix_add (quotient_ring l j)
                      (ring_matrix_mul (quotient_ring l j)
                        (ring_matrix_map (ring_coset l j)
                           (ring_matrix_map x (rho g)))
                        (lam g'))
                      (ring_matrix_mul (quotient_ring l j) (lam g)
                        (ring_matrix_map (ring_coset l j)
                           (ring_matrix_map x (rho g'))))) /\
         (!s t. s IN isub /\ t IN isub
                ==> lam (group_mul G s t) =
                    ring_matrix_add (quotient_ring l j) (lam s) (lam t)) /\
         (!g t. g IN group_carrier G /\ t IN isub
                ==> lam (group_mul G (group_mul G g t) (group_inv G g)) =
                    ring_matrix_mul (quotient_ring l j)
                     (ring_matrix_mul (quotient_ring l j)
                       (ring_matrix_map (ring_coset l j)
                          (ring_matrix_map x (rho g)))
                       (lam t))
                     (ring_matrix_map (ring_coset l j)
                        (ring_matrix_map x (rho (group_inv G g))))) /\
         (!t. t IN isub
              ==> ring_matrix_trace (quotient_ring l j) (lam t) =
                  ring_0(quotient_ring l j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                 `ph:(B->bool)->(L->bool)`]
                   COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `isub SUBSET group_carrier (G:E group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_homomorphism" with _ -> false)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                              IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (!i k. 1 <= i /\ i <= 2 /\ 1 <= k /\ k <= 2
                   ==> ((rho:E->B^2^2) g)$i$k IN ring_carrier b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:E` o check (fun th ->
      is_forall(concl th) &&
      can (find_term
             (fun t -> try fst(dest_const t) = "ring_unit" with _ -> false))
        (concl th))) THEN
    ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(b,quotient_ring l j) (ring_coset (l:L ring) j o (x:B->L))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:L ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix (quotient_ring l j) ((lam:E->(L->bool)^2^2) g) /\
            ring_matrix (b:B ring) ((rho:E->B^2^2) g) /\
            ring_matrix (quotient_ring l j)
              (ring_matrix_map (ring_coset (l:L ring) j)
                 (ring_matrix_map (x:B->L) (rho g)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix (b:B ring) ((rho:E->B^2^2) g)` ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `l:L ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:B ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier G /\ g' IN group_carrier G
           ==> (lam:E->(L->bool)^2^2) (group_mul G g g') =
               ring_matrix_add (quotient_ring l j)
                (ring_matrix_mul (quotient_ring l j)
                  (ring_matrix_map (ring_coset l j)
                     (ring_matrix_map (x:B->L) (rho g)))
                  (lam g'))
                (ring_matrix_mul (quotient_ring l j) (lam g)
                  (ring_matrix_map (ring_coset l j)
                     (ring_matrix_map x (rho g'))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ring_matrix_map (ring_coset (l:L ring) j)
                (ring_matrix_map (x:B->L) ((rho:E->B^2^2) g)) =
              ring_matrix_map (ring_coset l j o x) (rho g)`
    (fun th -> ASM_SIMP_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `b:B ring` THEN ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC COTANGENT_MATRIX_LEIBNIZ_2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lam:E->(L->bool)^2^2) (group_id G) =
    ring_matrix_scalar (quotient_ring l j) (ring_0(quotient_ring (l:L ring) j))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; RING_MATRIX_SCALAR_COMPONENT;
             RING_MATRIX_1_COMPONENT; COND_ID] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`] RING_HOMOMORPHISM_1);
      MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`]
               RING_HOMOMORPHISM_0)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_1; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN isub
        ==> ring_matrix_map (ring_coset (l:L ring) j)
              (ring_matrix_map (x:B->L) ((rho:E->B^2^2) t)) =
            ring_matrix_1 (quotient_ring l j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix_map (x:B->L) ((rho:E->B^2^2) t) = ring_matrix_1 l`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun lamdef ->
    if is_forall(concl lamdef) &&
       (let bod = snd(strip_forall(concl lamdef)) in
        is_eq bod && is_comb(lhs bod) && rator(lhs bod) =
        `lam:E->(L->bool)^2^2`)
    then
     REPEAT CONJ_TAC THENL
      [ASM_SIMP_TAC[];
       FIRST_ASSUM ACCEPT_TAC;
       MAP_EVERY X_GEN_TAC [`s:E`; `t:E`] THEN STRIP_TAC THEN
       SUBGOAL_THEN `(s:E) IN group_carrier G /\ (t:E) IN group_carrier G`
       STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
       ASM_SIMP_TAC[] THEN
       ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID] THEN
       MATCH_MP_TAC RING_MATRIX_ADD_SYM THEN ASM_SIMP_TAC[];
       MAP_EVERY X_GEN_TAC [`g:E`; `t:E`] THEN STRIP_TAC THEN
       SUBGOAL_THEN
        `(t:E) IN group_carrier G /\ group_inv G (g:E) IN group_carrier G /\
         group_mul G g t IN group_carrier G`
       STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
       FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
         can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_inv"
                                  with _ -> false)) (concl th))) THEN
       SUBGOAL_THEN
        `ring_matrix_add (quotient_ring l j)
          (ring_matrix_mul (quotient_ring l j)
            (ring_matrix_map (ring_coset (l:L ring) j)
               (ring_matrix_map (x:B->L) ((rho:E->B^2^2) g)))
            ((lam:E->(L->bool)^2^2) (group_inv G g)))
          (ring_matrix_mul (quotient_ring l j) (lam g)
            (ring_matrix_map (ring_coset l j)
               (ring_matrix_map x (rho (group_inv G g))))) =
         ring_matrix_scalar (quotient_ring l j) (ring_0(quotient_ring l j))`
       ASSUME_TAC THENL
        [FIRST_ASSUM(fun coc -> if is_forall(concl coc) &&
             length(fst(strip_forall(concl coc))) = 2 &&
             can (find_term ((=) `lam:E->(L->bool)^2^2`)) (concl coc) &&
             can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_add"
                                      with _ -> false)) (concl coc)
           then SUBST1_TAC(SYM(MP (SPECL [`g:E`; `group_inv G (g:E)`] coc)
                  (CONJ (ASSUME `(g:E) IN group_carrier G`)
                        (ASSUME `group_inv G (g:E) IN group_carrier G`))))
           else failwith "no") THEN
         SIMP_TAC[GROUP_MUL_RINV; ASSUME `(g:E) IN group_carrier G`] THEN
         ASM_REWRITE_TAC[];
         ALL_TAC] THEN
       FIRST_ASSUM(fun coc -> if is_forall(concl coc) &&
           length(fst(strip_forall(concl coc))) = 2 &&
           can (find_term ((=) `lam:E->(L->bool)^2^2`)) (concl coc) &&
           can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_add"
                                    with _ -> false)) (concl coc)
         then REWRITE_TAC[MP
           (SPECL [`group_mul G (g:E) t`; `group_inv G (g:E)`] coc)
                (CONJ (ASSUME `group_mul G (g:E) t IN group_carrier G`)
                      (ASSUME `group_inv G (g:E) IN group_carrier G`))] THEN
              REWRITE_TAC[MP (SPECL [`g:E`; `t:E`] coc)
                (CONJ (ASSUME `(g:E) IN group_carrier G`)
                      (ASSUME `(t:E) IN group_carrier G`))]
         else failwith "no") THEN
       SUBGOAL_THEN
        `ring_matrix l (ring_matrix_map (x:B->L) ((rho:E->B^2^2) g))`
       ASSUME_TAC THENL
        [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:B ring` THEN
         ASM_SIMP_TAC[];
         ALL_TAC] THEN
       SUBGOAL_THEN
        `ring_matrix_map (ring_coset (l:L ring) j)
           (ring_matrix_map (x:B->L) ((rho:E->B^2^2) (group_mul G g t))) =
         ring_matrix_map (ring_coset l j) (ring_matrix_map x (rho g))`
       SUBST1_TAC THENL
        [AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN
         MP_TAC(ISPECL [`b:B ring`; `l:L ring`; `x:B->L`; `(rho:E->B^2^2) g`;
                        `(rho:E->B^2^2) t`] RING_MATRIX_MAP_MUL) THEN
         ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
         ASM_SIMP_TAC[RING_MATRIX_MUL_RID];
         ALL_TAC] THEN
       FIRST_ASSUM(fun c1 -> if is_forall(concl c1) &&
           length(fst(strip_forall(concl c1))) = 1 &&
           can (find_term ((=) `lam:E->(L->bool)^2^2`)) (concl c1) &&
           can (find_term (fun t -> try fst(dest_const t) = "ring_matrix"
                                    with _ -> false)) (concl c1)
         then MP_TAC(MP (SPEC `g:E` c1)
                       (ASSUME `(g:E) IN group_carrier G`)) THEN
              MP_TAC(MP (SPEC `group_inv G (g:E)` c1)
                (ASSUME `group_inv G (g:E) IN group_carrier G`)) THEN
              MP_TAC(MP (SPEC `t:E` c1) (ASSUME `(t:E) IN group_carrier G`))
         else failwith "no") THEN
       REPEAT STRIP_TAC THEN
       ASM_SIMP_TAC[RING_MATRIX_MUL_RID] THEN
       MATCH_MP_TAC RING_MATRIX_COCYCLE_CONJ_2 THEN ASM_REWRITE_TAC[];
       REPEAT STRIP_TAC THEN REWRITE_TAC[lamdef] THEN
       MATCH_MP_TAC COTANGENT_MATRIX_TRACE_2 THEN ASM_SIMP_TAC[]]
    else failwith "no"));;

let COTANGENT_HOM_LAMBDA_LINEAR = prove
 (`!(l:L ring) (b:B ring) h x j (A:B^2^2) ph ps c.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ ring_ideal l j /\
     ring_matrix b A /\
     ph IN group_carrier(FST(hom_module l
             (cotangent_module l (b,h) x,quotient_module (ring_module l) j))) /\
     ps IN group_carrier(FST(hom_module l
             (cotangent_module l (b,h) x,quotient_module (ring_module l) j))) /\
     c IN ring_carrier l
     ==> module_homomorphism l
           (cotangent_module l (b,h) x,quotient_module (ring_module l) j) ph /\
         (lambda i k. (group_mul (FST(hom_module l
             (cotangent_module l (b,h) x,quotient_module (ring_module l) j)))
               ph ps)
            (right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b (A$i$k) (h(x(A$i$k)))))):(L->bool)^2^2 =
         ring_matrix_add (quotient_ring l j)
          ((lambda i k. ph(right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b (A$i$k) (h(x(A$i$k)))))):(L->bool)^2^2)
          ((lambda i k. ps(right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b (A$i$k) (h(x(A$i$k)))))):(L->bool)^2^2) /\
         (lambda i k. (SND(hom_module l
             (cotangent_module l (b,h) x,quotient_module (ring_module l) j))
               c ph)
            (right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b (A$i$k) (h(x(A$i$k)))))):(L->bool)^2^2 =
         ring_matrix_mul (quotient_ring l j)
          (ring_matrix_scalar (quotient_ring l j) (ring_coset l j c))
          ((lambda i k. ph(right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b (A$i$k) (h(x(A$i$k)))))):(L->bool)^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `cotangent_module l (b,h) (x:B->L)`;
                 `quotient_module (ring_module l) (j:L->bool)`]
                   HOM_MODULE_GEN) THEN
  ASM_SIMP_TAC[MODULE_COTANGENT_MODULE; MODULE_QUOTIENT_RING_MODULE] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `group_carrier(FST(hom_module l
      (cotangent_module l (b,h) (x:B->L),quotient_module (ring_module l) j))) =
    {f | f IN EXTENSIONAL (group_carrier(FST(cotangent_module l (b,h) x))) /\
         module_homomorphism l
           (cotangent_module l (b,h) x,quotient_module (ring_module l) j) f}`;
    IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                 `ph:(B->bool)->(L->bool)`]
                   COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`l:L ring`; `j:L->bool`] QUOTIENT_RING_MODULE_OPERATIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier b
        ==> right_coset
              (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
              (ideal_pow b (ring_kernel(b,l) x) 2)
              (ring_sub b y ((h:L->B)((x:B->L) y))) IN
            group_carrier(FST(cotangent_module l (b,h) x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`]
      COTANGENT_MODULE_CLAUSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_sub b y ((h:L->B)((x:B->L) y))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `y:B`; `y:B`]
      COTANGENT_CLASS_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                 `ps:(B->bool)->(L->bool)`]
                   COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!i k. 1 <= i /\ i <= 2 /\ 1 <= k /\ k <= 2
          ==> (A:B^2^2)$i$k IN ring_carrier b`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (quotient_ring l j)
     ((lambda i k. ph(right_coset
        (subgroup_generated (ring_additive_group b) (ring_kernel(b,l) x))
        (ideal_pow b (ring_kernel(b,l) x) 2)
        (ring_sub b ((A:B^2^2)$i$k)
           ((h:L->B)((x:B->L)(A$i$k)))))):(L->bool)^2^2) /\
    ring_coset (l:L ring) j c IN ring_carrier(quotient_ring l j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; RING_MATRIX_ADD_COMPONENT] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]]);;

let COTANGENT_HOM_REPRESENTATION_CLAUSES = prove
 (`!(G:E group) (l:L ring) (b:B ring) h x j (rho:E->B^2^2) isub sg lam.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ ring_ideal l j /\
     group_homomorphism (G,general_linear_group b) rho /\
     isub subgroup_of G /\ sg IN group_carrier G /\
     (!t. t IN isub ==> ring_matrix_map x (rho t) = ring_matrix_1 l) /\
     (!t. t IN isub ==> ring_matrix_det b (rho t) = ring_1 b) /\
     (!ph g. lam ph g =
             (lambda i k. ph(right_coset
                 (subgroup_generated (ring_additive_group b)
                    (ring_kernel(b,l) x))
                 (ideal_pow b (ring_kernel(b,l) x) 2)
                 (ring_sub b ((rho g)$i$k) (h(x((rho g)$i$k)))))):
             (L->bool)^2^2)
     ==> module l
           (hom_module l
              (cotangent_module l (b,h) x,quotient_module (ring_module l) j)) /\
         (!ph g. ph IN group_carrier(FST(hom_module l
                         (cotangent_module l (b,h) x,
                          quotient_module (ring_module l) j))) /\
                 g IN group_carrier G
                 ==> ring_matrix (quotient_ring l j) (lam ph g)) /\
         (!ph ps g. ph IN group_carrier(FST(hom_module l
                            (cotangent_module l (b,h) x,
                             quotient_module (ring_module l) j))) /\
                    ps IN group_carrier(FST(hom_module l
                            (cotangent_module l (b,h) x,
                             quotient_module (ring_module l) j))) /\
                    g IN group_carrier G
                    ==> lam (group_mul (FST(hom_module l
                                 (cotangent_module l (b,h) x,
                                  quotient_module (ring_module l) j))) ph ps)
                            g =
                        ring_matrix_add (quotient_ring l j) (lam ph g)
                          (lam ps g)) /\
         (!c ph g. c IN ring_carrier l /\
                   ph IN group_carrier(FST(hom_module l
                           (cotangent_module l (b,h) x,
                            quotient_module (ring_module l) j))) /\
                   g IN group_carrier G
                   ==> lam (SND(hom_module l
                                  (cotangent_module l (b,h) x,
                                   quotient_module (ring_module l) j)) c ph) g =
                       ring_matrix_mul (quotient_ring l j)
                         (ring_matrix_scalar (quotient_ring l j)
                            (ring_coset l j c))
                         (lam ph g)) /\
         (!ph s t. ph IN group_carrier(FST(hom_module l
                           (cotangent_module l (b,h) x,
                            quotient_module (ring_module l) j))) /\
                   s IN isub /\ t IN isub
                   ==> lam ph (group_mul G s t) =
                       ring_matrix_add (quotient_ring l j) (lam ph s)
                         (lam ph t)) /\
         (!ph t. ph IN group_carrier(FST(hom_module l
                         (cotangent_module l (b,h) x,
                          quotient_module (ring_module l) j))) /\
                 t IN isub
                 ==> lam ph (group_mul G (group_mul G sg t) (group_inv G sg)) =
                     ring_matrix_mul (quotient_ring l j)
                       (ring_matrix_mul (quotient_ring l j)
                          (ring_matrix_map (ring_coset l j)
                             (ring_matrix_map x (rho sg)))
                          (lam ph t))
                       (ring_matrix_map (ring_coset l j)
                          (ring_matrix_map x (rho (group_inv G sg))))) /\
         (!ph t. ph IN group_carrier(FST(hom_module l
                         (cotangent_module l (b,h) x,
                          quotient_module (ring_module l) j))) /\
                 t IN isub
                 ==> ring_matrix_trace (quotient_ring l j) (lam ph t) =
                     ring_0 (quotient_ring l j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module l (cotangent_module l (b,h) (x:B->L)) /\
    module l (quotient_module (ring_module l) (j:L->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_COTANGENT_MODULE; MODULE_QUOTIENT_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph:(B->bool)->(L->bool).
        ph IN group_carrier(FST(hom_module l
                                  (cotangent_module l (b,h) x,
                                   quotient_module (ring_module l) j)))
        ==> module_homomorphism l
              (cotangent_module l (b,h) x,quotient_module (ring_module l) j) ph`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `cotangent_module l (b,h) (x:B->L)`;
                   `quotient_module (ring_module l) (j:L->bool)`]
                     HOM_MODULE_GEN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> ring_matrix b ((rho:E->B^2^2) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th0 -> try fst(dest_const(fst(strip_comb(concl th0)))) =
                            "group_homomorphism" &&
                            rand(concl th0) = `rho:E->B^2^2`
                        with _ -> false)) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOM_MODULE THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`ph:(B->bool)->(L->bool)`; `g:E`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:E group`; `l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`;
                   `j:L->bool`;
                   `ph:(B->bool)->(L->bool)`; `rho:E->B^2^2`; `isub:E->bool`;
                   `(lam:((B->bool)->(L->bool))->E->(L->bool)^2^2) ph`]
      COTANGENT_REPRESENTATION_INERTIA_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC
      [`ph:(B->bool)->(L->bool)`; `ps:(B->bool)->(L->bool)`; `g:E`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                   `(rho:E->B^2^2) g`; `ph:(B->bool)->(L->bool)`;
                   `ps:(B->bool)->(L->bool)`; `ring_1 l:L`]
      COTANGENT_HOM_LAMBDA_LINEAR) THEN
    ASM_SIMP_TAC[RING_1];
    MAP_EVERY X_GEN_TAC [`c:L`; `ph:(B->bool)->(L->bool)`; `g:E`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                   `(rho:E->B^2^2) g`; `ph:(B->bool)->(L->bool)`;
                   `ph:(B->bool)->(L->bool)`; `c:L`]
      COTANGENT_HOM_LAMBDA_LINEAR) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`ph:(B->bool)->(L->bool)`; `s:E`; `t:E`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`G:E group`; `l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`;
                   `j:L->bool`;
                   `ph:(B->bool)->(L->bool)`; `rho:E->B^2^2`; `isub:E->bool`;
                   `(lam:((B->bool)->(L->bool))->E->(L->bool)^2^2) ph`]
      COTANGENT_REPRESENTATION_INERTIA_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`ph:(B->bool)->(L->bool)`; `t:E`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:E group`; `l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`;
                   `j:L->bool`;
                   `ph:(B->bool)->(L->bool)`; `rho:E->B^2^2`; `isub:E->bool`;
                   `(lam:((B->bool)->(L->bool))->E->(L->bool)^2^2) ph`]
      COTANGENT_REPRESENTATION_INERTIA_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`ph:(B->bool)->(L->bool)`; `t:E`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:E group`; `l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`;
                   `j:L->bool`;
                   `ph:(B->bool)->(L->bool)`; `rho:E->B^2^2`; `isub:E->bool`;
                   `(lam:((B->bool)->(L->bool))->E->(L->bool)^2^2) ph`]
      COTANGENT_REPRESENTATION_INERTIA_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[]]);;

let DUAL_NUMBERS_RING_OF_NUM = prove
 (`!(k:K ring) n.
        ring_of_num (dual_numbers_ring k) n = ring_of_num k n,ring_0 k`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_of_num; DUAL_NUMBERS_RING] THEN
  SIMP_TAC[RING_ADD_LZERO; RING_0]);;

let COTANGENT_POINT_DUAL_NUMBERS = prove
 (`!(l:L ring) (b:B ring) h x j ph.
     ring_homomorphism(l,b) h /\ ring_homomorphism(b,l) x /\
     (!c. c IN ring_carrier l ==> x(h c) = c) /\ ring_ideal l j /\
     module_homomorphism l
       (cotangent_module l (b,h) x,quotient_module (ring_module l) j) ph
     ==> ring_homomorphism(b,dual_numbers_ring (quotient_ring l j))
          (\y. ring_coset l j (x y),
               ph(right_coset
                   (subgroup_generated (ring_additive_group b)
                      (ring_kernel(b,l) x))
                   (ideal_pow b (ring_kernel(b,l) x) 2)
                   (ring_sub b y (h(x y)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `h:L->B`; `x:B->L`; `j:L->bool`;
                 `ph:(B->bool)->(L->bool)`]
                   COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[dual_numbers_ring] THEN
  MP_TAC(ISPECL [`l:L ring`; `b:B ring`; `quotient_ring (l:L ring) j`; `h:L->B`;
                 `ring_coset (l:L ring) j o (x:B->L)`;
                 `ring_module(quotient_ring (l:L ring) j)`;
                 `\y. (ph:(B->bool)->(L->bool))
                       (right_coset
                         (subgroup_generated (ring_additive_group b)
                           (ring_kernel(b,l) x))
                         (ideal_pow b (ring_kernel(b,l) x) 2)
                         (ring_sub b y ((h:L->B)((x:B->L) y))))`]
    RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION) THEN
  REWRITE_TAC[o_THM; MODULE_RING_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:L ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  REWRITE_TAC[derivation; ring_module; RING_ADDITIVE_GROUP; o_THM] THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_ADD_SYM THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;
