(* ========================================================================= *)
(* Saturated integer families and power-series spans. A finite family of     *)
(* integer-valued functions has a finite window of coordinates controlling   *)
(* its relations, and its saturation has a primitive integer basis (the      *)
(* gcd-free property: d divides every coordinate of a combination only if it *)
(* divides every coefficient).                                               *)
(* Images of a primitive family in a field are independent when d is the     *)
(* characteristic. As an application, for a saturated additive subgroup N of *)
(* Z[[q]] and a nonzero V in the L-span of the image of N in L[[q]], V is a  *)
(* constant c times a series u with coefficients in a valuation subring A of *)
(* L, in the A-span of the image of N, and with some coefficient outside the *)
(* maximal ideal of A.                                                       *)
(* ========================================================================= *)

let powserspansat_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/pidmodules.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "Library/integer.ml";;
needs "Library/primitive.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Relations of a finite integer family are controlled by finitely many      *)
(* coordinates.                                                              *)
(* ------------------------------------------------------------------------- *)

let INT_FAMILY_RELATIONS_FINITE_WINDOW = prove
 (`!(s:X->bool) (f:X->K->int).
        FINITE s
        ==> ?J. FINITE J /\
                !c. (!j. j IN J ==> isum s (\i. c i * f i j) = &0)
                    ==> !j. isum s (\i. c i * f i j) = &0`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN EXISTS_TAC `{}:K->bool` THEN
    REWRITE_TAC[ISUM_CLAUSES; FINITE_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:X`; `s:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `f:X->K->int` THEN ASM_SIMP_TAC[ISUM_CLAUSES] THEN
  ASM_CASES_TAC `!j:K. (f:X->K->int) i0 j = &0` THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `f:X->K->int`) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `j0:K` o REWRITE_RULE[NOT_FORALL_THM]) THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
   `\(i:X) (j:K). (f:X->K->int) i0 j0 * f i j - f i j0 * f i0 j`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:K->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hw"))) THEN
  EXISTS_TAC `(j0:K) INSERT J` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT] THEN
  X_GEN_TAC `c:X->int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h0") (LABEL_TAC "hJ")) THEN
  SUBGOAL_THEN
   `!j:K. isum s (\i:X. (c:X->int) i * ((f:X->K->int) i0 j0 * f i j - f i j0 *
       f i0 j)) =
          f i0 j0 * (c i0 * f i0 j + isum s (\i. c i * f i j))`
  (LABEL_TAC "hs") THENL
   [X_GEN_TAC `j:K` THEN
    SUBGOAL_THEN
     `!i:X. (c:X->int) i * ((f:X->K->int) i0 j0 * f i j - f i j0 * f i0 j) =
            f i0 j0 * (c i * f i j) - f i0 j * (c i * f i j0)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL] THEN
    USE_THEN "h0" (SUBST1_TAC o MATCH_MP
     (INT_ARITH `a + b:int = &0 ==> b = --a`)) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "hw" (MP_TAC o SPEC `c:X->int`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `j:K` THEN MP_TAC(SPEC `j:K` th)) THEN
  ASM_REWRITE_TAC[INT_ENTIRE]);;

(* ------------------------------------------------------------------------- *)
(* A primitive integer family (the characteristic d of the field divides     *)
(* every coordinate of a combination only if it divides every coefficient)   *)
(* has independent images in the field.                                      *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INT_FAMILY_INDEPENDENT_FIELD =
  let h1 = prove
   (`!(k:A ring) a e x y z.
          field k /\ a IN ring_carrier k /\ e IN ring_carrier k /\
          ~(e = ring_0 k) /\ x IN ring_carrier k /\ y IN ring_carrier k /\
          z IN ring_carrier k
          ==> ring_mul k (ring_div k a e)
                (ring_sub k (ring_mul k e x) (ring_mul k y z)) =
              ring_sub k (ring_mul k a x)
                (ring_mul k (ring_div k z e) (ring_mul k a y))`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and h2 = prove
   (`!(k:A ring) a0 e z r r0.
          field k /\ a0 IN ring_carrier k /\ e IN ring_carrier k /\
          ~(e = ring_0 k) /\ z IN ring_carrier k /\ r IN ring_carrier k /\
          r0 IN ring_carrier k /\
          ring_add k (ring_mul k a0 e) r0 = ring_0 k /\
          ring_add k (ring_mul k a0 z) r = ring_0 k
          ==> ring_sub k r (ring_mul k (ring_div k z e) r0) = ring_0 k`,
    REPEAT STRIP_TAC THEN FIELD_TAC)
  and h3 = prove
   (`!(k:A ring) x e.
          field k /\ x IN ring_carrier k /\ e IN ring_carrier k /\
          ~(e = ring_0 k) /\ ring_div k x e = ring_0 k
          ==> x = ring_0 k`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  prove
 (`!(k:A ring) (s:X->bool) (f:X->K->int).
        field k /\ FINITE s /\
        (!c. (!j. &(ring_char k) divides isum s (\i. c i * f i j))
             ==> !i. i IN s ==> &(ring_char k) divides c i)
        ==> !a. (!i. i IN s ==> a i IN ring_carrier k) /\
                (!j. ring_sum k s (\i. ring_mul k (a i) (ring_of_int k (f i
                    j))) =
                     ring_0 k)
                ==> !i. i IN s ==> a i = ring_0 k`,
  GEN_TAC THEN ASM_CASES_TAC `field(k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a b. &(ring_char(k:A ring)) divides a * b /\
          ~(&(ring_char k) divides a) ==> &(ring_char k) divides b`
  (LABEL_TAC "pr") THENL
   [MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[INT_DIVIDES_ZERO; INT_ENTIRE] THENL
     [MESON_TAC[]; ASM_MESON_TAC[INT_PRIME_DIVPROD; INT_PRIME]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&(ring_char(k:A ring)) divides &1)` (LABEL_TAC "p1") THENL
   [REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ;
                INT_ARITH `~(&n:int = -- &1)`] THEN
    MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MESON_TAC[PRIME_1; ARITH_RULE `~(0 = 1)`];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV) [IMP_CONJ] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i0:X`; `s:X->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `f:X->K->int` THEN ASM_SIMP_TAC[ISUM_CLAUSES] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN DISCH_THEN(LABEL_TAC "prim") THEN
  X_GEN_TAC `a:X->A` THEN
  SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_OF_INT;
           ASSUME `FINITE(s:X->bool)`; ASSUME `~((i0:X) IN s)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SIMP_TAC[RING_MUL; RING_OF_INT; ASSUME `(a:X->A) i0 IN ring_carrier k`] THEN
  DISCH_THEN(LABEL_TAC "rel") THEN
  SUBGOAL_THEN `?j0:K. ~(&(ring_char(k:A ring)) divides (f:X->K->int) i0 j0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    USE_THEN "prim" (MP_TAC o SPEC `\i:X. if i = i0 then &1:int else &0`) THEN
    SUBGOAL_THEN
     `!j. isum s (\i:X. (if i = i0 then &1 else &0) * (f:X->K->int) i j) = &0`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC ISUM_EQ_0 THEN
      ASM_SMT_TAC[INT_MUL_LZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_MUL_LID; INT_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int k ((f:X->K->int) i0 j0) IN ring_carrier(k:A ring)
      /\ ~(ring_of_int k ((f:X->K->int) i0 j0) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT; RING_OF_INT_EQ_0]; ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
   `\(i:X) (j:K). (f:X->K->int) i0 j0 * f i j - f i j0 * f i0 j`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `c:X->int` THEN DISCH_TAC THEN
    USE_THEN "prim" (MP_TAC o SPEC
     `\i:X. if i = i0 then --(isum s (\i. (c:X->int) i * (f:X->K->int) i j0))
            else f i0 j0 * c i`) THEN
    SUBGOAL_THEN
     `!j. isum s (\i:X. (if i = i0
                         then --(isum s (\i. (c:X->int) i * (f:X->K->int) i j0))
                         else f i0 j0 * c i) * f i j) =
          f i0 j0 * isum s (\i. c i * f i j)`
     (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `j:K` THEN REWRITE_TAC[GSYM ISUM_LMUL] THEN
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `i:X` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(i:X = i0)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[]; INT_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:K` THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `!i:X. (c:X->int) i * ((f:X->K->int) i0 j0 * f i j - f i j0 * f i0 j) =
              f i0 j0 * (c i * f i j) - f i0 j * (c i * f i j0)`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:X` THEN
    ASM_CASES_TAC `(i:X) IN s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(i:X = i0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `\i:X. ring_div k ((a:X->A) i) (ring_of_int k
      ((f:X->K->int) i0 j0))`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN X_GEN_TAC `j:K` THEN
    REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k s (\i:X. ring_sub k
        (ring_mul k ((a:X->A) i) (ring_of_int k ((f:X->K->int) i j)))
        (ring_mul k (ring_div k (ring_of_int k (f i0 j)) (ring_of_int k (f i0
            j0)))
           (ring_mul k (a i) (ring_of_int k (f i j0)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:X` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC h1 THEN ASM_SIMP_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`;
      `\i:X. ring_mul k ((a:X->A) i) (ring_of_int k ((f:X->K->int) i j))`;
      `\i:X. ring_mul k (ring_div k (ring_of_int k ((f:X->K->int) i0 j))
                       (ring_of_int k (f i0 j0)))
                     (ring_mul k ((a:X->A) i) (ring_of_int k (f i j0)))`;
      `s:X->bool`] RING_SUM_SUB)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIV; RING_OF_INT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`;
      `\i:X. ring_mul k ((a:X->A) i) (ring_of_int k ((f:X->K->int) i j0))`;
      `ring_div k (ring_of_int k ((f:X->K->int) i0 j))
                  (ring_of_int k (f i0 j0)):A`;
      `s:X->bool`] RING_SUM_LMUL)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIV; RING_OF_INT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC h2 THEN EXISTS_TAC `(a:X->A) i0` THEN
    USE_THEN "rel" (fun th -> MP_TAC(SPEC `j0:K` th) THEN MP_TAC(SPEC `j:K`
        th)) THEN
    REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RING_SUM; RING_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "z") THEN
  SUBGOAL_THEN `!i:X. i IN s ==> (a:X->A) i = ring_0 k` (LABEL_TAC "zs") THENL
   [X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC h3 THEN EXISTS_TAC `ring_of_int (k:A ring) ((f:X->K->int) i0
        j0)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "rel" (MP_TAC o SPEC `j0:K`) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum k s (\i:X. ring_mul k ((a:X->A) i)
       (ring_of_int k ((f:X->K->int) i j0))) = ring_0 k`
   SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The saturation of a finite integer family has a finite primitive basis    *)
(* of rational multiples of combinations of the family.                      *)
(* ------------------------------------------------------------------------- *)

let INT_FAMILY_SATURATION_BASIS =
  let sat_comb = prove
 (`!(s:X->bool) (f:X->K->int).
        FINITE s
        ==> (!q1 q2 a1 a2.
               (?d c. ~(d = &0) /\ !j. d * q1 j = isum s (\i. c i * f i j)) /\
               (?d c. ~(d = &0) /\ !j. d * q2 j = isum s (\i. c i * f i j))
               ==> ?d c. ~(d = &0) /\
                         !j. d * (a1 * q1 j + a2 * q2 j) =
                             isum s (\i. c i * f i j)) /\
            (!b e. FINITE b /\
                   (!x. x IN b
                        ==> ?d c. ~(d = &0) /\
                                  !j. d * x j = isum s (\i. c i * f i j))
                   ==> ?d c. ~(d = &0) /\
                             !j. d * isum b (\x:K->int. e x * x j) =
                                 isum s (\i. c i * f i j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q1:K->int`; `q2:K->int`; `a1:int`; `a2:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d1:int` (X_CHOOSE_THEN `c1:X->int` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `d2:int` (X_CHOOSE_THEN `c2:X->int` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`d1 * d2:int`; `\i:X. a1 * d2 * (c1:X->int) i + a2 * d1 * (c2:X->int)
         i`] THEN
    ASM_REWRITE_TAC[INT_ENTIRE] THEN X_GEN_TAC `j:K` THEN
    REWRITE_TAC[INT_ADD_RDISTRIB; GSYM INT_MUL_ASSOC] THEN
    ASM_SIMP_TAC[ISUM_ADD; ISUM_LMUL; GSYM INT_MUL_ASSOC] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(SPEC `j:K` th)]) THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(SPEC `j:K` th)]) THEN
    INT_ARITH_TAC;
    DISCH_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&1:int`; `\i:X. &0:int`] THEN
    REWRITE_TAC[ISUM_CLAUSES; INT_MUL_LZERO; ISUM_0; INT_MUL_RZERO] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:K->int`; `b:(K->int)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  X_GEN_TAC `e:(K->int)->int` THEN ASM_SIMP_TAC[ISUM_CLAUSES] THEN
  SUBGOAL_THEN
   `!j:K. (e:(K->int)->int) x0 * x0 j + isum b (\x. e x * x j) =
          e x0 * x0 j + &1 * isum b (\x. e x * x j)`
   (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[INT_MUL_LID]; ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 4)) THEN
  REWRITE_TAC[] THEN ASM_SMT_TAC[]) in
  let sub_img = prove
 (`!(J:K->bool) (S:(K->int)->bool).
        FINITE J /\ (\j. &0) IN S /\
        (!q1 q2 a1 a2. q1 IN S /\ q2 IN S
                       ==> (\j. a1 * q1 j + a2 * q2 j) IN S)
        ==> submodule integer_ring (free_module integer_ring J)
                      (IMAGE (RESTRICTION J) S)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FREE_MODULE; submodule; subgroup_of; SUM_GROUP_CLAUSES;
              RING_ADDITIVE_GROUP; INTEGER_RING] THEN
  REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
              IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  REWRITE_TAC[IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `\j:K. &0:int` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:K->int` THEN DISCH_TAC THEN
    EXISTS_TAC `\j:K. -- &1 * (q:K->int) j + &0 * q j`;
    X_GEN_TAC `q1:K->int` THEN DISCH_TAC THEN
    X_GEN_TAC `q2:K->int` THEN DISCH_TAC THEN
    EXISTS_TAC `\j:K. &1 * (q1:K->int) j + &1 * q2 j`;
    MAP_EVERY X_GEN_TAC [`a:int`; `q:K->int`] THEN DISCH_TAC THEN
    EXISTS_TAC `\j:K. a * (q:K->int) j + &0 * q j`] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN INT_ARITH_TAC) in
  let span_expl = prove
 (`!(J:K->bool) (b:(K->int)->bool) y.
        FINITE J /\ FINITE b /\
        b SUBSET group_carrier(FST(free_module integer_ring J)) /\
        y IN module_span integer_ring (free_module integer_ring J) b
        ==> ?c. !j. j IN J ==> y j = isum b (\x. c x * x j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(y:K->int) IN group_carrier(FST(free_module integer_ring J))`
  ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`integer_ring`; `FST(free_module integer_ring (J:K->bool))`;
      `SND(free_module integer_ring (J:K->bool))`; `b:(K->int)->bool`]
     MODULE_SPAN_SUBSET)) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`integer_ring`; `FST(free_module integer_ring (J:K->bool))`;
    `SND(free_module integer_ring (J:K->bool))`; `ring_carrier integer_ring`;
    `b:(K->int)->bool`; `y:K->int`] MODULE_IDEAL_PRODUCT_SPAN_REPRESENTATION))
        THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; RING_IDEAL_CARRIER] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `SND(free_module integer_ring (J:K->bool)) (&1) y = y`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THENL
     [UNDISCH_TAC `(y:K->int) IN group_carrier(FST(free_module integer_ring
         J))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; FREE_MODULE_OPERATIONS; IN_ELIM_THM;
                  EXTENSIONAL; FUN_EQ_THM; RESTRICTION; INTEGER_RING] THEN
      MESON_TAC[INT_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`integer_ring`; `FST(free_module integer_ring (J:K->bool))`;
      `SND(free_module integer_ring (J:K->bool))`; `ring_carrier integer_ring`;
      `module_span integer_ring (free_module integer_ring (J:K->bool)) b`;
      `&1:int`; `y:K->int`] MODULE_IDEAL_PRODUCT_INC)) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; RING_IDEAL_CARRIER; INTEGER_RING;
        IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(K->int)->int` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
  EXISTS_TAC `c:(K->int)->int` THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_GROUP_SUM_APPLY o lhand o
      snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    UNDISCH_TAC `b SUBSET group_carrier(FST(free_module integer_ring
        (J:K->bool)))` THEN
    REWRITE_TAC[SUBSET; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_RING_SUM; FREE_MODULE_OPERATIONS; RESTRICTION] THEN
  ASM_REWRITE_TAC[INTEGER_RING]) in
  let indep_expl = prove
 (`!(J:K->bool) (b:(K->int)->bool) c.
        FINITE J /\ FINITE b /\
        module_independent integer_ring (free_module integer_ring J) b /\
        (!j. j IN J ==> isum b (\x. c x * x j) = &0)
        ==> !x. x IN b ==> c x = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REWRITE_RULE[PAIR] (ISPECL
   [`b:(K->int)->bool`; `SND(free_module integer_ring (J:K->bool))`;
    `FST(free_module integer_ring (J:K->bool))`; `integer_ring`]
   module_independent)] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL
     [`b:(K->int)->bool`; `c:(K->int)->int`])) ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!x:K->int. x IN b
               ==> SND(free_module integer_ring J) (c x) x IN
                   group_carrier(FST(free_module integer_ring (J:K->bool)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:K` THEN
  ASM_CASES_TAC `(j:K) IN J` THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_GROUP_SUM_APPLY o
      lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[INTEGER_RING_SUM; FREE_MODULE_OPERATIONS; RESTRICTION;
                 INTEGER_RING];
    MP_TAC(ISPECL [`FST(free_module integer_ring (J:K->bool))`;
                   `b:(K->int)->bool`;
                   `\x:K->int. SND(free_module integer_ring (J:K->bool))
                                 (c x) x`] GROUP_SUM) THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION]]) in
  prove
 (`!(s:X->bool) (f:X->K->int).
        FINITE s
        ==> ?b. FINITE b /\
                (!x. x IN b
                     ==> ?d c. ~(d = &0) /\
                               !j. d * x j = isum s (\i. c i * f i j)) /\
                (!i. i IN s ==> ?e. !j. f i j = isum b (\x. e x * x j)) /\
                (!d e. (!j. d divides isum b (\x. e x * x j))
                       ==> !x. x IN b ==> d divides e x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:X->bool`; `f:X->K->int`] sat_comb) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bin") (LABEL_TAC "comb")) THEN
  MP_TAC(ISPECL [`s:X->bool`; `f:X->K->int`]
    INT_FAMILY_RELATIONS_FINITE_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `J:K->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "win"))) THEN
  ABBREV_TAC `S = {q:K->int | ?d c. ~(d = &0) /\
                     !j. d * q j = isum s (\i. c i * (f:X->K->int) i j)}` THEN
  SUBGOAL_THEN `!q:K->int. q IN S /\ (!j. j IN J ==> q j = &0)
                           ==> !j. q j = &0` (LABEL_TAC "wS") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `q:K->int` THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN `c:X->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o GSYM)))) THEN
    REMOVE_THEN "win" (MP_TAC o SPEC `c:X->int`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INT_MUL_RZERO; INT_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\j:K. &0:int) IN S /\
                (!q1 q2 a1 a2. q1 IN S /\ q2 IN S
                               ==> (\j:K. a1 * q1 j + a2 * q2 j) IN S) /\
                (!B e. FINITE B /\ B SUBSET S
                       ==> (\j:K. isum B (\x. e x * x j)) IN S)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`&1:int`; `\i:X. &0:int`] THEN
      REWRITE_TAC[INT_MUL_LZERO; ISUM_0; INT_MUL_RZERO] THEN INT_ARITH_TAC;
      USE_THEN "bin" (fun th -> MESON_TAC[th]);
      USE_THEN "comb" (fun th -> MESON_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:K->bool`; `S:(K->int)->bool`] sub_img) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `J:K->bool`;
                 `IMAGE (RESTRICTION J) (S:(K->int)->bool)`]
    PID_SUBMODULE_FREE_MODULE) THEN
  ASM_REWRITE_TAC[PID_INTEGER_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:(K->int)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?L. !y. y IN b0 ==> (L:(K->int)->K->int) y IN S /\
                                    RESTRICTION J (L y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    UNDISCH_TAC `b0 SUBSET IMAGE (RESTRICTION J) (S:(K->int)->bool)` THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y1 y2. y1 IN b0 /\ y2 IN b0 /\
                        (L:(K->int)->K->int) y1 = L y2 ==> y1 = y2`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y j. y IN b0 /\ (j:K) IN J ==> (L:(K->int)->K->int) y j = y j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:K->int` o check (fun th ->
      can (find_term (fun t -> t = `RESTRICTION:(K->bool)->(K->int)->K->int`))
          (concl th) && is_forall(concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `j:K` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (L:(K->int)->K->int) b0 SUBSET S` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (!j. isum (IMAGE (L:(K->int)->K->int) b0) (\x. e x * x j) = &0)
        ==> !x. x IN IMAGE L b0 ==> e x = &0` (LABEL_TAC "ind") THENL
   [X_GEN_TAC `e:(K->int)->int` THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    MP_TAC(ISPECL [`J:K->bool`; `b0:(K->int)->bool`;
                   `\y:K->int. (e:(K->int)->int) (L y)`] indep_expl) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN
    MP_TAC(ISPECL [`L:(K->int)->K->int`;
                   `\x:K->int. (e:(K->int)->int) x * x j`;
                   `b0:(K->int)->bool`] ISUM_IMAGE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN S
        ==> ?e. !j. q j = isum (IMAGE (L:(K->int)->K->int) b0) (\x. e x * x j)`
  (LABEL_TAC "spn") THENL
   [X_GEN_TAC `q:K->int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`J:K->bool`; `b0:(K->int)->bool`;
                   `RESTRICTION J (q:K->int)`] span_expl) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:K->int` THEN DISCH_TAC THEN
        SUBGOAL_THEN `y = RESTRICTION J ((L:(K->int)->K->int) y)` SUBST1_TAC
            THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
        ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:(K->int)->int`) THEN
    EXISTS_TAC `\x:K->int. c (RESTRICTION J x):int` THEN
    REMOVE_THEN "wS" (MP_TAC o SPEC
     `\j:K. &1 * (q:K->int) j +
            -- &1 * isum (IMAGE (L:(K->int)->K->int) b0)
                          (\x. c (RESTRICTION J x) * x j)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          length(fst(strip_forall(concl th))) = 4)) THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          length(fst(strip_forall(concl th))) = 2)) THEN
        ASM_SIMP_TAC[FINITE_IMAGE];
        ALL_TAC] THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN BETA_TAC THEN
      MP_TAC(ISPECL [`L:(K->int)->K->int`;
                     `\x:K->int. (c:(K->int)->int) (RESTRICTION J x) * x j`;
                     `b0:(K->int)->bool`] ISUM_IMAGE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:K`) THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(INT_ARITH `x:int = y ==> &1 * x + -- &1 * y = &0`) THEN
      MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN MESON_TAC[INT_ARITH
       `&1 * x + -- &1 * y = &0 <=> x:int = y`]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (L:(K->int)->K->int) b0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `IMAGE (L:(K->int)->K->int) b0 SUBSET S` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    X_GEN_TAC `i:X` THEN DISCH_TAC THEN
    USE_THEN "spn" MATCH_MP_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`&1:int`; `\k:X. if k = i then &1:int else &0`] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_MUL_LID] THEN X_GEN_TAC `j:K` THEN
    MP_TAC(ISPECL [`\k:X. (if k = i then &1:int else &0) * (f:X->K->int) k j`;
                   `{i:X}`; `s:X->bool`] ISUM_SUPERSET) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING; ISUM_SING] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[INT_MUL_LZERO]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INT_MUL_LID];
    MAP_EVERY X_GEN_TAC [`d:int`; `e:(K->int)->int`] THEN
    REWRITE_TAC[int_divides; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `w:K->int`) THEN
    ASM_CASES_TAC `d:int = &0` THENL
     [REMOVE_THEN "ind" (MP_TAC o SPEC `e:(K->int)->int`) THEN
      ASM_REWRITE_TAC[INT_MUL_LZERO] THEN DISCH_TAC THEN
      X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN EXISTS_TAC `&0:int` THEN
      ASM_SIMP_TAC[INT_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:K->int) IN S` MP_TAC THENL
     [MP_TAC(SPECL [`IMAGE (L:(K->int)->K->int) b0`; `e:(K->int)->int`]
       (ASSUME `!B e. FINITE B /\ B SUBSET S
                      ==> (\j:K. isum B (\x. e x * x j)) IN S`)) THEN
      SIMP_TAC[FINITE_IMAGE; ASSUME `FINITE(b0:(K->int)->bool)`;
               ASSUME `IMAGE (L:(K->int)->K->int) b0 SUBSET S`] THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `c:X->int`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Dc")))) THEN
      MAP_EVERY EXISTS_TAC [`D * d:int`; `c:X->int`] THEN
      ASM_REWRITE_TAC[INT_ENTIRE] THEN X_GEN_TAC `j:K` THEN
      REMOVE_THEN "Dc" (MP_TAC o SPEC `j:K`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[INT_MUL_ASSOC];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "spn" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_TAC `e':(K->int)->int`) THEN
    USE_THEN "ind" (MP_TAC o SPEC
      `\x:K->int. (e:(K->int)->int) x - d * (e':(K->int)->int) x`) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `j:K` THEN BETA_TAC THEN
      REWRITE_TAC[INT_SUB_RDISTRIB; GSYM INT_MUL_ASSOC] THEN
      ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL; FINITE_IMAGE] THEN
      REWRITE_TAC[INT_SUB_REFL];
      BETA_TAC THEN REWRITE_TAC[INT_SUB_0] THEN DISCH_TAC THEN
      X_GEN_TAC `x:K->int` THEN DISCH_TAC THEN
      EXISTS_TAC `(e':(K->int)->int) x` THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Elements of the span of the image of integer power series in R[[q]]       *)
(* are the finite explicit combinations.                                     *)
(* ------------------------------------------------------------------------- *)

let POWSER_MODULE_SPAN_INT_IMAGE = prove
 (`!(r:A ring) (N:((1->num)->int)->bool) (V:(1->num)->A).
        V IN module_span r
               (algebra_module (r,powser_ring r (:1)) (poly_const r))
               (IMAGE (\p. ring_of_int r o p) N) <=>
        ?b c. FINITE b /\ b SUBSET N /\
              (!p. p IN b ==> c p IN ring_carrier r) /\
              V = (\k. ring_sum r b
                         (\p. ring_mul r (c p) (ring_of_int r (p k))))`,
  let pc = prove
   (`!(k:A ring) (f:(1->num)->A).
        f IN ring_carrier(powser_ring k (:1)) <=> !m. f m IN ring_carrier k`,
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries; SUBSET_UNIV;
                INFINITE; FINITE_MONOMIAL_VARS_1]) in
  REPEAT GEN_TAC THEN
  SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE; RING_HOMOMORPHISM_POWSER_CONST] THEN
  SUBGOAL_THEN
   `!a (p:(1->num)->int). a IN ring_carrier (r:A ring)
        ==> ring_mul (powser_ring r (:1)) (poly_const r a)
                     (ring_of_int r o p) =
            (\m. ring_mul r a (ring_of_int r (p m)))`
  (LABEL_TAC "mc") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[POWSER_RING] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POWSER_MUL_CONST o lhand o snd) THEN
    ASM_REWRITE_TAC[ring_powerseries; o_THM; RING_OF_INT; INFINITE;
                    FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b (c:((1->num)->int)->A).
        FINITE b /\ (!p. p IN b ==> c p IN ring_carrier r)
        ==> ring_sum (powser_ring r (:1)) b
              (\p. ring_mul (powser_ring r (:1)) (poly_const r (c p))
                            (ring_of_int r o p)) =
            (\k. ring_sum r b (\p. ring_mul r (c p) (ring_of_int r (p k))))`
  (LABEL_TAC "sm") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum (powser_ring (r:A ring) (:1)) b
                  (\p:(1->num)->int k. ring_mul r ((c:((1->num)->int)->A) p)
                     (ring_of_int r (p k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POWSER_SUM o lhand o snd) THEN
    ASM_SIMP_TAC[pc; RING_MUL; RING_OF_INT];
    ALL_TAC] THEN
  REMOVE_THEN "mc" (K ALL_TAC) THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP RING_SPAN_FINITARY) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:((1->num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    REWRITE_TAC[SUBSET_IMAGE_INJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:((1->num)->int)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)))
         THEN
    SUBGOAL_THEN `FINITE(b:((1->num)->int)->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `FINITE(IMAGE (\p. ring_of_int (r:A ring) o p)
                                 (b:((1->num)->int)->bool))` THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(V:(1->num)->A) IN
                 ring_span (r:A ring,powser_ring r (:1)) (poly_const r)
                   (IMAGE (\p. ring_of_int r o p)
                          (b:((1->num)->int)->bool))` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SPAN_FINITE o rand o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; RING_HOMOMORPHISM_POWSER_CONST] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; pc; o_THM; RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((1->num)->A)->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`b:((1->num)->int)->bool`;
      `\p:(1->num)->int. (c:((1->num)->A)->A) (ring_of_int r o p)`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; BETA_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check ((=) `V:(1->num)->A` o lhs o concl)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "sm" (MP_TAC o SPECL
     [`b:((1->num)->int)->bool`;
      `\p:(1->num)->int. (c:((1->num)->A)->A) (ring_of_int r o p)`]) THEN
    BETA_TAC THEN ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[o_THM];
    DISCH_THEN(X_CHOOSE_THEN `b:((1->num)->int)->bool`
     (X_CHOOSE_THEN `c:((1->num)->int)->A` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "sm" (MP_TAC o SPECL
     [`b:((1->num)->int)->bool`; `c:((1->num)->int)->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SPAN_SUM THEN X_GEN_TAC `p:(1->num)->int` THEN
    DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC RING_SPAN_MUL THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(:1)`] RING_HOMOMORPHISM_POWSER_CONST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SPAN_INC THEN
      REWRITE_TAC[pc; o_THM; RING_OF_INT] THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Integer combinations of elements of an additive subgroup of Z[[q]].       *)
(* ------------------------------------------------------------------------- *)

let POWSER_INT_SUBGROUP_ISUM = prove
 (`!(N:((1->num)->int)->bool) (s:X->bool) (c:X->int) (f:X->(1->num)->int).
        N subgroup_of ring_additive_group (powser_ring integer_ring (:1)) /\
        FINITE s /\ (!i. i IN s ==> f i IN N)
        ==> (\j. isum s (\i. c i * f i j)) IN N`,
  GEN_TAC THEN
  ASM_CASES_TAC
   `N subgroup_of ring_additive_group (powser_ring integer_ring (:1))` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[poly_0; poly_const; COND_ID; poly_add; poly_neg;
        INTEGER_RING] o
    REWRITE_RULE[subgroup_of; RING_ADDITIVE_GROUP; POWSER_RING]) THEN
  SUBGOAL_THEN `!n (p:(1->num)->int). p IN N ==> (\j. &n * p j) IN N`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[INT_MUL_LZERO; GSYM INT_OF_NUM_SUC; INT_ADD_RDISTRIB;
                    INT_MUL_LID] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o BETA_RULE o SPECL
     [`\j:1->num. &n * (p:(1->num)->int) j`; `p:(1->num)->int`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n (p:(1->num)->int). p IN N ==> (\j. n * p j) IN N`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
     (SPEC `n:int` INT_IMAGE) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[INT_MUL_LNEG] THEN
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o
      SPEC `\j:1->num. &k * (p:(1->num)->int) j` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `int_neg`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_REWRITE_TAC[ISUM_CLAUSES; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ISUM_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPECL
   [`\j:1->num. (c:X->int) x * (f:X->(1->num)->int) x j`;
    `\j:1->num. isum s (\i. (c:X->int) i * (f:X->(1->num)->int) i j)`] o
    check (fun th -> can (find_term ((=) `int_add`)) (concl th))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL
       [`(c:X->int) x`; `(f:X->(1->num)->int) x`]) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Form: the power series ring over R is powser_ring R (:1); the image of p  *)
(* over R is ring_of_int R o p; spans are module_span R of the algebra       *)
(* module (R,powser_ring R (:1)) along poly_const R; the valuation subring A *)
(* is subring_generated L v with valuation_subring L v, and a coefficient of *)
(* u outside its maximal ideal m is ?k. ~(u k IN m); N is N subgroup_of the  *)
(* additive group of the power series ring over integer_ring; n . p is (\k.  *)
(* n * p k); c times u is the product with poly_const L c; u has             *)
(* coefficients in v since it lies in the A-span.                            *)
(* The valuation subring lemma with a minimal divisor is a local copy of     *)
(* VALUATION_SUBRING_FINITE_MIN_DIVISOR (FLT/valuationtr17.ml).              *)
(* ------------------------------------------------------------------------- *)

let POWSER_EXISTS_EQ_C_MUL_MAP_AND_MEM_SPAN_OF_SATURATED =
  let mind = prove
 (`!(l:A ring) a0 s.
     valuation_subring l a0 /\ FINITE s /\ s SUBSET ring_carrier l /\
     ~(ring_0 l IN s) /\ ~(s = {})
     ==> ?c. c IN s /\ !y. y IN s ==> ring_div l y c IN a0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_1 l IN (a0:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z:A. y IN ring_carrier l /\ ~(y = ring_0 l) /\
            z IN ring_carrier l /\ ~(z = ring_0 l)
            ==> ring_div l y z IN ring_carrier l /\
                ~(ring_div l y z = ring_0 l) /\
                ring_inv l (ring_div l y z) = ring_div l z y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `y:A`; `z:A`] (prove
     (`!f (y:A) z. field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
                   ~(y = ring_0 f) /\ ~(z = ring_0 f)
                   ==> ring_inv f (ring_mul f y (ring_inv f z)) =
                       ring_mul f z (ring_inv f y)`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET; IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `s:A->bool = {}` THENL
   [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier l /\ ~(c = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div l x c IN (a0:A->bool) \/ ring_div l c x IN a0`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
   [EXISTS_TAC `c:A` THEN ASM_MESON_TAC[];
    EXISTS_TAC `x:A` THEN REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN
    STRIP_TAC THENL
     [ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div l y x = ring_mul l (ring_div l y c) (ring_div l c (x:A))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`l:A ring`; `y:A`; `c:A`; `x:A`] (prove
       (`!f (y:A) c x. field f /\ y IN ring_carrier f /\
           c IN ring_carrier f /\ x IN ring_carrier f /\
           ~(c = ring_0 f) /\ ~(x = ring_0 f)
           ==> ring_mul f y (ring_inv f x) =
               ring_mul f (ring_mul f y (ring_inv f c))
                          (ring_mul f c (ring_inv f x))`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[IN_SUBRING_MUL]]]) in
  let fdiv = prove
 (`!(k:A ring) c.
        field k /\ c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> (!y. y IN ring_carrier k ==> ring_mul k c (ring_div k y c) = y) /\
            ring_div k c c = ring_1 k /\
            ring_div k (ring_0 k) c = ring_0 k`,
  REPEAT STRIP_TAC THEN FIELD_TAC) in
  prove
 (`!(L:A ring) v m (N:((1->num)->int)->bool) (V:(1->num)->A).
        field L /\ valuation_subring L v /\
        maximal_ideal (subring_generated L v) m /\
        N subgroup_of ring_additive_group (powser_ring integer_ring (:1)) /\
        (!(n:int) p. ~(n = &0) /\ (\k. n * p k) IN N ==> p IN N) /\
        V IN module_span L
               (algebra_module (L,powser_ring L (:1)) (poly_const L))
               (IMAGE (\p. ring_of_int L o p) N) /\
        ~(V = ring_0(powser_ring L (:1)))
        ==> ?c u. c IN ring_carrier L /\ ~(c = ring_0 L) /\
                  V = ring_mul (powser_ring L (:1)) (poly_const L c) u /\
                  (?k. ~(u k IN m)) /\
                  u IN module_span (subring_generated L v)
                         (algebra_module
                           (subring_generated L v,
                            powser_ring (subring_generated L v) (:1))
                           (poly_const (subring_generated L v)))
                         (IMAGE (\p. ring_of_int (subring_generated L v) o p)
                                N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hN")
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))))) THEN
  REWRITE_TAC[POWSER_MODULE_SPAN_INT_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:((1->num)->int)->bool`
   (X_CHOOSE_THEN `c0:((1->num)->int)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "V0")))))) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of L` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated L (v:A->bool)) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated L (v:A->bool)) m` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 L IN (m:A->bool)) /\ m SUBSET v` STRIP_ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    ASM_SIMP_TAC[PROPER_IDEAL_ALT; RING_IDEAL_EQ_CARRIER] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`b0:((1->num)->int)->bool`; `\p:(1->num)->int. p`]
   INT_FAMILY_SATURATION_BASIS)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:((1->num)->int)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rat")
    (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "prim"))))) THEN
  SUBGOAL_THEN `(b:((1->num)->int)->bool) SUBSET N` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:(1->num)->int` THEN DISCH_TAC THEN
    REMOVE_THEN "rat" (MP_TAC o SPEC `x:(1->num)->int`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int` (X_CHOOSE_THEN
      `cc:((1->num)->int)->int` STRIP_ASSUME_TAC)) THEN
    MP_TAC(BETA_RULE(ISPECL [`N:((1->num)->int)->bool`;
      `b0:((1->num)->int)->bool`; `cc:((1->num)->int)->int`;
      `\p:(1->num)->int. p`] POWSER_INT_SUBGROUP_ISUM)) THEN
    ASM_REWRITE_TAC[GSYM SUBSET] THEN DISCH_TAC THEN
    REMOVE_THEN "hN" MATCH_MP_TAC THEN EXISTS_TAC `d:int` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "gen" (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
      THEN
  DISCH_THEN(X_CHOOSE_THEN `e:((1->num)->int)->((1->num)->int)->int`
    (LABEL_TAC "e")) THEN
  ABBREV_TAC `beta = \x:(1->num)->int.
     ring_sum L b0 (\p. ring_mul L ((c0:((1->num)->int)->A) p)
                                   (ring_of_int L (e p x)))` THEN
  SUBGOAL_THEN `!x:(1->num)->int. ((beta:((1->num)->int)->A) x:A) IN
      ring_carrier L` ASSUME_TAC
  THENL [EXPAND_TAC "beta" THEN BETA_TAC THEN REWRITE_TAC[RING_SUM];
         ALL_TAC] THEN
  SUBGOAL_THEN
   `(V:(1->num)->A) = (\k. ring_sum L b (\x. ring_mul L
       ((beta:((1->num)->int)->A) x)
                                (ring_of_int L ((x:(1->num)->int) k))))`
  (LABEL_TAC "Vb") THENL
   [REMOVE_THEN "V0" SUBST1_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `k:1->num` THEN EXPAND_TAC "beta" THEN BETA_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum L b0 (\p. ring_sum L b (\x. ring_mul L
          ((c0:((1->num)->int)->A) p)
          (ring_mul L (ring_of_int L (e p x))
                      (ring_of_int L ((x:(1->num)->int) k)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:(1->num)->int` THEN
      DISCH_TAC THEN BETA_TAC THEN
      REMOVE_THEN "e" (MP_TAC o SPEC `p:(1->num)->int`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_OF_INT_ISUM; RING_OF_INT_MUL; RING_SUM_LMUL;
                   RING_MUL; RING_OF_INT];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_INT]; DISCH_THEN
        SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:(1->num)->int` THEN
    DISCH_TAC THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_OF_INT]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:(1->num)->int` THEN
    DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_INT];
    ALL_TAC] THEN
  REMOVE_THEN "V0" (K ALL_TAC) THEN
  SUBGOAL_THEN `?x0:(1->num)->int. x0 IN b /\ ~((beta:((1->num)->int)->A) x0 =
      ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `!x:(1->num)->int. x IN b ==> (beta:((1->num)->int)->A) x =
       ring_0 L` THENL
     [UNDISCH_TAC `~((V:(1->num)->A) = ring_0(powser_ring L (:1)))` THEN
      USE_THEN "Vb" SUBST1_TAC THEN
      REWRITE_TAC[POWSER_RING; poly_0; poly_const; COND_ID] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:1->num` THEN BETA_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_OF_INT];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `v:A->bool`;
                 `IMAGE (beta:((1->num)->int)->A)
                        {x | x IN b /\ ~(beta x = ring_0 L)}`] mind) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[FINITE_RESTRICT];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      EXISTS_TAC `x0:(1->num)->int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "cmin")))
      THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:(1->num)->int` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) `c:A` o lhs o concl)) THEN
  SUBGOAL_THEN
   `!x:(1->num)->int. x IN b ==> ring_div L ((beta:((1->num)->int)->A) x)
       (beta x1) IN v`
  (LABEL_TAC "dv") THENL
   [X_GEN_TAC `x:(1->num)->int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(beta:((1->num)->int)->A) (x:(1->num)->int) = ring_0 L` THENL
     [ASM_SIMP_TAC[fdiv] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cmin" MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `x:(1->num)->int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(beta:((1->num)->int)->A)(x1:(1->num)->int):A`;
    `\k:1->num. ring_sum L b (\x:(1->num)->int. ring_mul L
        (ring_div L ((beta:((1->num)->int)->A) x) (beta x1)) (ring_of_int L (x
            k)))`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "Vb" SUBST1_TAC THEN REWRITE_TAC[POWSER_RING] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POWSER_MUL_CONST o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ring_powerseries; INFINITE; FINITE_MONOMIAL_VARS_1] THEN
      BETA_TAC THEN REWRITE_TAC[RING_SUM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:1->num` THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_DIV];
                    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:(1->num)->int` THEN
    DISCH_TAC THEN BETA_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_DIV; RING_OF_INT; fdiv];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM NOT_FORALL_THM] THEN BETA_TAC THEN
    DISCH_THEN(LABEL_TAC "um") THEN
    SUBGOAL_THEN `ring_homomorphism (subring_generated L v,
                     quotient_ring (subring_generated L v) m)
                    (ring_coset (subring_generated L (v:A->bool)) m)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`quotient_ring (subring_generated L v) (m:A->bool)`;
       `b:((1->num)->int)->bool`; `\x:(1->num)->int. x`]
      RING_OF_INT_FAMILY_INDEPENDENT_FIELD)) THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\x:(1->num)->int. ring_coset (subring_generated L v) m
         (ring_div L ((beta:((1->num)->int)->A) x) (beta x1))`) THEN
    BETA_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `x:(1->num)->int` THEN DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
          CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `j:1->num` THEN
      TRANS_TAC EQ_TRANS
       `ring_coset (subring_generated L v) (m:A->bool)
         (ring_sum (subring_generated L v) b
           (\i:(1->num)->int. ring_mul (subring_generated L v)
              (ring_div L ((beta:((1->num)->int)->A) i) (beta x1))
              (ring_of_int (subring_generated L v) (i j))))` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
          (MATCH_MP RING_HOMOMORPHISM_SUM th) o rand o snd)) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; RING_OF_INT] THEN
          REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; SUBRING_GENERATED] THEN
          X_GEN_TAC `i:(1->num)->int` THEN DISCH_TAC THEN
          MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_INT];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:(1->num)->int` THEN
        DISCH_TAC THEN REWRITE_TAC[o_THM] THEN BETA_TAC THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP
          RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
          [ring_homomorphism]) THEN
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_OF_INT];
        ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_SUM] THEN
        ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED;
                     RING_OF_INT_SUBRING_GENERATED] THEN
        REWRITE_TAC[SUBRING_GENERATED] THEN
        SUBGOAL_THEN
         `{x:(1->num)->int | x IN b /\
            ring_mul L (ring_div L ((beta:((1->num)->int)->A) x) (beta x1))
                       (ring_of_int L (x j)) IN v} = b`
        SUBST1_TAC THENL
         [REWRITE_TAC[SET_RULE
           `{x:(1->num)->int | x IN s /\ P x} = s <=>
            !x. x IN s ==> P x`] THEN
          X_GEN_TAC `x:(1->num)->int` THEN DISCH_TAC THEN
          MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_INT];
          ALL_TAC] THEN
        USE_THEN "um" (MP_TAC o SPEC `j:1->num`) THEN REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `x1:(1->num)->int`) THEN
      ASM_SIMP_TAC[fdiv; QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; IN_SUBRING_1]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`b:((1->num)->int)->bool`;
    `\x:(1->num)->int. ring_div L ((beta:((1->num)->int)->A) x) (beta x1)`] THEN
  BETA_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:1->num` THEN BETA_TAC THEN
  ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED; RING_OF_INT_SUBRING_GENERATED] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[SET_RULE
   `{x:(1->num)->int | x IN s /\ P x} = s <=> !x. x IN s ==> P x`] THEN
  X_GEN_TAC `x:(1->num)->int` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_INT]);;

the_interface := powserspansat_saved_interface;;
