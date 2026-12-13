(* ========================================================================= *)
(* Discrete subgroups of real vector spaces are lattices: a discrete         *)
(* subgroup is the set of the integer combinations of finitely many of its   *)
(* elements that are independent over the reals; their number, the rank, is  *)
(* at most the real dimension, with equality exactly when the subgroup spans *)
(* the space.                                                                *)
(*                                                                           *)
(* The function setting with real coordinates (ANT/zlattice.ml with real     *)
(* values): a subgroup L of the real functions on a finite set s (zero       *)
(* outside s, with pointwise operations) such that no element other than 0   *)
(* has all its values of absolute value below some d > 0:                    *)
(*   REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS     L is the set of the   *)
(*     integer combinations of m real independent elements, m <= CARD s      *)
(*   REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS   the same for a set L  *)
(*     of any type with a coordinate map f into the real functions on s      *)
(* with the linear algebra of real functions on a finite set that they use   *)
(* (REAL_FUNCTIONS_INDEPENDENT_CARD_LE, REAL_FUNCTIONS_INDEPENDENT_SPAN:     *)
(* the real forms of the theorems of Library/vectorspaces.ml).               *)
(*                                                                           *)
(* real^N (coordinates x$i):                                                 *)
(*   DISCRETE_SUBGROUP_INTEGER_BASIS_STRONG   a subgroup of real^N without   *)
(*     nonzero points of norm below e is the set of the integer              *)
(*     combinations of an independent subset of itself                       *)
(*                                                                           *)
(* Complex vectors with n coordinates as functions num->complex, the         *)
(* RESTRICTION to {i | i < n}: the group product_group {i | i < n} (\i.      *)
(* ring_additive_group complex_ring) with the real scalar multiplication     *)
(* \c u. RESTRICTION {i | i < n} (\i. Cx c * u i). The 2 n real coordinates  *)
(* are the real and the imaginary parts (COMPLEX_PRODUCT_REAL_COORDINATES,   *)
(* with FORALL_LT_DOUBLE for the index set {j | j < 2 * n}); a family lb k,  *)
(* k < m, is real independent when sum_k r k * lb k i = 0 for all i < n      *)
(* forces r k = 0 for all k < m:                                             *)
(*   COMPLEX_PRODUCT_REAL_INDEPENDENT_CARD_LE   real independent vectors:    *)
(*     at most 2 n                                                           *)
(*   COMPLEX_PRODUCT_REAL_INDEPENDENT_SPAN   2 n real independent vectors    *)
(*     span                                                                  *)
(*   COMPLEX_PRODUCT_REAL_INDEPENDENT_SPAN_EQ   a real independent family    *)
(*     spans exactly when it has 2 n members                                 *)
(*   COMPLEX_PRODUCT_DISCRETE_SUBGROUP_FREE   a discrete subgroup is the set *)
(*     of the integer combinations of m <= 2 n of its elements that are      *)
(*     real independent                                                      *)
(*   COMPLEX_PRODUCT_INTEGER_BASIS_REAL_SPAN   such a set spans over the     *)
(*     reals (module_span over real_ring) exactly when m = 2 n               *)
(*   COMPLEX_PRODUCT_DISCRETE_SUBGROUP_INTEGER_BASIS   a discrete subgroup   *)
(*     that spans over the reals has an integer basis of 2 n vectors that    *)
(*     is a real basis                                                       *)
(*                                                                           *)
(* Proof of the first theorem. Take a real independent family v of elements  *)
(* of L with the largest number m of members (m <= CARD s); every element of *)
(* L is a real combination of it. The map x |-> (floor(x i / d)) is one to   *)
(* one on L, and on the elements with coefficients in [0,1) its values lie   *)
(* in a finite set Q of integer vectors; so for x = sum u k * v k in L two   *)
(* of the elements sum frac(j * u k) * v k, j <= CARD Q, coincide, and       *)
(* N * u k is an integer for N = FACT(CARD Q). The integer vectors z with    *)
(* inv N * sum z k * v k in L form an integer lattice, the image of an       *)
(* integer matrix M (INT_LATTICE_MATRIX_IMAGE); the elements w j = inv N *   *)
(* sum M k j * v k generate L over the integers. They are independent: the   *)
(* v k are integer combinations of them with a matrix Y whose rows are real  *)
(* independent, so span everything, and a real relation among the w j gives  *)
(* one among the v k.                                                        *)
(*                                                                           *)
(* The file sets no numeral priority: every term carries its types.          *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/zlattice.ml";;
needs "Multivariate/complex_ring.ml";;

(* ------------------------------------------------------------------------- *)
(* Linear algebra of real functions on a finite set: the real forms of       *)
(* FUNCTIONS_INDEPENDENT_CARD_LE and FUNCTIONS_INDEPENDENT_SPAN.             *)
(* ------------------------------------------------------------------------- *)

let REAL_FUNCTIONS_INDEPENDENT_CARD_LE = prove
 (`!(f:J->K->real) (k:J->bool) (s:K->bool).
        FINITE k /\ FINITE s /\
        (!c:J->real.
            (!i. i IN s ==> sum k (\j. c j * f j i) = &0)
            ==> !j. j IN k ==> c j = &0)
        ==> CARD k <= CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `f:J->K->real`; `k:J->bool`; `s:K->bool`]
    FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
                  REAL_RING_SUM]);;

let REAL_FUNCTIONS_INDEPENDENT_SPAN = prove
 (`!(e:num->K->real) (s:K->bool).
        FINITE s /\
        (!a:num->real.
            (!x. x IN s ==> sum {i | i < CARD s} (\i. a i * e i x) = &0)
            ==> !i. i < CARD s ==> a i = &0)
        ==> !f:K->real.
              ?a:num->real.
                !x. x IN s ==> f x = sum {i | i < CARD s} (\i. a i * e i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `e:num->K->real`; `s:K->bool`]
    FUNCTIONS_INDEPENDENT_SPAN) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CLAUSES; IN_UNIV;
                  REAL_RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Discrete subgroups of the real functions on a finite set.                 *)
(* ------------------------------------------------------------------------- *)

let REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS =
  (* A subgroup is closed under integer multiples and under finite integer   *)
  (* combinations.                                                           *)
  let clos = prove
   (`!L:(K->real)->bool.
        (\i. &0) IN L /\
        (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L)
        ==> (!a x. integer a /\ x IN L ==> (\i. a * x i) IN L) /\
            (!(t:num->bool) (a:num->real) (y:num->K->real).
                FINITE t /\ (!k. k IN t ==> integer(a k) /\ y k IN L)
                ==> (\i. sum t (\k. a k * y k i)) IN L)`,
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub")) THEN
    SUBGOAL_THEN `!x:K->real. x IN L ==> (\i. --(x i)) IN L`
    (LABEL_TAC "neg") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "sub" (MP_TAC o SPECL [`(\i. &0):K->real`; `x:K->real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[REAL_SUB_LZERO]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y:K->real. x IN L /\ y IN L ==> (\i. x i + y i) IN L`
    (LABEL_TAC "add") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "sub" (MP_TAC o SPECL
       [`x:K->real`; `(\i. --(y i)):K->real`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "neg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[REAL_SUB_RNEG]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n (x:K->real). x IN L ==> (\i. &n * x i) IN L`
    (LABEL_TAC "nmul") THENL
     [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
       [ASM_REWRITE_TAC[REAL_MUL_LZERO];
        REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
        USE_THEN "add" (MP_TAC o SPECL
         [`(\i. &n * x i):K->real`; `x:K->real`]) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a (x:K->real). integer a /\ x IN L ==> (\i. a * x i) IN L`
    (LABEL_TAC "cmul") THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)) ASSUME_TAC) THENL
       [USE_THEN "nmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[REAL_MUL_LNEG] THEN USE_THEN "neg" MATCH_MP_TAC THEN
        USE_THEN "nmul" (MP_TAC o SPECL [`n:num`; `x:K->real`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ETA_AX]]];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUM_CLAUSES]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `t:num->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC [`a:num->real`; `y:num->K->real`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES] THEN
    USE_THEN "add" (MP_TAC o SPECL
     [`(\i. (a:num->real) j * y j i):K->real`;
      `(\i. sum t (\k:num. a k * y k i)):K->real`]) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN CONJ_TAC THENL
     [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
      REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]]) in
  (* Equal floors of a / d and b / d: a and b are closer than d.             *)
  let near = prove
   (`!d a b. &0 < d /\ floor(a / d) = floor(b / d) ==> abs(a - b) < d`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `a / d:real` FLOOR) THEN MP_TAC(SPEC `b / d:real` FLOOR) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN REAL_ARITH_TAC) in
  (* A real independent family of elements of L with the largest number of   *)
  (* members (at most CARD s by REAL_FUNCTIONS_INDEPENDENT_CARD_LE): every   *)
  (* element of L is a real combination of it on s.                          *)
  let maxind = prove
   (`!(s:K->bool) (L:(K->real)->bool).
        FINITE s
        ==> ?m (v:num->K->real).
              m <= CARD s /\
              (!k. k < m ==> v k IN L) /\
              (!r:num->real.
                  (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
                  ==> !k. k < m ==> r k = &0) /\
              (!x. x IN L
                   ==> ?u:num->real.
                         !i. i IN s
                             ==> x i = sum {k | k < m} (\k. u k * v k i))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m (v:num->K->real).
        (!r:num->real.
            (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
            ==> !k. k < m ==> r k = &0)
        ==> m <= CARD(s:K->bool)`
    (LABEL_TAC "bnd") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`v:num->K->real`; `{k:num | k < m}`; `s:K->bool`]
        REAL_FUNCTIONS_INDEPENDENT_CARD_LE) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPEC
     `\m. ?v:num->K->real.
            (!k. k < m ==> v k IN L) /\
            (!r:num->real.
                (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
                ==> !k. k < m ==> r k = &0)` num_MAX) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [EXISTS_TAC `0` THEN REWRITE_TAC[CONJUNCT1 LT];
        EXISTS_TAC `CARD(s:K->bool)` THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `v:num->K->real`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")))
     (LABEL_TAC "max"))) THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `v:num->K->real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "bnd" MATCH_MP_TAC THEN EXISTS_TAC `v:num->K->real` THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "max" (MP_TAC o SPEC `SUC m`) THEN
    REWRITE_TAC[ARITH_RULE `~(SUC m <= m)`] THEN
    EXISTS_TAC `\k. if k < m then (v:num->K->real) k else x` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `r:num->real` THEN
    SUBGOAL_THEN
     `!i:K. sum {k | k < SUC m}
                (\k. r k * (if k < m then (v:num->K->real) k else x) i) =
            r m * x i + sum {k | k < m} (\k. r k * v k i)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      SIMP_TAC[NUMSEG_CLAUSES_LT; SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
               LT_REFL] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_TAC THEN ASM_CASES_TAC `(r:num->real) m = &0` THENL
     [REWRITE_TAC[LT] THEN
      SUBGOAL_THEN `!k. k < m ==> (r:num->real) k = &0`
       (fun th -> ASM_SMT_TAC[th]) THEN
      USE_THEN "ind" MATCH_MP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN
      ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_exists o rand o concl) o
      check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `\k:num. --(inv((r:num->real) m)) * r k` THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(c:real = &0) /\ c * a + q = &0 ==> a = --(inv c) * q`) THEN
    ASM_SIMP_TAC[]) in
  (* The map x |-> (floor(x i / d)) is one to one on L, and it maps the      *)
  (* combinations of v with coefficients in [0,1) into a finite set of       *)
  (* integer vectors.                                                        *)
  let gridfin = prove
   (`!(s:K->bool) (L:(K->real)->bool) d m (v:num->K->real).
        FINITE s /\
        (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
        &0 < d /\
        (!x. x IN L /\ (!i. i IN s ==> abs(x i) < d) ==> x = (\i. &0))
        ==> ?(Q:(K->real)->bool) (gm:(K->real)->K->real).
              FINITE Q /\
              (!x y. x IN L /\ y IN L /\ gm x = gm y ==> x = y) /\
              (!u:num->real.
                  (!k. k < m ==> &0 <= u k /\ u k < &1)
                  ==> gm (\i. sum {k | k < m} (\k. u k * v k i)) IN Q)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis")))) THEN
    ABBREV_TAC
     `bd = sum s (\i:K. sum {k:num | k < m}
                            (\k. abs((v:num->K->real) k i)))` THEN
    EXISTS_TAC
     `{q:K->real | (!i. i IN s
                        ==> q i IN {t | integer t /\
                                        --(bd / d + &1) <= t /\
                                        t <= bd / d + &1}) /\
                   (!i. ~(i IN s) ==> q i = &0)}` THEN
    EXISTS_TAC
     `\(x:K->real) (i:K). if i IN s then floor(x i / d) else &0` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_INTSEG];
      MAP_EVERY X_GEN_TAC [`x:K->real`; `y:K->real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(\i. (x:K->real) i - y i) = (\i. &0)` MP_TAC THENL
       [USE_THEN "dis" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
          X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          MATCH_MP_TAC near THEN ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM(MP_TAC o C AP_THM `i:K`) THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[FUN_EQ_THM; REAL_SUB_0]];
      ALL_TAC] THEN
    X_GEN_TAC `u:num->real` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[FLOOR] THEN
    SUBGOAL_THEN
     `abs(sum {k | k < m} (\k. (u:num->real) k * (v:num->K->real) k i)) <= bd`
    ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `sum {k:num | k < m} (\k. abs((v:num->K->real) k i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_ABS_LE THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_ABS_MUL] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC;
        EXPAND_TAC "bd" THEN
        MP_TAC(ISPECL
         [`{i:K}`; `s:K->bool`;
          `\i:K. sum {k:num | k < m} (\k. abs((v:num->K->real) k i))`]
         SUM_SUBSET_SIMPLE) THEN
        ASM_SIMP_TAC[SUM_SING; SING_SUBSET; SUM_POS_LE; REAL_ABS_POS]];
      ALL_TAC] THEN
    MP_TAC(SPEC
     `sum {k | k < m} (\k. (u:num->real) k * (v:num->K->real) k i) / d`
     FLOOR) THEN
    SUBGOAL_THEN
     `abs(sum {k | k < m} (\k. (u:num->real) k * (v:num->K->real) k i) / d)
      <= bd / d`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_DIV2_EQ;
                   REAL_ARITH `&0 < (d:real) ==> abs d = d`];
      REAL_ARITH_TAC]) in
  (* For x = sum u k * v k in L the elements sum frac(j * u k) * v k, j <=   *)
  (* CARD Q, are in L and are mapped into Q: two of them coincide, and then  *)
  (* (b - a) * u k is an integer for all k; so is FACT(CARD Q) * u k.        *)
  let pigeon = prove
   (`!(s:K->bool) (L:(K->real)->bool) m (v:num->K->real)
     (Q:(K->real)->bool) (gm:(K->real)->K->real).
        (\i. &0) IN L /\
        (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
        (!k. k < m ==> v k IN L) /\
        (!r:num->real.
            (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
            ==> !k. k < m ==> r k = &0) /\
        FINITE Q /\
        (!x y. x IN L /\ y IN L /\ gm x = gm y ==> x = y) /\
        (!u:num->real.
            (!k. k < m ==> &0 <= u k /\ u k < &1)
            ==> gm (\i. sum {k | k < m} (\k. u k * v k i)) IN Q)
        ==> ?N. ~(N = 0) /\
                !u:num->real.
                   (\i. sum {k | k < m} (\k. u k * v k i)) IN L
                   ==> !k. k < m ==> integer(&N * u k)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
     (CONJUNCTS_THEN2 (LABEL_TAC "vl") (CONJUNCTS_THEN2 (LABEL_TAC "ind")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
       (LABEL_TAC "rng"))))))) THEN
    MP_TAC(ISPEC `L:(K->real)->bool` clos) THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmul") (LABEL_TAC "csum"))] THEN
    EXISTS_TAC `FACT(CARD(Q:(K->real)->bool))` THEN REWRITE_TAC[FACT_NZ] THEN
    X_GEN_TAC `u:num->real` THEN DISCH_TAC THEN
    ABBREV_TAC
     `pt = \(j:num) (i:K). sum {k:num | k < m}
                            (\k. frac(&j * u k) * (v:num->K->real) k i)` THEN
    SUBGOAL_THEN `!j:num. (pt j:K->real) IN L` (LABEL_TAC "yl") THENL
     [GEN_TAC THEN EXPAND_TAC "pt" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(\i. sum {k | k < m} (\k. frac(&j * u k) * (v:num->K->real) k i)) =
        (\i. (\i. &j * sum {k | k < m} (\k. u k * v k i)) i -
             (\i. sum {k | k < m} (\k. floor(&j * u k) * v k i)) i)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; FRAC_FLOOR; REAL_SUB_RDISTRIB] THEN
        SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT; GSYM SUM_LMUL; REAL_MUL_ASSOC];
        ALL_TAC] THEN
      USE_THEN "sub" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "cmul" (MP_TAC o SPECL
         [`&j:real`;
          `(\i. sum {k | k < m}
                    (\k. (u:num->real) k * (v:num->K->real) k i)):K->real`])
        THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[INTEGER_CLOSED]; REWRITE_TAC[]];
        USE_THEN "csum" (MP_TAC o SPECL
         [`{k:num | k < m}`; `\k:num. floor(&j * u k)`;
          `v:num->K->real`]) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; FLOOR] THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j:num. (gm:(K->real)->K->real) (pt j) IN Q`
    (LABEL_TAC "yq") THENL
     [GEN_TAC THEN EXPAND_TAC "pt" THEN REWRITE_TAC[] THEN
      USE_THEN "rng" (MP_TAC o SPEC `\k:num. frac(&j * u k)`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MESON_TAC[FLOOR_FRAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?a b. a <= CARD(Q:(K->real)->bool) /\ b <= CARD Q /\ a < b /\
            (pt:num->K->real) a = pt b`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\j:num. (gm:(K->real)->K->real) (pt j)`;
                     `0..CARD(Q:(K->real)->bool)`] CARD_IMAGE_INJ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
        MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(pt:num->K->real) a = pt b` ASSUME_TAC THENL
         [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_MESON_TAC[LT_CASES];
        REWRITE_TAC[CARD_NUMSEG] THEN DISCH_TAC] THEN
      MP_TAC(ISPECL
       [`IMAGE (\j:num. (gm:(K->real)->K->real) (pt j))
               (0..CARD(Q:(K->real)->bool))`;
        `Q:(K->real)->bool`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. k < m ==> frac(&b * (u:num->real) k) = frac(&a * u k)`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
      USE_THEN "ind" (MP_TAC o SPEC
       `\k:num. frac(&b * (u:num->real) k) - frac(&a * u k)`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN REWRITE_TAC[REAL_SUB_RDISTRIB] THEN
      SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT; REAL_SUB_0] THEN
      UNDISCH_TAC `(pt:num->K->real) a = pt b` THEN EXPAND_TAC "pt" THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`CARD(Q:(K->real)->bool)`; `b - a:num`] DIVIDES_FACT) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST1_TAC) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(p * q) * x:real = q * p * x`] THEN
    MATCH_MP_TAC INTEGER_MUL THEN REWRITE_TAC[INTEGER_CLOSED] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
    SUBGOAL_THEN
     `(&b - &a) * (u:num->real) k = floor(&b * u k) - floor(&a * u k)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
      ASM_REWRITE_TAC[FRAC_FLOOR] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC INTEGER_SUB THEN REWRITE_TAC[FLOOR]]) in
  (* Together: some N > 0 makes N * u k an integer for every element sum u k *)
  (* * v k of L.                                                             *)
  let grid = prove
   (`!(s:K->bool) (L:(K->real)->bool) d m (v:num->K->real).
        FINITE s /\
        (\i. &0) IN L /\
        (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
        &0 < d /\
        (!x. x IN L /\ (!i. i IN s ==> abs(x i) < d) ==> x = (\i. &0)) /\
        (!k. k < m ==> v k IN L) /\
        (!r:num->real.
            (!i. i IN s ==> sum {k | k < m} (\k. r k * v k i) = &0)
            ==> !k. k < m ==> r k = &0)
        ==> ?N. ~(N = 0) /\
                !u:num->real.
                   (\i. sum {k | k < m} (\k. u k * v k i)) IN L
                   ==> !k. k < m ==> integer(&N * u k)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:K->bool`; `L:(K->real)->bool`; `d:real`; `m:num`;
                   `v:num->K->real`] gridfin) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(K->real)->bool`
     (X_CHOOSE_THEN `gm:(K->real)->K->real` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`s:K->bool`; `L:(K->real)->bool`; `m:num`;
                   `v:num->K->real`; `Q:(K->real)->bool`;
                   `gm:(K->real)->K->real`] pigeon) THEN
    ASM_REWRITE_TAC[]) in
  (* The element with the coefficients u k as inv N times the combination    *)
  (* with the integers N * u k.                                              *)
  let scale = prove
   (`!N m (u:num->real) (v:num->K->real).
        ~(N = 0) /\ (!k. k < m ==> integer(&N * u k))
        ==> (\i. inv(&N) *
                 sum {k | k < m}
                     (\k. real_of_int(if k < m then int_of_real(&N * u k)
                                      else &0) * v k i)) =
            (\i. sum {k | k < m} (\k. u k * v k i))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
    TRANS_TAC EQ_TRANS
     `inv(&N) * sum {k:num | k < m}
                    (\k. &N * (u:num->real) k * (v:num->K->real) k i)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[REAL_OF_INT_OF_REAL; REAL_MUL_ASSOC];
      REWRITE_TAC[SUM_LMUL] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_OF_NUM_EQ; REAL_MUL_LID]]) in
  (* Exchange of the two sums in a combination of combinations.              *)
  let regroup = prove
   (`!m (M:num->num->int) (y:num->int) (v:num->K->real) c i.
        c * sum {k | k < m}
                (\k. real_of_int(isum {j | j < m} (\j. M k j * y j)) *
                     v k i) =
        sum {j | j < m}
            (\j. real_of_int(y j) *
                 (c * sum {k | k < m} (\k. real_of_int(M k j) * v k i)))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[int_isum; int_mul_th; GSYM SUM_LMUL; GSYM SUM_RMUL] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN CONV_TAC REAL_RING) in
  prove
   (`!(s:K->bool) (L:(K->real)->bool).
      FINITE s /\
      L SUBSET {x | !i. ~(i IN s) ==> x i = &0} /\
      (\i. &0) IN L /\
      (!x y. x IN L /\ y IN L ==> (\i. x i - y i) IN L) /\
      (?d. &0 < d /\
           !x. x IN L /\ (!i. i IN s ==> abs(x i) < d) ==> x = (\i. &0))
      ==> ?m (w:num->K->real).
            m <= CARD s /\
            (!k. k < m ==> w k IN L) /\
            (!r:num->real.
                (!i. i IN s ==> sum {k | k < m} (\k. r k * w k i) = &0)
                ==> !k. k < m ==> r k = &0) /\
            (!x. x IN L <=>
                 ?c:num->int.
                    x = (\i. sum {k | k < m}
                                 (\k. real_of_int(c k) * w k i)))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sup")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
       (X_CHOOSE_THEN `d:real`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis"))))))) THEN
    MP_TAC(ISPEC `L:(K->real)->bool` clos) THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cmul") (LABEL_TAC "csum"))] THEN
    MP_TAC(ISPECL [`s:K->bool`; `L:(K->real)->bool`] maxind) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `v:num->K->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vl")
       (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "spn")))))) THEN
    SUBGOAL_THEN
     `!x:K->real.
        x IN L
        ==> ?u:num->real.
              x = (\i. sum {k | k < m} (\k. u k * (v:num->K->real) k i))`
    (LABEL_TAC "lit") THENL
     [X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
      REMOVE_THEN "spn" (MP_TAC o SPEC `x:K->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:num->real` THEN
      DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
      ASM_CASES_TAC `(i:K) IN s` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!y:K->real. y IN L ==> y (i:K) = &0` ASSUME_TAC THENL
       [X_GEN_TAC `y:K->real` THEN DISCH_TAC THEN
        REMOVE_THEN "sup" (MP_TAC o SPEC `y:K->real`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MP_TAC o SPEC `i:K`)] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(x:K->real) IN L`)]) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
      USE_THEN "vl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REMOVE_THEN "sup" (K ALL_TAC) THEN REMOVE_THEN "spn" (K ALL_TAC)] THEN
    MP_TAC(ISPECL [`s:K->bool`; `L:(K->real)->bool`; `d:real`; `m:num`;
                   `v:num->K->real`] grid) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int"))) THEN
    REMOVE_THEN "dis" (K ALL_TAC) THEN
    ABBREV_TAC
     `lp = {z:num->int |
              (!k. ~(k < m) ==> z k = &0) /\
              (\i. inv(&N) *
                   sum {k | k < m}
                       (\k. real_of_int(z k) * (v:num->K->real) k i)) IN L}`
    THEN
    SUBGOAL_THEN
     `!z:num->int.
        z IN lp <=>
        (!k. ~(k < m) ==> z k = &0) /\
        (\i. inv(&N) *
             sum {k | k < m}
                 (\k. real_of_int(z k) * (v:num->K->real) k i)) IN L`
    (LABEL_TAC "lpm") THENL
     [EXPAND_TAC "lp" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `int_lattice {k:num | k < m} lp` ASSUME_TAC THENL
     [REWRITE_TAC[int_lattice; SUBSET; IN_ELIM_THM] THEN
      USE_THEN "lpm" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT CONJ_TAC THENL
       [SIMP_TAC[];
        ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; SUM_0;
                        REAL_MUL_RZERO];
        MAP_EVERY X_GEN_TAC [`y:num->int`; `z:num->int`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 (LABEL_TAC "ys") ASSUME_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "zs") ASSUME_TAC)) THEN
        CONJ_TAC THENL
         [USE_THEN "ys" (fun a -> USE_THEN "zs" (fun b ->
            SIMP_TAC[a; b; INT_SUB_REFL]));
          ALL_TAC] THEN
        REWRITE_TAC[int_sub_th; REAL_SUB_RDISTRIB] THEN
        SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT; REAL_SUB_LDISTRIB] THEN
        USE_THEN "sub" (MP_TAC o SPECL
         [`(\i. inv(&N) *
                sum {k | k < m}
                    (\k. real_of_int((y:num->int) k) *
                         (v:num->K->real) k i)):K->real`;
          `(\i. inv(&N) *
                sum {k | k < m}
                    (\k. real_of_int((z:num->int) k) *
                         (v:num->K->real) k i)):K->real`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{k:num | k < m}`; `lp:(num->int)->bool`]
      INT_LATTICE_MATRIX_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num->num->int` (LABEL_TAC "mi")) THEN
    ABBREV_TAC
     `w = \(j:num) (i:K).
            inv(&N) * sum {k:num | k < m}
                          (\k. real_of_int((M:num->num->int) k j) *
                               (v:num->K->real) k i)` THEN
    SUBGOAL_THEN `!j. j < m ==> (w:num->K->real) j IN L`
    (LABEL_TAC "wl") THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`{k:num | k < m}`; `M:num->num->int`; `j:num`]
        INT_MATRIX_IMAGE_COLUMN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      USE_THEN "mi" (SUBST1_TAC o SYM) THEN
      USE_THEN "lpm" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:K->real.
        x IN L
        ==> ?c:num->int.
              x = (\i. sum {j | j < m}
                           (\j. real_of_int(c j) * (w:num->K->real) j i))`
    (LABEL_TAC "gen") THENL
     [X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
      USE_THEN "lit" (MP_TAC o SPEC `x:K->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num->real` SUBST_ALL_TAC) THEN
      USE_THEN "int" (MP_TAC o SPEC `u:num->real`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      MP_TAC(ISPECL [`N:num`; `m:num`; `u:num->real`; `v:num->K->real`]
        scale) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sc")] THEN
      SUBGOAL_THEN
       `(\k. if k < m then int_of_real(&N * (u:num->real) k) else &0) IN
        (lp:(num->int)->bool)`
      MP_TAC THENL
       [USE_THEN "lpm" (fun th -> REWRITE_TAC[th]) THEN
        CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
        USE_THEN "sc" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "mi" SUBST1_TAC THEN
      REWRITE_TAC[INT_MATRIX_IMAGE_IN; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:num->int` THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(LABEL_TAC "zy") THEN
      X_GEN_TAC `i:K` THEN
      USE_THEN "sc" (fun th ->
        REWRITE_TAC[GSYM(REWRITE_RULE[FUN_EQ_THM] th)]) THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[GSYM regroup] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REMOVE_THEN "zy" (MP_TAC o SPEC `k:num`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?cf:num->num->int.
        !k. k < m
            ==> (v:num->K->real) k =
                (\i. sum {j | j < m}
                         (\j. real_of_int(cf k j) * (w:num->K->real) j i))`
    (X_CHOOSE_THEN `cf:num->num->int` (LABEL_TAC "cf")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN USE_THEN "gen" MATCH_MP_TAC THEN
      USE_THEN "vl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:num->real) (i:K).
        sum {k | k < m} (\k. c k * (v:num->K->real) k i) =
        sum {j | j < m}
            (\j. sum {k | k < m}
                     (\k. c k * real_of_int((cf:num->num->int) k j)) *
                 (w:num->K->real) j i)`
    (LABEL_TAC "vw") THENL
     [REPEAT GEN_TAC THEN
      TRANS_TAC EQ_TRANS
       `sum {k:num | k < m}
            (\k. sum {j:num | j < m}
                     (\j. (c:num->real) k *
                          real_of_int((cf:num->num->int) k j) *
                          (w:num->K->real) j i))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC THEN
        REMOVE_THEN "cf" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o C AP_THM `i:K`) THEN REWRITE_TAC[];
        W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[GSYM SUM_RMUL; REAL_MUL_ASSOC]];
      REMOVE_THEN "cf" (K ALL_TAC)] THEN
    MP_TAC(ISPECL
     [`\(k:num) (j:num). real_of_int((cf:num->num->int) k j)`;
      `{j:num | j < m}`] REAL_FUNCTIONS_INDEPENDENT_SPAN) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `c:num->real` THEN DISCH_TAC THEN
      USE_THEN "ind" MATCH_MP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      USE_THEN "vw" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(j:num) < m`); REAL_MUL_LZERO]);
      DISCH_THEN(LABEL_TAC "rs")] THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `w:num->K->real`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `r:num->real` THEN DISCH_TAC THEN
      REMOVE_THEN "rs" (MP_TAC o SPEC `r:num->real`) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->real` (LABEL_TAC "ra")) THEN
      SUBGOAL_THEN `!k. k < m ==> (a:num->real) k = &0` ASSUME_TAC THENL
       [USE_THEN "ind" MATCH_MP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        USE_THEN "vw" (fun th -> REWRITE_TAC[th]) THEN
        TRANS_TAC EQ_TRANS
         `sum {j:num | j < m} (\j. (r:num->real) j * (w:num->K->real) j i)`
        THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN
          REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
          USE_THEN "ra" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REMOVE_THEN "ra" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(k:num) < m`); REAL_MUL_LZERO]);
      X_GEN_TAC `x:K->real` THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "gen" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
        USE_THEN "csum" (MP_TAC o SPECL
         [`{j:num | j < m}`; `\j:num. real_of_int((c:num->int) j)`;
          `w:num->K->real`]) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; INTEGER_REAL_OF_INT] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The same for a set L of any type with a coordinate map f into the real    *)
(* functions on s: the coordinate vectors of L, made zero outside s, form a  *)
(* discrete subgroup. (real^N: f x i = x$i; complex vectors: the real and    *)
(* the imaginary parts.)                                                     *)
(* ------------------------------------------------------------------------- *)

let REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS = prove
 (`!(s:K->bool) (f:A->K->real) (L:A->bool).
        FINITE s /\
        (?z. z IN L /\ !i. i IN s ==> f z i = &0) /\
        (!x y. x IN L /\ y IN L
               ==> ?z. z IN L /\ !i. i IN s ==> f z i = f x i - f y i) /\
        (?d. &0 < d /\
             !x. x IN L /\ (!i. i IN s ==> abs(f x i) < d)
                 ==> !i. i IN s ==> f x i = &0)
        ==> ?m (w:num->A).
              m <= CARD s /\
              (!k. k < m ==> w k IN L) /\
              (!r:num->real.
                  (!i. i IN s
                       ==> sum {k | k < m} (\k. r k * f (w k) i) = &0)
                  ==> !k. k < m ==> r k = &0) /\
              (!x. x IN L
                   ==> ?c:num->int.
                          !i. i IN s
                              ==> f x i =
                                  sum {k | k < m}
                                      (\k. real_of_int(c k) * f (w k) i)) /\
              (!c:num->int.
                   ?x. x IN L /\
                       !i. i IN s
                           ==> f x i =
                               sum {k | k < m}
                                   (\k. real_of_int(c k) * f (w k) i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zero")
   (CONJUNCTS_THEN2 (LABEL_TAC "sub") (X_CHOOSE_THEN `d:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis")))))) THEN
  ABBREV_TAC
   `nf = \(x:A) (i:K). if i IN s then (f:A->K->real) x i else &0` THEN
  MP_TAC(ISPECL [`s:K->bool`; `IMAGE (nf:A->K->real) L`]
    REAL_FUNCTION_DISCRETE_SUBGROUP_INTEGER_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      EXPAND_TAC "nf" THEN SIMP_TAC[];
      REMOVE_THEN "zero" (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "nf" THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      USE_THEN "sub" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "nf" THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:K` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_SUB_REFL];
      EXISTS_TAC `d:real` THEN
      ASM_REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN DISCH_TAC THEN
      USE_THEN "dis" (MP_TAC o SPEC `x:A`) THEN ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN EXPAND_TAC "nf" THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN EXPAND_TAC "nf" THEN REWRITE_TAC[FUN_EQ_THM] THEN
        X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w1:num->K->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `w:num->A` (LABEL_TAC "wf") o
      REWRITE_RULE[IN_IMAGE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     (CONJUNCTS_THEN2 (LABEL_TAC "ind1") (LABEL_TAC "gen1")))))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `w:num->A`] THEN
  SUBGOAL_THEN
   `!(c:num->real) (i:K).
        i IN s
        ==> sum {k | k < m} (\k. c k * (w1:num->K->real) k i) =
            sum {k | k < m} (\k. c k * (f:A->K->real) (w k) i)`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    REMOVE_THEN "wf" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN EXPAND_TAC "nf" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REMOVE_THEN "wf" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    X_GEN_TAC `r:num->real` THEN DISCH_TAC THEN
    USE_THEN "ind1" MATCH_MP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    USE_THEN "eq" (fun th -> SIMP_TAC[th; ASSUME `(i:K) IN s`]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "gen1" (MP_TAC o SPEC `(nf:A->K->real) x`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:K`) THEN
    USE_THEN "eq" (fun th -> SIMP_TAC[th; ASSUME `(i:K) IN s`]) THEN
    EXPAND_TAC "nf" THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `c:num->int` THEN
    USE_THEN "gen1" (MP_TAC o SPEC
     `(\i. sum {k | k < m}
               (\k. real_of_int((c:num->int) k) *
                    (w1:num->K->real) k i)):K->real`) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [EXISTS_TAC `c:num->int` THEN REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xe") ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REMOVE_THEN "xe" (MP_TAC o C AP_THM `i:K`) THEN
    USE_THEN "eq" (fun th -> SIMP_TAC[th; ASSUME `(i:K) IN s`]) THEN
    EXPAND_TAC "nf" THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* real^N: a subgroup without nonzero points of norm below e is the set of   *)
(* the integer combinations of an independent subset of itself (the          *)
(* coordinates are x$i, 1 <= i <= dimindex(:N)).                             *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_SUBGROUP_INTEGER_BASIS_STRONG = prove
 (`!L:real^N->bool.
        vec 0 IN L /\
        (!x y. x IN L /\ y IN L ==> x + y IN L) /\
        (!x. x IN L ==> --x IN L) /\
        (?e. &0 < e /\ !x. x IN L /\ ~(x = vec 0) ==> e <= norm x)
        ==> ?b. b SUBSET L /\ independent b /\
                L = {x | ?c. (!v. v IN b ==> integer(c v)) /\
                             x = vsum b (\v. c v % v)}`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (LABEL_TAC "neg") (X_CHOOSE_THEN `e:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis")))))) THEN
  MP_TAC(ISPECL
   [`1..dimindex(:N)`; `\(x:real^N) (i:num). x$i`; `L:real^N->bool`]
   REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `vec 0:real^N` THEN ASM_REWRITE_TAC[VEC_COMPONENT];
      MAP_EVERY X_GEN_TAC [`x:real^N`; `y:real^N`] THEN STRIP_TAC THEN
      EXISTS_TAC `x + --y:real^N` THEN
      REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT; real_sub] THEN
      USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "neg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `(e:real) / &(dimindex(:N))` THEN
      SUBGOAL_THEN `(&0:real) < &(dimindex(:N))` ASSUME_TAC THENL
       [REWRITE_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> 1 <= n`;
                    DIMINDEX_GE_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_DIV] THEN X_GEN_TAC `x:real^N` THEN STRIP_TAC THEN
      SUBGOAL_THEN `x:real^N = vec 0`
       (fun th -> REWRITE_TAC[th; VEC_COMPONENT]) THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      REMOVE_THEN "dis" (MP_TAC o SPEC `x:real^N`) THEN
      ASM_REWRITE_TAC[REAL_NOT_LE] THEN
      TRANS_TAC REAL_LET_TRANS
       `sum(1..dimindex(:N)) (\i. abs((x:real^N)$i))` THEN
      REWRITE_TAC[NORM_LE_L1] THEN
      TRANS_TAC REAL_LTE_TRANS
       `sum(1..dimindex(:N)) (\i. (e:real) / &(dimindex(:N)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LT_ALL THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG; NUMSEG_EMPTY; NOT_LT; DIMINDEX_GE_1];
        ASM_SIMP_TAC[SUM_CONST_NUMSEG; ADD_SUB; REAL_DIV_LMUL;
                     REAL_LT_IMP_NZ; REAL_LE_REFL]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `w:num->real^N`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wl")
     (CONJUNCTS_THEN2 (LABEL_TAC "ind")
       (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "cnv"))))))) THEN
  SUBGOAL_THEN
   `!(a:num->real) (x:real^N).
        (!i. i IN 1..dimindex(:N)
             ==> x$i = sum {k | k < m} (\k. a k * (w:num->real^N) k$i)) <=>
        x = vsum {k | k < m} (\k. a k % w k)`
  (LABEL_TAC "vec") THENL
   [SIMP_TAC[CART_EQ; VSUM_COMPONENT; VECTOR_MUL_COMPONENT; IN_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j k. j < m /\ k < m /\ (w:num->real^N) j = w k ==> j = k`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\l:num. if l = j then (&1:real) else if l = k then -- &1 else &0`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `sum {l:num | l < m}
            (\l. (if l = j then (w:num->real^N) j$i else &0) +
                 (if l = k then --(w k$i) else &0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_CASES_TAC `l:num = j` THEN
        ASM_REWRITE_TAC[] THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_CASES_TAC `l:num = k` THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC;
        SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT; SUM_DELTA; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:real^N->real.
        vsum (IMAGE (w:num->real^N) {k | k < m}) (\v. c v % v) =
        vsum {k | k < m} (\k. c (w k) % w k)`
  (LABEL_TAC "vi") THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (w:num->real^N) {k | k < m}` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[INDEPENDENT_EXPLICIT] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE;
             IN_ELIM_THM] THEN
    USE_THEN "vi" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `c:real^N->real` THEN DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC `\k:num. (c:real^N->real) (w k)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\x:real^N. x$i`) THEN
    SIMP_TAC[VSUM_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT;
             ASSUME `1 <= i /\ i <= dimindex(:N)`];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:real^N` THEN
    USE_THEN "vi" (fun th -> REWRITE_TAC[th; FORALL_IN_IMAGE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "gen" (MP_TAC o SPEC `x:real^N`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "vec" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
      EXISTS_TAC
       `\v:real^N. real_of_int((c:num->int)
                     (@k. k < m /\ (w:num->real^N) k = v))` THEN
      REWRITE_TAC[INTEGER_REAL_OF_INT] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SELECT_UNIQUE THEN
      X_GEN_TAC `j:num` THEN REWRITE_TAC[] THEN EQ_TAC THENL
       [STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `c:real^N->real`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      SUBGOAL_THEN
       `vsum {k | k < m} (\k. (c:real^N->real) (w k) % (w:num->real^N) k) =
        vsum {k | k < m} (\k. real_of_int(int_of_real(c (w k))) % w k)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "cnv" (MP_TAC o SPEC
       `\k:num. int_of_real((c:real^N->real) (w k))`) THEN
      USE_THEN "vec" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Complex vectors with n coordinates in the function setting: functions     *)
(* num->complex on {i | i < n}. Their real coordinates are indexed by        *)
(* {j | j < 2 * n}: the real part of u j for j < n, the imaginary part of    *)
(* u (j - n) for n <= j.                                                     *)
(* ------------------------------------------------------------------------- *)

let FORALL_LT_DOUBLE = prove
 (`!(n:num) (P:num->bool).
        (!j. j < 2 * n ==> P j) <=> (!i. i < n ==> P i /\ P (n + i))`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num < n` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j - n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[ARITH_RULE `~(j:num < n) ==> n + j - n = j`]]);;

let COMPLEX_PRODUCT_REAL_COORDINATES = prove
 (`!(n:num) (t:K->bool) (a:K->real) (lb:K->num->complex) (u:num->complex).
        FINITE t
        ==> ((!i. i < n ==> u i = vsum t (\k. Cx(a k) * lb k i)) <=>
             (!j. j < 2 * n
                  ==> (if j < n then Re(u j) else Im(u(j - n))) =
                      sum t (\k. a k * (if j < n then Re(lb k j)
                                        else Im(lb k (j - n)))))) /\
            ((!i. i < n ==> vsum t (\k. Cx(a k) * lb k i) = Cx(&0)) <=>
             (!j. j < 2 * n
                  ==> sum t (\k. a k * (if j < n then Re(lb k j)
                                        else Im(lb k (j - n)))) = &0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FORALL_LT_DOUBLE] THEN
  REWRITE_TAC[ARITH_RULE `~(n + i:num < n) /\ (n + i) - n = i`] THEN
  ASM_SIMP_TAC[COMPLEX_EQ; RE_VSUM; IM_VSUM; RE_MUL_CX; IM_MUL_CX; RE_CX;
               IM_CX]);;

(* Real independent vectors: at most 2 n, and 2 n of them span.             *)

let COMPLEX_PRODUCT_REAL_INDEPENDENT_CARD_LE = prove
 (`!(n:num) (m:num) (lb:num->num->complex).
        (!r:num->real.
            (!i. i < n
                 ==> vsum {k | k < m} (\k. Cx(r k) * lb k i) = Cx(&0))
            ==> !k. k < m ==> r k = &0)
        ==> m <= 2 * n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(k:num) (j:num). if j < n then Re((lb:num->num->complex) k j)
                       else Im(lb k (j - n))`;
    `{k:num | k < m}`; `{j:num | j < 2 * n}`]
   REAL_FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `c:num->real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SIMP_TAC[COMPLEX_PRODUCT_REAL_COORDINATES; FINITE_NUMSEG_LT] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let COMPLEX_PRODUCT_REAL_INDEPENDENT_SPAN = prove
 (`!(n:num) (lb:num->num->complex).
        (!r:num->real.
            (!i. i < n
                 ==> vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i) = Cx(&0))
            ==> !k. k < 2 * n ==> r k = &0)
        ==> !u:num->complex.
              ?r:num->real.
                !i. i < n
                    ==> u i = vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(k:num) (j:num). if j < n then Re((lb:num->num->complex) k j)
                       else Im(lb k (j - n))`;
    `{j:num | j < 2 * n}`] REAL_FUNCTIONS_INDEPENDENT_SPAN) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `c:num->real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SIMP_TAC[COMPLEX_PRODUCT_REAL_COORDINATES; FINITE_NUMSEG_LT] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPEC
     `\j:num. if j < n then Re((u:num->complex) j) else Im(u (j - n))`) THEN
    REWRITE_TAC[] THEN
    SIMP_TAC[GSYM COMPLEX_PRODUCT_REAL_COORDINATES; FINITE_NUMSEG_LT]]);;

(* A discrete subgroup is free of finite rank: the integer combinations of m *)
(* <= 2 n of its elements that are real independent (the coordinate form of  *)
(* the theorem at the 2 n real coordinates).                                 *)

let COMPLEX_PRODUCT_DISCRETE_SUBGROUP_FREE = prove
 (`!(n:num) (L:(num->complex)->bool).
        L subgroup_of
        product_group {i | i < n} (\i. ring_additive_group complex_ring) /\
        (?r0. &0 < r0 /\
              !u. u IN L /\ (!i. i < n ==> norm(u i) < r0)
                  ==> u = RESTRICTION {i | i < n} (\i. Cx(&0)))
        ==> ?m (lb:num->num->complex).
              m <= 2 * n /\
              (!k. k < m ==> lb k IN L) /\
              (!r:num->real.
                  (!i. i < n
                       ==> vsum {k | k < m} (\k. Cx(r k) * lb k i) = Cx(&0))
                  ==> !k. k < m ==> r k = &0) /\
              (!u. u IN L <=>
                   ?c:num->int.
                       u = RESTRICTION {i | i < n}
                            (\i. vsum {k | k < m}
                                  (\k. Cx(real_of_int(c k)) * lb k i)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "car") (CONJUNCTS_THEN2 (LABEL_TAC "id")
     (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "mul"))))
   (X_CHOOSE_THEN `r0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dis"))))
  THEN
  SUBGOAL_THEN
   `!u:num->complex. u IN L ==> EXTENSIONAL {i:num | i < n} u`
  (LABEL_TAC "ext") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "car" (MP_TAC o SPEC `u:num->complex` o
      REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{j:num | j < 2 * n}`;
    `\(u:num->complex) (j:num). if j < n then Re(u j) else Im(u (j - n))`;
    `L:(num->complex)->bool`]
   REAL_COORDINATE_DISCRETE_SUBGROUP_INTEGER_BASIS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_LT_DOUBLE] THEN
    REWRITE_TAC[ARITH_RULE `~(n + i:num < n) /\ (n + i) - n = i`] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `RESTRICTION {i:num | i < n} (\i. Cx(&0))` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM; RE_CX; IM_CX];
      MAP_EVERY X_GEN_TAC [`x:num->complex`; `y:num->complex`] THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `RESTRICTION {i:num | i < n}
         (\i. (x:num->complex) i +
              RESTRICTION {i:num | i < n} (\i. --((y:num->complex) i)) i)`
      THEN CONJ_TAC THENL
       [USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
        USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
        SIMP_TAC[RESTRICTION; IN_ELIM_THM; RE_ADD; RE_NEG; IM_ADD; IM_NEG;
                 real_sub]];
      EXISTS_TAC `r0 / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
      X_GEN_TAC `x:num->complex` THEN STRIP_TAC THEN
      SUBGOAL_THEN `x = RESTRICTION {i:num | i < n} (\i. Cx(&0))`
       (fun th -> ONCE_REWRITE_TAC[th] THEN
                  SIMP_TAC[RESTRICTION; IN_ELIM_THM; RE_CX; IM_CX]) THEN
      USE_THEN "dis" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `(x:num->complex) i` COMPLEX_NORM_LE_RE_IM) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SIMP_TAC[GSYM COMPLEX_PRODUCT_REAL_COORDINATES; FINITE_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `lb:num->num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "gen") (LABEL_TAC "cnv"))))))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `lb:num->num->complex`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num->complex` THEN EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "gen" (MP_TAC o SPEC `u:num->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE_ALT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "ext" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
    USE_THEN "cnv" (MP_TAC o SPEC `c:num->int`) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `RESTRICTION {i | i < n}
       (\i. vsum {k | k < m}
                 (\k. Cx(real_of_int((c:num->int) k)) *
                      (lb:num->num->complex) k i)) = x`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_UNIQUE; IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "ext" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* A real independent family spans over the reals exactly when it has 2 n    *)
(* members: if it spans, the 2 n unit vectors are combinations of it, and    *)
(* their coefficient rows are 2 n real independent functions on m points.    *)

let COMPLEX_PRODUCT_REAL_INDEPENDENT_SPAN_EQ = prove
 (`!(n:num) (m:num) (lb:num->num->complex).
        (!r:num->real.
            (!i. i < n
                 ==> vsum {k | k < m} (\k. Cx(r k) * lb k i) = Cx(&0))
            ==> !k. k < m ==> r k = &0)
        ==> ((!u:num->complex.
                ?r:num->real.
                  !i. i < n
                      ==> u i = vsum {k | k < m} (\k. Cx(r k) * lb k i)) <=>
             m = 2 * n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST_ALL_TAC THEN
    MATCH_MP_TAC COMPLEX_PRODUCT_REAL_INDEPENDENT_SPAN THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  DISCH_THEN(LABEL_TAC "sp") THEN REWRITE_TAC[GSYM LE_ANTISYM] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_PRODUCT_REAL_INDEPENDENT_CARD_LE THEN
    EXISTS_TAC `lb:num->num->complex` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:num->num->real.
      !p j. j < 2 * n
            ==> (if p = j then &1 else &0) =
                sum {k | k < m}
                    (\k. a p k *
                         (if j < n then Re((lb:num->num->complex) k j)
                          else Im(lb k (j - n))))`
  (X_CHOOSE_THEN `a:num->num->real` (LABEL_TAC "un")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `p:num` THEN
    USE_THEN "sp" (MP_TAC o SPEC
     `\i:num. Cx(if p = i then &1 else &0) +
              ii * Cx(if p = n + i then &1 else &0)`) THEN
    SIMP_TAC[COMPLEX_PRODUCT_REAL_COORDINATES; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num->real` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
    ASM_CASES_TAC `j:num < n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `n + (j - n):num = j` (fun th -> REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:num->num->real`; `{p:num | p < 2 * n}`; `{k:num | k < m}`]
   REAL_FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `c:num->real` THEN DISCH_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum {p:num | p < 2 * n}
        (\p. (c:num->real) p * (if p = j then &1 else &0))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `sum {p:num | p < 2 * n} (\p. if p = j then (c:num->real) j else &0)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `p:num = j` THEN
      ASM_REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO];
      ASM_REWRITE_TAC[SUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum {p:num | p < 2 * n}
        (\p. sum {k:num | k < m}
                 (\k. (c:num->real) p *
                      (a:num->num->real) p k *
                      (if j < n then Re((lb:num->num->complex) k j)
                       else Im(lb k (j - n)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[SUM_LMUL] THEN AP_TERM_TAC THEN
    USE_THEN "un" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_MUL_ASSOC; SUM_RMUL] THEN
  FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(k:num) < m`); REAL_MUL_LZERO]));;

(* The set of the integer combinations of m real independent vectors spans   *)
(* over the reals (module_span over real_ring) exactly when m = 2 n: its     *)
(* span is the set of the real combinations of the m vectors (a submodule    *)
(* that contains it; conversely every submodule that contains it holds       *)
(* them).                                                                    *)

let COMPLEX_PRODUCT_INTEGER_BASIS_REAL_SPAN = prove
 (`!(n:num) (L:(num->complex)->bool) (m:num) (lb:num->num->complex).
        (!r:num->real.
            (!i. i < n
                 ==> vsum {k | k < m} (\k. Cx(r k) * lb k i) = Cx(&0))
            ==> !k. k < m ==> r k = &0) /\
        (!u. u IN L <=>
             ?c:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < m}
                            (\k. Cx(real_of_int(c k)) * lb k i)))
        ==> (module_span real_ring
              (product_group {i | i < n}
                 (\i. ring_additive_group complex_ring),
               \c u. RESTRICTION {i | i < n} (\i. Cx c * u i)) L =
             group_carrier
              (product_group {i | i < n}
                 (\i. ring_additive_group complex_ring)) <=>
             m = 2 * n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "zs")) THEN
  MP_TAC(ISPECL [`n:num`; `m:num`; `lb:num->num->complex`]
    COMPLEX_PRODUCT_REAL_INDEPENDENT_SPAN_EQ) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REMOVE_THEN "ind" (K ALL_TAC) THEN
  REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
  SUBGOAL_THEN
   `module_span real_ring
     (product_group {i | i < n} (\i. ring_additive_group complex_ring),
      \c u. RESTRICTION {i | i < n} (\i. Cx c * u i)) L =
    {u | u IN cartesian_product {i:num | i < n} (\i. (:complex)) /\
         ?r:num->real.
            !i. i < n
                ==> u i = vsum {k | k < m}
                               (\k. Cx(r k) * (lb:num->num->complex) k i)}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[submodule; subgroup_of; PRODUCT_GROUP;
                    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                    REAL_RING_CLAUSES; IN_UNIV; SUBSET; IN_ELIM_THM;
                    RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
        REPEAT CONJ_TAC THENL
         [SIMP_TAC[];
          EXISTS_TAC `(\k. &0):num->real` THEN
          SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
          REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; VSUM_0];
          X_GEN_TAC `x:num->complex` THEN
          DISCH_THEN(X_CHOOSE_THEN `r:num->real` ASSUME_TAC o CONJUNCT2) THEN
          EXISTS_TAC `\k:num. --((r:num->real) k)` THEN
          ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; CX_NEG; COMPLEX_MUL_LNEG;
                       VSUM_NEG];
          MAP_EVERY X_GEN_TAC [`x:num->complex`; `y:num->complex`] THEN
          DISCH_THEN(CONJUNCTS_THEN2
           (X_CHOOSE_THEN `r:num->real` ASSUME_TAC o CONJUNCT2)
           (X_CHOOSE_THEN `q:num->real` ASSUME_TAC o CONJUNCT2)) THEN
          EXISTS_TAC `\k:num. (r:num->real) k + q k` THEN
          ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; CX_ADD; COMPLEX_ADD_RDISTRIB;
                       VSUM_ADD; FINITE_NUMSEG_LT];
          MAP_EVERY X_GEN_TAC [`a:real`; `x:num->complex`] THEN
          DISCH_THEN(X_CHOOSE_THEN `r:num->real` ASSUME_TAC o CONJUNCT2) THEN
          EXISTS_TAC `\k:num. a * (r:num->real) k` THEN
          ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; CX_MUL;
                       GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
                       FINITE_NUMSEG_LT]];
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; PRODUCT_GROUP;
                    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
        X_GEN_TAC `u:num->complex` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:num->int` SUBST1_TAC) THEN
        EXISTS_TAC `\k:num. real_of_int((c:num->int) k)` THEN
        SIMP_TAC[RESTRICTION; IN_ELIM_THM]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; module_span; IN_INTERS] THEN
      X_GEN_TAC `u:num->complex` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `r:num->real`)) THEN
      X_GEN_TAC `t:(num->complex)->bool` THEN
      REWRITE_TAC[submodule; subgroup_of; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
                  COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "tid") (CONJUNCTS_THEN2 (LABEL_TAC "tinv")
          (LABEL_TAC "tmul")))) (LABEL_TAC "tsm")) (LABEL_TAC "tl")) THEN
      SUBGOAL_THEN
       `!k. k < m
            ==> RESTRICTION {i:num | i < n} ((lb:num->num->complex) k) IN t`
      (LABEL_TAC "lt") THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        REMOVE_THEN "tl" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        REWRITE_TAC[IN_INTER; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
        USE_THEN "zs" (fun th -> REWRITE_TAC[th]) THEN
        EXISTS_TAC `\j:num. if j = k then (&1:int) else &0` THEN
        REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS
         `vsum {j:num | j < m}
               (\j. if j = k then (lb:num->num->complex) k i else vec 0)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM];
          MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN ASM_CASES_TAC `j:num = k` THEN
          ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
                          COMPLEX_VEC_0]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `u = RESTRICTION {i:num | i < n}
             (\i. vsum {k:num | k < m}
                       (\k. Cx((r:num->real) k) * (lb:num->num->complex) k i))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RESTRICTION_UNIQUE_ALT; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `(u:num->complex) IN
          cartesian_product {i:num | i < n} (\i. (:complex))` THEN
        SIMP_TAC[IN_CARTESIAN_PRODUCT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!q. q <= m
            ==> RESTRICTION {i:num | i < n}
                 (\i. vsum {k:num | k < q}
                           (\k. Cx((r:num->real) k) *
                                (lb:num->num->complex) k i)) IN t`
       (fun th -> SIMP_TAC[th; LE_REFL]) THEN
      INDUCT_TAC THENL
       [REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; VSUM_CLAUSES;
                    COMPLEX_VEC_0] THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `(q:num) < m /\ q <= m` STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `SUC q <= m` THEN ARITH_TAC; ALL_TAC] THEN
        SIMP_TAC[NUMSEG_CLAUSES_LT; VSUM_CLAUSES; FINITE_NUMSEG_LT;
                 IN_ELIM_THM; LT_REFL] THEN
        SUBGOAL_THEN
         `RESTRICTION {i:num | i < n}
           (\i. Cx((r:num->real) q) * (lb:num->num->complex) q i +
                vsum {k:num | k < q} (\k. Cx(r k) * lb k i)) =
          RESTRICTION {i:num | i < n}
           (\i. RESTRICTION {i:num | i < n}
                 (\i. Cx(r q) * RESTRICTION {i:num | i < n} (lb q) i) i +
                RESTRICTION {i:num | i < n}
                 (\i. vsum {k:num | k < q} (\k. Cx(r k) * lb k i)) i)`
        SUBST1_TAC THENL
         [REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
          SIMP_TAC[RESTRICTION; IN_ELIM_THM];
          ALL_TAC] THEN
        USE_THEN "tmul" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
        CONJ_TAC THENL
         [USE_THEN "tsm" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
          USE_THEN "lt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_TAC THEN X_GEN_TAC `u:num->complex` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `RESTRICTION {i:num | i < n} (u:num->complex)`) THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num->real` THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i:num < n` THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      DISCH_TAC THEN X_GEN_TAC `u:num->complex` THEN ASM_REWRITE_TAC[]]]);;

(* The main theorem: a discrete subgroup that spans over the reals has an    *)
(* integer basis of 2 n vectors that is a real basis.                        *)

let COMPLEX_PRODUCT_DISCRETE_SUBGROUP_INTEGER_BASIS = prove
 (`!(n:num) (L:(num->complex)->bool).
        L subgroup_of
        product_group {i | i < n} (\i. ring_additive_group complex_ring) /\
        module_span real_ring
         (product_group {i | i < n} (\i. ring_additive_group complex_ring),
          \c u. RESTRICTION {i | i < n} (\i. Cx c * u i)) L =
        group_carrier
         (product_group {i | i < n} (\i. ring_additive_group complex_ring)) /\
        (?r0. &0 < r0 /\
              !u. u IN L /\ (!i. i < n ==> norm(u i) < r0)
                  ==> u = RESTRICTION {i | i < n} (\i. Cx(&0)))
        ==> ?lb:num->num->complex.
              (!u:num->complex.
                  ?r:num->real.
                      !i. i < n
                          ==> u i = vsum {k | k < 2 * n}
                                     (\k. Cx(r k) * lb k i)) /\
              (!r:num->real.
                  (!i. i < n
                       ==> vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i) =
                           Cx(&0))
                  ==> !k. k < 2 * n ==> r k = &0) /\
              (!u. u IN L <=>
                   ?m:num->int.
                       u = RESTRICTION {i | i < n}
                            (\i. vsum {k | k < 2 * n}
                                  (\k. Cx(real_of_int(m k)) * lb k i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sp") ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`n:num`; `L:(num->complex)->bool`]
    COMPLEX_PRODUCT_DISCRETE_SUBGROUP_FREE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `lb:num->num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "zs")))))) THEN
  MP_TAC(ISPECL [`n:num`; `L:(num->complex)->bool`; `m:num`;
                 `lb:num->num->complex`]
    COMPLEX_PRODUCT_INTEGER_BASIS_REAL_SPAN) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "sp" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  EXISTS_TAC `lb:num->num->complex` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_PRODUCT_REAL_INDEPENDENT_SPAN THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;
