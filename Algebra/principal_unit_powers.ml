(* ========================================================================= *)
(* p-th powers of elements close to 1 in a filtered commutative ring.        *)
(*                                                                           *)
(* Let c be a ring with a decreasing chain of ideals c = fl 0 > fl 1 > ..    *)
(* such that fl m * fl n is in fl (m + n), and let p be a prime number that  *)
(* shifts the filtration by ee: p x in fl (m + ee) implies x in fl m (the    *)
(* model is a ring in which p = u t^ee for a unit u and a regular element t, *)
(* with fl m = (t^m)). If the filtration is separated and (p - 1) n > ee,    *)
(* the only element u of 1 + fl n with u^p = 1 is 1                          *)
(* (RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL): the classical fact that a    *)
(* p-th root of unity x <> 1 of a p-adic field has v(x - 1) = v(p)/(p - 1),  *)
(* in a form that also serves rings of functions and convolution rings. If   *)
(* moreover p fl m is in fl (m + ee), elements of fl (m + ee) are p times    *)
(* elements of fl m and the ring is complete for the filtration, then        *)
(* y |-> (1 + y)^p maps 1 + fl n one-to-one onto 1 + p fl n                  *)
(* (RING_FILTRATION_PTH_ROOT_EXISTS): the p-th power map on the principal    *)
(* units of level n > ee/(p - 1) (Serre, Local Fields, XIV, Proposition 9).  *)
(*                                                                           *)
(* The proofs rest on the binomial theorem in the form                       *)
(* (a + b)^p = a^p + p b (a^(p-1) + b g) + b^p (RING_PRIME_POW_ADD_SPLIT).   *)
(* The root in the second theorem is the limit of the Newton iteration       *)
(* y' = y - ((1 + y)^p - 1 - p z)/p started at y = z.                        *)
(* ========================================================================= *)

let principal_unit_powers_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/ringtheory.ml";;
type_invention_error := false;;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "ANT/ideal_arith.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := true;;

let principal_unit_powers_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The binomial theorem for a prime exponent, with the divisibility of the   *)
(* middle coefficients made explicit.                                        *)
(* ------------------------------------------------------------------------- *)

let RING_PRIME_POW_ADD_SPLIT = prove
 (`!(c:C ring) p a b.
        prime p /\ a IN ring_carrier c /\ b IN ring_carrier c
        ==> ?g. g IN ring_carrier c /\
                ring_pow c (ring_add c a b) p =
                ring_add c
                 (ring_add c (ring_pow c a p)
                   (ring_mul c (ring_of_num c p)
                     (ring_mul c b
                       (ring_add c (ring_pow c a (p - 1))
                                   (ring_mul c b g)))))
                 (ring_pow c b p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ABBREV_TAC
   `t = \k. ring_mul c (ring_of_num c (binom(p,k)))
                       (ring_mul c (ring_pow c (b:C) k)
                                   (ring_pow c a (p - k)))` THEN
  ABBREV_TAC
   `s = \k. ring_mul c (ring_of_num c (binom(p,k) DIV p))
                       (ring_mul c (ring_pow c (b:C) (k - 2))
                                   (ring_pow c a (p - k)))` THEN
  SUBGOAL_THEN
   `(!k. (t:num->C) k IN ring_carrier c) /\
    (!k. (s:num->C) k IN ring_carrier c)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "s"] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW];
    ALL_TAC] THEN
  EXISTS_TAC `ring_sum c (2..p-1) (s:num->C)` THEN
  REWRITE_TAC[RING_SUM] THEN
  SUBGOAL_THEN
   `ring_pow c (ring_add c a b) p = ring_sum c (0..p) (t:num->C)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_add c a b:C = ring_add c b a` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_ADD_SYM]; ALL_TAC] THEN
    EXPAND_TAC "t" THEN ASM_SIMP_TAC[RING_BINOMIAL_THEOREM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:num->C) 0 = ring_pow c a p /\
    t 1 = ring_mul c (ring_of_num c p)
                     (ring_mul c b (ring_pow c a (p - 1))) /\
    t p = ring_pow c b p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[binom; BINOM_1; BINOM_REFL; ring_pow; RING_POW_1; SUB_0;
                 SUB_REFL; RING_OF_NUM_1; RING_MUL_LID; RING_MUL_RID;
                 RING_POW; RING_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum c (2..p-1) (t:num->C) =
    ring_mul c (ring_of_num c p)
      (ring_mul c b (ring_mul c b (ring_sum c (2..p-1) (s:num->C))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_OF_NUM; RING_MUL;
                 RING_SUM] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["t"; "s"] THEN
    MP_TAC(SPECL [`k:num`; `p:num`] DIVIDES_PRIME_BINOM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST1_TAC) THEN
    SUBGOAL_THEN `(p * q) DIV p = q` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_MULT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow c (b:C) k =
                  ring_mul c b (ring_mul c b (ring_pow c b (k - 2)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `k = SUC(SUC(k - 2))`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`] RING_OF_NUM) THEN
    MP_TAC(ISPECL [`c:C ring`; `q:num`] RING_OF_NUM) THEN
    MP_TAC(ISPECL [`c:C ring`; `b:C`; `k - 2`] RING_POW) THEN
    MP_TAC(ISPECL [`c:C ring`; `a:C`; `p - k:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow c (a:C) (p - k)`,`u:C`) THEN
    SPEC_TAC(`ring_pow c (b:C) (k - 2)`,`v:C`) THEN
    SPEC_TAC(`ring_of_num c q:C`,`x:C`) THEN
    SPEC_TAC(`ring_of_num c p:C`,`y:C`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `t:num->C`; `0`; `p:num`]
    RING_SUM_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[LE_0; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `t:num->C`; `1`; `p:num`]
    RING_SUM_CLAUSES_LEFT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_OF_NUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `t:num->C`; `2`; `p:num`]
    RING_SUM_CLAUSES_RIGHT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `2..p-1`; `s:num->C`] RING_SUM) THEN
  MP_TAC(ISPECL [`c:C ring`; `p:num`] RING_OF_NUM) THEN
  MP_TAC(ISPECL [`c:C ring`; `a:C`; `p - 1`] RING_POW) THEN
  MP_TAC(ISPECL [`c:C ring`; `a:C`; `p:num`] RING_POW) THEN
  MP_TAC(ISPECL [`c:C ring`; `b:C`; `p:num`] RING_POW) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_pow c (b:C) p`,`bp:C`) THEN
  SPEC_TAC(`ring_pow c (a:C) p`,`ap:C`) THEN
  SPEC_TAC(`ring_pow c (a:C) (p - 1)`,`aq:C`) THEN
  SPEC_TAC(`ring_of_num c p:C`,`y:C`) THEN
  SPEC_TAC(`ring_sum c (2..p-1) (s:num->C)`,`g:C`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC THEN
  REWRITE_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* Filtrations: monotonicity and powers.                                     *)
(* ------------------------------------------------------------------------- *)

let SUBSET_CHAIN_ANTIMONO = prove
 (`!(fl:num->C->bool).
        (!m. fl (SUC m) SUBSET fl m)
        ==> !m n. m <= n ==> fl n SUBSET fl m`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[SUBSET_TRANS]);;

let RING_FILTRATION_POW_IN = prove
 (`!(c:C ring) (fl:num->C->bool) m z k.
        fl 0 = ring_carrier c /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        z IN fl m
        ==> ring_pow c z k IN fl (k * m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ring_pow; MULT_CLAUSES; RING_1];
    REWRITE_TAC[ring_pow; MULT_CLAUSES] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A p-th root of unity in 1 + fl n is 1 when (p - 1) n > ee.                *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_PTH_ROOT_OF_UNITY_STEP = prove
 (`!(c:C ring) p ee (fl:num->C->bool) m y.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN ring_carrier c /\
               ring_mul c (ring_of_num c p) x IN fl (m + ee) ==> x IN fl m) /\
        ee < (p - 1) * m /\
        y IN fl m /\
        ring_pow c (ring_add c (ring_1 c) y) p = ring_1 c
        ==> y IN fl (SUC m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m n. m <= n ==> (fl:num->C->bool) n SUBSET fl m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_CHAIN_ANTIMONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m x. x IN (fl:num->C->bool) m ==> x IN ring_carrier c`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?q. p = SUC q` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `p - 1` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUC_SUB1]) THEN
  MP_TAC(ISPECL [`c:C ring`; `SUC q`; `ring_1 c:C`; `y:C`]
    RING_PRIME_POW_ADD_SPLIT) THEN
  ASM_REWRITE_TAC[RING_1; RING_POW_ONE; SUC_SUB1] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `w = ring_mul c y (ring_add c (ring_1 c) (ring_mul c y g)):C` THEN
  SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_of_num c (SUC q)) w:C =
    ring_neg c (ring_pow c y (SUC q))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `ring_1 c:C`)) THEN
    MP_TAC(ISPECL [`c:C ring`; `y:C`; `SUC q`] RING_POW) THEN
    MP_TAC(ISPECL [`c:C ring`; `SUC q`] RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow c (y:C) (SUC q)`,`yp:C`) THEN
    SPEC_TAC(`ring_of_num c (SUC q):C`,`n:C`) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:C) IN (fl:num->C->bool) (SUC m)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(fl:num->C->bool) (SUC q * m) SUBSET fl (SUC m + ee)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[MULT_CLAUSES] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_FILTRATION_POW_IN THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c y (ring_mul c y g):C IN (fl:num->C->bool) (SUC m)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(fl:num->C->bool) (m + m) SUBSET fl (SUC m)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `ee < q * m` THEN
      ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y:C = ring_sub c w (ring_mul c y (ring_mul c y g))`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]]);;

let RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL = prove
 (`!(c:C ring) p ee (fl:num->C->bool) n u.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN ring_carrier c /\
               ring_mul c (ring_of_num c p) x IN fl (m + ee) ==> x IN fl m) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        ee < (p - 1) * n /\
        u IN ring_carrier c /\ ring_sub c u (ring_1 c) IN fl n /\
        ring_pow c u p = ring_1 c
        ==> u = ring_1 c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?y:C. y IN ring_carrier c /\ y IN (fl:num->C->bool) n /\
          u = ring_add c (ring_1 c) y`
  MP_TAC THENL
   [EXISTS_TAC `ring_sub c u (ring_1 c):C` THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    MATCH_MP_TAC(RING_RULE
     `(u:C) = ring_add c (ring_1 c) (ring_sub c u (ring_1 c))`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `!m n. m <= n ==> (fl:num->C->bool) n SUBSET fl m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_CHAIN_ANTIMONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. (y:C) IN (fl:num->C->bool) (n + d)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`;
                   `n + d:num`; `y:C`]
      RING_FILTRATION_PTH_ROOT_OF_UNITY_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    TRANS_TAC LTE_TRANS `(p - 1) * n` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `y:C = ring_0 c` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_eq(rand(snd(dest_forall(concl th)))))) THEN
    X_GEN_TAC `m:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `n + m:num`]) THEN
    REWRITE_TAC[LE_ADDR] THEN SET_TAC[];
    SIMP_TAC[RING_ADD_RZERO; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* In a ring that is complete for the filtration, 1 + y is a unit for y in   *)
(* fl 1, and its inverse is as close to 1 as 1 + y is (geometric series).    *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_UNIT_ONE_ADD = prove
 (`!(c:C ring) (fl:num->C->bool) y.
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        (!s. (!j. s j IN ring_carrier c) /\
             (!j. ring_sub c (s(SUC j)) (s j) IN fl j)
             ==> ?a. a IN ring_carrier c /\ !j. ring_sub c a (s j) IN fl j) /\
        y IN fl 1
        ==> ?w. w IN ring_carrier c /\
                ring_mul c (ring_add c (ring_1 c) y) w = ring_1 c /\
                !n. y IN fl n ==> ring_sub c w (ring_1 c) IN fl n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m x. x IN (fl:num->C->bool) m ==> x IN ring_carrier c`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg c (y:C) IN (fl:num->C->bool) 1` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_RING_IDEAL_NEG]; ALL_TAC] THEN
  X_CHOOSE_THEN `s:num->C` STRIP_ASSUME_TAC
   (prove_recursive_functions_exist num_RECURSION
     `(s 0 = ring_1 (c:C ring)) /\
      (!j. s (SUC j) = ring_sub c (ring_1 c) (ring_mul c y (s j)))`) THEN
  SUBGOAL_THEN `!j. (s:num->C) j IN ring_carrier c` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[RING_1; RING_SUB; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_sub c ((s:num->C) (SUC j)) (s j) IN (fl:num->C->bool) (SUC j)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN `ring_sub c ((s:num->C) (SUC 0)) (s 0) = ring_neg c y`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN RING_TAC; ASM_REWRITE_TAC[ARITH]];
      SUBGOAL_THEN
       `ring_sub c ((s:num->C) (SUC(SUC j))) (s(SUC j)) =
        ring_mul c (ring_neg c y) (ring_sub c (s(SUC j)) (s j))`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ASSUME
         `!j. (s:num->C) (SUC j) =
              ring_sub c (ring_1 c) (ring_mul c y (s j))`] THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ASSUME
         `!j. (s:num->C) (SUC j) =
              ring_sub c (ring_1 c) (ring_mul c y (s j))`] THEN
        MP_TAC(SPEC `SUC j` (ASSUME `!j. (s:num->C) j IN ring_carrier c`)) THEN
        MP_TAC(SPEC `j:num` (ASSUME `!j. (s:num->C) j IN ring_carrier c`)) THEN
        UNDISCH_TAC `(y:C) IN ring_carrier c` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN
        SPEC_TAC(`(s:num->C) (SUC j)`,`a:C`) THEN
        SPEC_TAC(`(s:num->C) j`,`b:C`) THEN
        REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;
        SUBGOAL_THEN `SUC(SUC j) = 1 + SUC j` SUBST1_TAC THENL
         [ARITH_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 4)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_sub c (ring_mul c (ring_add c (ring_1 c) y) ((s:num->C) j))
                   (ring_1 c) IN (fl:num->C->bool) (SUC j)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN
       `ring_sub c (ring_mul c (ring_add c (ring_1 c) y) ((s:num->C) 0))
                   (ring_1 c) = y`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN RING_TAC; ASM_REWRITE_TAC[ARITH]];
      SUBGOAL_THEN
       `ring_sub c (ring_mul c (ring_add c (ring_1 c) y) ((s:num->C) (SUC j)))
                   (ring_1 c) =
        ring_mul c (ring_neg c y)
         (ring_sub c (ring_mul c (ring_add c (ring_1 c) y) (s j)) (ring_1 c))`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [ASSUME
         `!j. (s:num->C) (SUC j) =
              ring_sub c (ring_1 c) (ring_mul c y (s j))`] THEN
        MP_TAC(SPEC `j:num` (ASSUME `!j. (s:num->C) j IN ring_carrier c`)) THEN
        UNDISCH_TAC `(y:C) IN ring_carrier c` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN
        SPEC_TAC(`(s:num->C) j`,`b:C`) THEN
        REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;
        SUBGOAL_THEN `SUC(SUC j) = 1 + SUC j` SUBST1_TAC THENL
         [ARITH_TAC; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 4)) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:num->C` o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "s")) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_sub c ((s:num->C) (SUC j)) (s j)`))
          (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(SUBSET):(C->bool)->(C->bool)->bool`))
          (concl th))) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`;
      `ring_mul c (ring_add c (ring_1 c) y) (a:C)`; `ring_1 c:C`]
      RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_eq(rand(snd(dest_forall(concl th)))))) THEN
    X_GEN_TAC `m:num` THEN
    SUBGOAL_THEN
     `ring_sub c (ring_mul c (ring_add c (ring_1 c) y) (a:C)) (ring_1 c) =
      ring_add c
       (ring_mul c (ring_add c (ring_1 c) y) (ring_sub c a ((s:num->C) m)))
       (ring_sub c (ring_mul c (ring_add c (ring_1 c) y) (s m)) (ring_1 c))`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `m:num` (ASSUME `!j. (s:num->C) j IN ring_carrier c`)) THEN
      UNDISCH_TAC `(a:C) IN ring_carrier c` THEN
      UNDISCH_TAC `(y:C) IN ring_carrier c` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      SPEC_TAC(`(s:num->C) m`,`b:C`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_SIMP_TAC[RING_ADD; RING_1];
        FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ring_add c (ring_1 c) (y:C)`)) (concl th))) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `(SUBSET):(C->bool)->(C->bool)->bool`))
              (concl th))) THEN
        SET_TAC[]]];
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub c (a:C) (ring_1 c) = ring_neg c (ring_mul c y a)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_1 c:C`)) THEN
      UNDISCH_TAC `(a:C) IN ring_carrier c` THEN
      UNDISCH_TAC `(y:C) IN ring_carrier c` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      REPEAT DISCH_TAC THEN RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The Newton step for the equation (1 + y)^p = 1 + p z: an approximate      *)
(* root y with error in fl (n + j + 1 + ee) is improved by an element of     *)
(* fl (n + j + 1) to one with error in fl (n + j + 2 + ee).                  *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_PTH_ROOT_STEP =
  let lemma1 = RING_RULE
   `ring_add c (ring_1 c) (ring_sub c y q) =
    ring_add c (ring_add c (ring_1 c) y) (ring_neg c q):C`
  and lemma2 = RING_RULE
   `ring_mul c pp q = ring_sub c aa tt
    ==> ring_sub c
         (ring_add c
           (ring_add c aa
             (ring_mul c pp
               (ring_mul c (ring_neg c q)
                 (ring_add c aq (ring_mul c (ring_neg c q) g))))) bb) tt =
        ring_add c
         (ring_add c (ring_mul c pp (ring_mul c q (ring_sub c (ring_1 c) aq)))
                     (ring_mul c pp (ring_mul c q (ring_mul c q g)))) bb:C`
  and lemma3 = RING_RULE
   `ring_sub c (ring_sub c y q) y = ring_neg c q:C`
  and lemma4 = RING_RULE
   `ring_sub c (ring_1 c) aq = ring_neg c (ring_sub c aq (ring_1 c)):C`
  and lemma5 = RING_RULE
   `ring_sub c (ring_add c (ring_1 c) y) (ring_1 c) = y:C` in
  prove
 (`!(c:C ring) p ee (fl:num->C->bool) n z j y.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN fl m ==> ring_mul c (ring_of_num c p) x IN fl (m + ee)) /\
        (!m x. x IN fl (m + ee)
               ==> ?q. q IN fl m /\ ring_mul c (ring_of_num c p) q = x) /\
        ee < (p - 1) * n /\ z IN fl n /\ y IN fl n /\
        ring_sub c (ring_pow c (ring_add c (ring_1 c) y) p)
                   (ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z))
        IN fl ((n + j + 1) + ee)
        ==> ?y'. y' IN fl n /\ ring_sub c y' y IN fl (n + j + 1) /\
                 ring_sub c (ring_pow c (ring_add c (ring_1 c) y') p)
                            (ring_add c (ring_1 c)
                                        (ring_mul c (ring_of_num c p) z))
                 IN fl ((n + j + 2) + ee)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m n. m <= n ==> (fl:num->C->bool) n SUBSET fl m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_CHAIN_ANTIMONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m x. x IN (fl:num->C->bool) m ==> x IN ring_carrier c`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) IN ring_carrier c /\ (z:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?r. p = SUC r` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [EXISTS_TAC `p - 1` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUC_SUB1]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`n + j + 1`;
    `ring_sub c (ring_pow c (ring_add c (ring_1 c) y) (SUC r))
                (ring_add c (ring_1 c)
                   (ring_mul c (ring_of_num c (SUC r)) z)):C`] o
   check (fun th -> can (find_term is_exists) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(q:C) IN ring_carrier c /\ (q:C) IN (fl:num->C->bool) n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `n + j + 1`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
    REWRITE_TAC[LE_ADD] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_sub c y q:C` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[lemma3] THEN MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[lemma1] THEN
  MP_TAC(ISPECL [`c:C ring`; `SUC r`; `ring_add c (ring_1 c) y:C`;
                 `ring_neg c q:C`] RING_PRIME_POW_ADD_SPLIT) THEN
  ASM_SIMP_TAC[RING_ADD; RING_1; RING_NEG; SUC_SUB1] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(INST
   [`ring_of_num c (SUC r):C`,`pp:C`;
    `ring_pow c (ring_add c (ring_1 c) y) (SUC r):C`,`aa:C`;
    `ring_add c (ring_1 c) (ring_mul c (ring_of_num c (SUC r)) z):C`,`tt:C`;
    `ring_pow c (ring_add c (ring_1 c) y) r:C`,`aq:C`;
    `ring_pow c (ring_neg c q) (SUC r):C`,`bb:C`] lemma2) THEN
  ASM_SIMP_TAC[RING_ADD; RING_1; RING_NEG; RING_POW; RING_OF_NUM;
               RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub c (ring_1 c) (ring_pow c (ring_add c (ring_1 c) y) r):C IN
    (fl:num->C->bool) n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[lemma4; RING_POW; RING_ADD; RING_1] THEN
    MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `(fl:num->C->bool) n`;
                   `ring_add c (ring_1 c) y:C`; `ring_1 c:C`; `r:num`]
      RING_POW_SUB_IN_IDEAL) THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_ADD; RING_1; lemma5];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. x IN (fl:num->C->bool) m /\ (n + j + 2) <= m
          ==> ring_mul c (ring_of_num c (SUC r)) x IN fl ((n + j + 2) + ee)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(fl:num->C->bool) (m + ee) SUBSET fl ((n + j + 2) + ee)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `ee < r * n` THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
         CONJ_TAC) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `(n + j + 1) + n` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `(n + j + 1) + (n + j + 1)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `(fl:num->C->bool) (SUC r * (n + j + 1)) SUBSET fl ((n + j + 2) + ee)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `(<=):num->num->bool`)) (concl th) &&
        length(fst(strip_forall(concl th))) = 2)) THEN
      REWRITE_TAC[MULT_CLAUSES; LEFT_ADD_DISTRIB] THEN
      UNDISCH_TAC `ee < r * n` THEN
      SPEC_TAC(`r * n:num`,`a:num`) THEN SPEC_TAC(`r * j:num`,`b:num`) THEN
      ARITH_TAC;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_FILTRATION_POW_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The p-th power map is a bijection of 1 + fl n onto 1 + p fl n when        *)
(* (p - 1) n > ee and the ring is complete.                                  *)
(* ------------------------------------------------------------------------- *)

let RING_FILTRATION_PTH_ROOT_EXISTS =
  let lemma6 = RING_RULE
   `ring_sub c
     (ring_add c
       (ring_add c (ring_1 c)
         (ring_mul c pp
           (ring_mul c z (ring_add c (ring_1 c) (ring_mul c z g))))) bb)
     (ring_add c (ring_1 c) (ring_mul c pp z)) =
    ring_add c (ring_mul c pp (ring_mul c z (ring_mul c z g))) bb:C`
  and lemma7 = RING_RULE
   `ring_sub c (ring_add c (ring_1 c) a) (ring_add c (ring_1 c) b) =
    ring_sub c a b:C`
  and lemma8 = RING_RULE `(a:C) = ring_add c (ring_sub c a b) b`
  and lemma9 = RING_RULE
   `ring_sub c aa tt =
    ring_add c (ring_sub c aa bb) (ring_sub c bb tt):C`
  and lemma10 = RING_RULE
   `ring_mul c (ring_add c (ring_1 c) y') w = ring_1 c
    ==> ring_sub c (ring_mul c (ring_add c (ring_1 c) y) w) (ring_1 c) =
        ring_mul c (ring_sub c y y') w:C`
  and lemma11 = RING_RULE
   `ring_mul c (ring_add c (ring_1 c) y) w = ring_1 c /\
    ring_mul c (ring_add c (ring_1 c) y') w = ring_1 c
    ==> y = (y':C)` in
  prove
 (`!(c:C ring) p ee (fl:num->C->bool) n z.
        prime p /\
        fl 0 = ring_carrier c /\
        (!m. ring_ideal c (fl m)) /\
        (!m. fl (SUC m) SUBSET fl m) /\
        (!m n x y. x IN fl m /\ y IN fl n ==> ring_mul c x y IN fl (m + n)) /\
        (!m x. x IN fl m ==> ring_mul c (ring_of_num c p) x IN fl (m + ee)) /\
        (!m x. x IN fl (m + ee)
               ==> ?q. q IN fl m /\ ring_mul c (ring_of_num c p) q = x) /\
        (!m x. x IN ring_carrier c /\
               ring_mul c (ring_of_num c p) x IN fl (m + ee) ==> x IN fl m) /\
        (!x. (!m. x IN fl m) ==> x = ring_0 c) /\
        (!s. (!j. s j IN ring_carrier c) /\
             (!j. ring_sub c (s(SUC j)) (s j) IN fl j)
             ==> ?a. a IN ring_carrier c /\ !j. ring_sub c a (s j) IN fl j) /\
        ee < (p - 1) * n /\ z IN fl n
        ==> ?!y. y IN fl n /\
                 ring_pow c (ring_add c (ring_1 c) y) p =
                 ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m n. m <= n ==> (fl:num->C->bool) n SUBSET fl m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_CHAIN_ANTIMONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m x. x IN (fl:num->C->bool) m ==> x IN ring_carrier c`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
   [UNDISCH_TAC `ee < (p - 1) * n` THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`y:C`; `y':C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier c /\ (y':C) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `fl:num->C->bool`; `y':C`]
      RING_FILTRATION_UNIT_ONE_ADD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `n:num`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
    MP_TAC lemma11 THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `ee:num`; `fl:num->C->bool`; `n:num`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1; lemma10; RING_MUL_POW] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[];
      UNDISCH_THEN
       `ring_pow c (ring_add c (ring_1 c) y') p:C =
        ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z)`
       (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_ADD; RING_1; RING_POW_ONE]]] THEN
  X_CHOOSE_THEN `s:num->C` STRIP_ASSUME_TAC
   (prove_recursive_functions_exist num_RECURSION
     `(s 0 = (z:C)) /\
      (!j. s (SUC j) =
           @y'. y' IN (fl:num->C->bool) n /\
                ring_sub (c:C ring) y' (s j) IN fl (n + j + 1) /\
                ring_sub c (ring_pow c (ring_add c (ring_1 c) y') p)
                           (ring_add c (ring_1 c)
                                       (ring_mul c (ring_of_num c p) z))
                IN fl ((n + j + 2) + ee))`) THEN
  SUBGOAL_THEN
   `!j. (s:num->C) j IN (fl:num->C->bool) n /\
        ring_sub c (ring_pow c (ring_add c (ring_1 c) (s j)) p)
                   (ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z))
        IN fl ((n + j + 1) + ee)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `(s:num->C) 0`)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:C ring`; `p:num`; `ring_1 c:C`; `z:C`]
        RING_PRIME_POW_ADD_SPLIT) THEN
      ASM_REWRITE_TAC[RING_1; RING_POW_ONE] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:C`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[lemma6; RING_OF_NUM; RING_POW] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `(fl:num->C->bool) ((n + n) + ee) SUBSET fl ((n + 0 + 1) + ee)`
        MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 2 &&
          not(can (find_term is_exists) (concl th)) &&
          is_binary "IN" (rand(snd(strip_forall(concl th)))) &&
          not(can (find_term ((=) `(<=):num->num->bool`)) (concl th)) &&
          not(can (find_term ((=) `ring_carrier (c:C ring)`)) (concl th))))
        THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN `(fl:num->C->bool) (p * n) SUBSET fl ((n + 0 + 1) + ee)`
        MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN
          SUBGOAL_THEN `p * n = (p - 1) * n + n` SUBST1_TAC THENL
           [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
            DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
             [MATCH_MP (ARITH_RULE `2 <= p ==> p = (p - 1) + 1`) th]) THEN
            REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES];
            ASM_ARITH_TAC];
          REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
          MATCH_MP_TAC RING_FILTRATION_POW_IN THEN ASM_REWRITE_TAC[]]];
      FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`;
                     `n:num`; `z:C`; `j:num`; `(s:num->C) j`]
        RING_FILTRATION_PTH_ROOT_STEP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SELECT_RULE) THEN
      FIRST_X_ASSUM(fun th ->
        if is_forall(concl th) &&
           can (find_term is_select) (concl th)
        then REWRITE_TAC[GSYM th] else failwith "") THEN
      REWRITE_TAC[ARITH_RULE `n + SUC j + 1 = n + j + 2`] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_sub c ((s:num->C) (SUC j)) (s j) IN (fl:num->C->bool) (n + j + 1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `ee:num`; `fl:num->C->bool`;
                   `n:num`; `z:C`; `j:num`; `(s:num->C) j`]
      RING_FILTRATION_PTH_ROOT_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    FIRST_X_ASSUM(fun th ->
      if is_forall(concl th) &&
         can (find_term is_select) (concl th)
      then REWRITE_TAC[GSYM th] else failwith "") THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:num->C` o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "s")) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_sub c ((s:num->C) (SUC j)) (s j)`))
          (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `n + j + 1`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
    REWRITE_TAC[ARITH_RULE `j <= n + j + 1`] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:C` THEN CONJ_TAC THENL
   [MP_TAC(INST [`(s:num->C) n`,`b:C`] lemma8) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`;
    `ring_pow c (ring_add c (ring_1 c) a) p:C`;
    `ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z):C`]
    RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_ADD; RING_1; RING_OF_NUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_eq(rand(snd(dest_forall(concl th)))))) THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(INST
   [`ring_pow c (ring_add c (ring_1 c) a) p:C`,`aa:C`;
    `ring_add c (ring_1 c) (ring_mul c (ring_of_num c p) z):C`,`tt:C`;
    `ring_pow c (ring_add c (ring_1 c) ((s:num->C) m)) p:C`,`bb:C`]
   lemma9) THEN
  SUBGOAL_THEN `(s:num->C) m IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_ADD; RING_1; RING_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_POW_SUB_IN_IDEAL THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; lemma7];
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
      is_forall(concl th) && is_conj(snd(dest_forall(concl th))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `(n + m + 1) + ee`] o
     check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
    REWRITE_TAC[ARITH_RULE `m <= (n + m + 1) + ee`] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The principal case: an integral domain r with a nonzero element t such    *)
(* that p = u t^ee for a unit u, filtered by the ideals (t^m).               *)
(* ------------------------------------------------------------------------- *)

let RING_PRINCIPAL_FILTRATION =
  let mem = prove
   (`!(r:A ring) t m x.
          t IN ring_carrier r
          ==> (x IN ideal_generated r {ring_pow r t m} <=>
               ?a. a IN ring_carrier r /\ x = ring_mul r (ring_pow r t m) a)`,
    SIMP_TAC[IDEAL_GENERATED_SING_ALT; RING_POW; IN_ELIM_THM] THEN
    MESON_TAC[])
  and lemma3 = RING_RULE
   `ring_mul r (ring_mul r t tm) a = ring_mul r tm (ring_mul r t a):A`
  and lemma4 = RING_RULE
   `ring_mul r (ring_mul r tm a) (ring_mul r tn b) =
    ring_mul r (ring_mul r tm tn) (ring_mul r a b):A`
  and lemma5 = RING_RULE
   `ring_mul r (ring_mul r u te) (ring_mul r tm a) =
    ring_mul r (ring_mul r tm te) (ring_mul r u a):A`
  and lemma6 = RING_RULE
   `ring_mul r u v = ring_1 r
    ==> ring_mul r (ring_mul r u te) (ring_mul r tm (ring_mul r v a)) =
        ring_mul r (ring_mul r tm te) a:A`
  and lemma7 = RING_RULE
   `ring_mul r (ring_mul r u te) x = ring_mul r (ring_mul r tm te) a
    ==> ring_mul r te (ring_mul r u x) = ring_mul r te (ring_mul r tm a):A`
  and lemma8 = RING_RULE
   `ring_mul r u v = ring_1 r /\ ring_mul r u x = ring_mul r tm a
    ==> x = ring_mul r tm (ring_mul r v a):A` in
  prove
 (`!(r:A ring) t p u ee.
        integral_domain r /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
        ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee)
        ==> ideal_generated r {ring_pow r t 0} = ring_carrier r /\
            (!m. ring_ideal r (ideal_generated r {ring_pow r t m})) /\
            (!m. ideal_generated r {ring_pow r t (SUC m)} SUBSET
                 ideal_generated r {ring_pow r t m}) /\
            (!m n x y. x IN ideal_generated r {ring_pow r t m} /\
                       y IN ideal_generated r {ring_pow r t n}
                       ==> ring_mul r x y IN
                           ideal_generated r {ring_pow r t (m + n)}) /\
            (!m x. x IN ideal_generated r {ring_pow r t m}
                   ==> ring_mul r (ring_of_num r p) x IN
                       ideal_generated r {ring_pow r t (m + ee)}) /\
            (!m x. x IN ideal_generated r {ring_pow r t (m + ee)}
                   ==> ?q. q IN ideal_generated r {ring_pow r t m} /\
                           ring_mul r (ring_of_num r p) q = x) /\
            (!m x. x IN ring_carrier r /\
                   ring_mul r (ring_of_num r p) x IN
                   ideal_generated r {ring_pow r t (m + ee)}
                   ==> x IN ideal_generated r {ring_pow r t m})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  SUBGOAL_THEN `!m. ring_pow r (t:A) m IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[mem; SUBSET; RING_POW_ADD] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_pow] THEN
    SIMP_TAC[IDEAL_GENERATED_SING_EQ_CARRIER; RING_1; RING_UNIT_1];
    REWRITE_TAC[ring_pow] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul r t a:A` THEN ASM_SIMP_TAC[RING_MUL; lemma3];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    EXISTS_TAC `ring_mul r a b:A` THEN ASM_SIMP_TAC[RING_MUL; lemma4];
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul r u a:A` THEN ASM_SIMP_TAC[RING_MUL; lemma5];
    REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul r (ring_pow r t m) (ring_mul r x a):A` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_mul r x a:A` THEN ASM_SIMP_TAC[RING_MUL];
      MP_TAC(INST [`x:A`,`v:A`; `ring_pow r (t:A) ee`,`te:A`;
                   `ring_pow r (t:A) m`,`tm:A`] lemma6) THEN
      ASM_SIMP_TAC[]];
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r x a:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(INST [`x:A`,`v:A`; `x':A`,`x:A`;
                 `ring_pow r (t:A) m`,`tm:A`] lemma8) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_pow r (t:A) ee`] THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    MP_TAC(INST [`x':A`,`x:A`; `ring_pow r (t:A) ee`,`te:A`;
                 `ring_pow r (t:A) m`,`tm:A`] lemma7) THEN
    ASM_SIMP_TAC[]]);;

let RING_PRINCIPAL_FILTRATION_COMPLETE = prove
 (`!(r:A ring) t.
        t IN ring_carrier r /\ adically_complete r (ideal_generated r {t})
        ==> (!x. (!m. x IN ideal_generated r {ring_pow r t m})
                 ==> x = ring_0 r) /\
            (!s. (!j. s j IN ring_carrier r) /\
                 (!j. ring_sub r (s(SUC j)) (s j) IN
                      ideal_generated r {ring_pow r t j})
                 ==> ?a. a IN ring_carrier r /\
                         !j. ring_sub r a (s j) IN
                             ideal_generated r {ring_pow r t j})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {t:A}`]
    ADICALLY_COMPLETE) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_POW_PRINCIPAL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_eq(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  MESON_TAC[RING_IDEAL_IDEAL_GENERATED; RING_IDEAL_IMP_SUBSET; SUBSET]);;

let RING_PTH_ROOT_OF_UNITY_NEAR_ONE = prove
 (`!(r:A ring) t p u ee n x.
        integral_domain r /\ prime p /\
        t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        (!x. (!m. x IN ideal_generated r {ring_pow r t m})
             ==> x = ring_0 r) /\
        ee < (p - 1) * n /\ x IN ring_carrier r /\
        ring_sub r x (ring_1 r) IN ideal_generated r {ring_pow r t n} /\
        ring_pow r x p = ring_1 r
        ==> x = ring_1 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ee:num`;
                 `\m. ideal_generated r {ring_pow r (t:A) m}`;
                 `n:num`; `x:A`]
    RING_FILTRATION_PTH_ROOT_OF_UNITY_TRIVIAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `p:num`; `u:A`; `ee:num`]
    RING_PRINCIPAL_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let RING_PTH_ROOT_NEAR_ONE = prove
 (`!(r:A ring) t p u ee n z.
        integral_domain r /\ prime p /\
        t IN ring_carrier r /\ ~(t = ring_0 r) /\ ring_unit r u /\
        ring_of_num r p = ring_mul r u (ring_pow r t ee) /\
        adically_complete r (ideal_generated r {t}) /\
        ee < (p - 1) * n /\ z IN ideal_generated r {ring_pow r t n}
        ==> ?!y. y IN ideal_generated r {ring_pow r t n} /\
                 ring_pow r (ring_add r (ring_1 r) y) p =
                 ring_add r (ring_1 r) (ring_mul r (ring_of_num r p) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ee:num`;
                 `\m. ideal_generated r {ring_pow r (t:A) m}`;
                 `n:num`; `z:A`]
    RING_FILTRATION_PTH_ROOT_EXISTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`; `p:num`; `u:A`; `ee:num`]
    RING_PRINCIPAL_FILTRATION) THEN
  MP_TAC(ISPECL [`r:A ring`; `t:A`] RING_PRINCIPAL_FILTRATION_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := principal_unit_powers_saved_interface;;
type_invention_error := principal_unit_powers_saved_tie;;
