(* ========================================================================= *)
(* Integer-valued parabolic homomorphisms on Gamma0(N), GENUS_LB and the     *)
(* Eichler-Shimura dimension.                                                *)
(*                                                                           *)
(*   INTEGER_LINEAR_SYSTEM_SPAN: for finitely many unknowns and any set of   *)
(*   integer equations, finitely many integer solutions span all complex     *)
(*   solutions.                                                              *)
(*                                                                           *)
(*   INTEGER_LINEAR_SYSTEM_RING_DESCENT: an integer equation implied over    *)
(*   the reals by a set of integer equations holds for every solution of     *)
(*   that set in an integral domain of characteristic zero.                  *)
(*                                                                           *)
(*   GAMMA0_PARABOLIC_HOMS_INTEGER_SPAN: there are finitely many             *)
(*   integer-valued parabolic homomorphisms Gamma0(N) -> C of which every    *)
(*   parabolic homomorphism is a complex combination (no presentation of     *)
(*   Gamma0(N) is needed).                                                   *)
(*                                                                           *)
(*   gamma0_genus_formula_le_dim_s2 N (the named hypothesis GENUS_LB): a     *)
(*   linearly independent family in S_2(Gamma0(N)) has at least              *)
(*   gamma0_genus_formula N members.                                         *)
(*                                                                           *)
(*   GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA: under GENUS_LB every parabolic    *)
(*   homomorphism is A |-> eperiod f A + cnj(eperiod g A) with f, g in       *)
(*   S_2(Gamma0(N)). GAMMA0_GENUS_LB_BASIS: such a family is a basis, of     *)
(*   gamma0_genus_formula N members. GAMMA0_EICHLER_SHIMURA_PERIODS_BASIS:   *)
(*   for a basis B of S_2(Gamma0(N)), the 2|B| homomorphisms                 *)
(*   eichler_shimura_period (f,b) are a basis of the parabolic               *)
(*   homomorphisms.                                                          *)
(*                                                                           *)
(* Integer systems. Induction on the unknowns: if some equation s has s(j0)  *)
(* /= 0, eliminate j0 with the equations s(j0) t - t(j0) s and extend each   *)
(* integer solution y' of the smaller system by y(j) = s(j0) y'(j) and y(j0) *)
(* = -sum s y'; otherwise add the unit vector at j0. The complex case splits *)
(* into real and imaginary parts (INTEGER_LINEAR_SYSTEM_REAL_SPAN).          *)
(*                                                                           *)
(* Parabolic homomorphisms. Each A in Gamma0(N) has integer coordinates e_A  *)
(* at the generators gamma0gens N with fhom A = sum_g e_A(g) fhom(g) for     *)
(* every homomorphism fhom (GAMMA0_HOM_COORDS). The vectors e_(AB) - e_A -   *)
(* e_B and e_P (P parabolic) form an integer system; its integer solutions y *)
(* give the integer-valued parabolic homomorphisms A |-> sum_g e_A(g) y(g),  *)
(* and the values of a parabolic homomorphism at the generators form a       *)
(* complex solution.                                                         *)
(*                                                                           *)
(* GAMMA0_HOM_COORDS_RING: the same coordinates e_A serve for                *)
(* homomorphisms into the additive group of any ring.                        *)
(*                                                                           *)
(* GENUS_LB. The Eichler-Shimura family of an independent family B has 2|B|  *)
(* >= 2 gamma0_genus_formula N independent members                           *)
(* (GAMMA0_EICHLER_SHIMURA_PERIODS_INDEPENDENT), so it spans the parabolic   *)
(* homomorphisms (GAMMA0_PARABOLIC_HOMS_MAXIMAL_SPAN: adding one more        *)
(* homomorphism, indexed by NONE, would exceed GAMMA0_PARABOLIC_HOMS_BOUND), *)
(* and EICHLER_SHIMURA_PERIOD_VSUM writes a combination of the family as     *)
(* eperiod f + cnj o eperiod g.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

needs "FLT/mf_esinj.ml";;
needs "Library/ringtheory.ml";;
let mf_parlattice_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integer linear systems: the complex solutions are spanned by finitely     *)
(* many integer solutions.                                                   *)
(* ------------------------------------------------------------------------- *)

let INTEGER_LINEAR_SYSTEM_REAL_SPAN = prove
 (`!J:K->bool.
        FINITE J
        ==> !S:(K->real)->bool.
              (!s j. s IN S /\ j IN J ==> integer(s j))
              ==> ?n (y:num->K->real).
              (!k j. k IN 1..n /\ j IN J ==> integer(y k j)) /\
              (!k s. k IN 1..n /\ s IN S ==> sum J (\j. s j * y k j) = &0) /\
              (!x. (!s. s IN S ==> sum J (\j. s j * x j) = &0)
                   ==> ?c. !j. j IN J ==> x j = sum (1..n) (\k. c k * y k j))`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `\k:num j:K. &0`] THEN
    REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j0:K`; `J:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `S:(K->real)->bool` THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!s x. s IN S
          ==> sum (j0 INSERT J) (\j. s j * x j) =
              s j0 * x j0 + sum J (\j:K. s j * x j)`
  (LABEL_TAC "ins") THENL [ASM_SIMP_TAC[SUM_CLAUSES]; ALL_TAC] THEN
  ASM_CASES_TAC `?s:K->real. s IN S /\ ~(s j0 = &0)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `s0:K->real` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "IH" (MP_TAC o SPEC
      `IMAGE (\t:K->real. \j. s0 j0 * t j - t j0 * s0 j) S`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `y:num->K->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Y")
       (LABEL_TAC "X"))))) THEN
    SUBGOAL_THEN
     `!t z. (t:K->real) IN S
            ==> sum J (\j:K. ((s0:K->real) j0 * t j - t j0 * s0 j) *
                              (z:K->real) j) =
                s0 j0 * sum J (\j. t j * z j) -
                t j0 * sum J (\j. s0 j * z j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_SUB] THEN
      MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`;
      `\k j. if j = j0 then --(sum J (\j:K. s0 j * y k j))
             else s0 j0 * (y:num->K->real) k j`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`k:num`; `j:K`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[INTEGER_NEG] THEN MATCH_MP_TAC INTEGER_SUM THEN
        ASM_SIMP_TAC[INTEGER_CLOSED];
        DISCH_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED]];
      MAP_EVERY X_GEN_TAC [`k:num`; `t:K->real`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `sum J (\j:K. t j * (if j = j0 then --(sum J (\j. s0 j * y k j))
                            else s0 j0 * y k j)) =
        s0 j0 * sum J (\j. t j * (y:num->K->real) k j)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
        X_GEN_TAC `j:K` THEN DISCH_TAC THEN
        SUBGOAL_THEN `~(j:K = j0)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SMT_TAC[]; REAL_ARITH_TAC];
        ALL_TAC] THEN
      USE_THEN "Y" (MP_TAC o SPECL
        [`k:num`; `\j:K. (s0:K->real) j0 * t j - t j0 * s0 j`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `t:K->real` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[] THEN REAL_ARITH_TAC];
      X_GEN_TAC `x:K->real` THEN DISCH_THEN(LABEL_TAC "xs") THEN
      USE_THEN "X" (MP_TAC o SPEC `x:K->real`) THEN ANTS_TAC THENL
       [X_GEN_TAC `t:K->real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `t:K->real`) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s0:K->real`) THEN
        ASM_SIMP_TAC[] THEN CONV_TAC REAL_RING;
        DISCH_THEN(X_CHOOSE_TAC `c:num->real`)] THEN
      EXISTS_TAC `\k. (c:num->real) k / (s0:K->real) j0` THEN
      X_GEN_TAC `j:K` THEN STRIP_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o rhs o concl)) THEN
        REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `sum J (\j. (s0:K->real) j * x j) =
          sum (1..n) (\k. c k * sum J (\j. s0 j * y k j))`
        ASSUME_TAC THENL
         [TRANS_TAC EQ_TRANS
           `sum J (\j. sum (1..n) (\k. (s0:K->real) j * (c k * y k j)))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[SUM_LMUL]; ALL_TAC] THEN
          MP_TAC(ISPECL
           [`\j:K k:num. (s0:K->real) j * ((c:num->real) k * y k j)`;
            `J:K->bool`; `1..n`] SUM_SWAP) THEN
          ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
          REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `sum (1..n) (\k. c k / (s0:K->real) j0 *
                          --sum J (\j. s0 j * (y:num->K->real) k j)) =
          --inv(s0 j0) * sum (1..n) (\k. c k * sum J (\j. s0 j * y k j))`
        SUBST1_TAC THENL
         [ONCE_REWRITE_TAC[GSYM SUM_LMUL] THEN
          MATCH_MP_TAC SUM_EQ_NUMSEG THEN
          REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        USE_THEN "xs" (MP_TAC o SPEC `s0:K->real`) THEN
        USE_THEN "ins" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `(s0:K->real) IN S`)]) THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((s0:K->real) j0 = &0)` THEN CONV_TAC REAL_FIELD;
        SUBGOAL_THEN `~(j:K = j0)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `~((s0:K->real) j0 = &0)` THEN CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; TAUT
    `~(p /\ ~q) <=> p ==> q`]) THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `S:(K->real)->bool`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `y:num->K->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Y")
     (LABEL_TAC "X"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC n`;
    `\k j. if k = SUC n then (if j = j0 then &1 else &0)
           else if j = j0 then &0 else (y:num->K->real) k j`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`k:num`; `j:K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_CASES_TAC `k = SUC n` THEN ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
      ASM_CASES_TAC `j:K = j0` THEN ASM_REWRITE_TAC[INTEGER_CLOSED] THEN
      DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `k IN 1..SUC n` THEN UNDISCH_TAC `~(k = SUC n)` THEN
      REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`k:num`; `t:K->real`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN
    SUBGOAL_THEN
     `!j:K. j IN J ==> ~(j = j0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `k = SUC n` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[REAL_MUL_RZERO];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `sum J (\j. t j * (y:num->K->real) k j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
      USE_THEN "Y" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `k IN 1..SUC n` THEN UNDISCH_TAC `~(k = SUC n)` THEN
      REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC];
    X_GEN_TAC `x:K->real` THEN DISCH_TAC THEN
    USE_THEN "X" (MP_TAC o SPEC `x:K->real`) THEN ANTS_TAC THENL
     [X_GEN_TAC `t:K->real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t:K->real`) THEN
      ASM_SIMP_TAC[REAL_MUL_LZERO; REAL_ADD_LID];
      DISCH_THEN(X_CHOOSE_TAC `c:num->real`)] THEN
    EXISTS_TAC `\k. if k = SUC n then (x:K->real) j0 else c k` THEN
    REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`] THEN
    SUBGOAL_THEN
     `!j. sum (1..n) (\k. (if k = SUC n then (x:K->real) j0 else c k) *
                          (if k = SUC n then (if j = j0 then &1 else &0)
                           else if j = j0 then &0 else y k j)) =
          sum (1..n) (\k. c k * (if j = j0 then &0 else y k j))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
      SIMP_TAC[ARITH_RULE `k <= n ==> ~(k = SUC n)`];
      ALL_TAC] THEN
    X_GEN_TAC `j:K` THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[REAL_MUL_RZERO; SUM_0; REAL_ADD_LID; REAL_MUL_RID];
      SUBGOAL_THEN `~(j:K = j0)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_ADD_RID]]]);;

(* Implied integer linear relations hold for families in any integral        *)
(* domain of characteristic zero, not only over the reals.                   *)

let INTEGER_LINEAR_SYSTEM_RING_DESCENT =
  let ILS_RING_DESCENT_CORE = prove
   (`!O:R ring.
       integral_domain O /\ ring_char O = 0
       ==> !J:K->bool.
             FINITE J
             ==> !(S:(K->int)->bool) (b:K->int) (x:K->R).
                   (!y:K->real.
                      (!s. s IN S ==> sum J (\j. real_of_int(s j) * y j) = &0)
                      ==> sum J (\j. real_of_int(b j) * y j) = &0) /\
                   (!j. j IN J ==> x j IN ring_carrier O) /\
                   (!s. s IN S
                        ==> ring_sum O J (\j. ring_mul O (ring_of_int O (s j))
                          (x j)) =
                            ring_0 O)
                   ==> ring_sum O J (\j. ring_mul O (ring_of_int O (b j)) (x j))
                     =
                       ring_0 O`,
    GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_CLAUSES]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j0:K`; `J:K->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
    MAP_EVERY X_GEN_TAC [`S:(K->int)->bool`; `b:K->int`; `x:K->R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "R")
     (CONJUNCTS_THEN2 (LABEL_TAC "X") (LABEL_TAC "O"))) THEN
    SUBGOAL_THEN
     `(x:K->R) j0 IN ring_carrier O /\
      !j:K. j IN J ==> (x:K->R) j IN ring_carrier O`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "X" (fun th -> SIMP_TAC[th; IN_INSERT]); ALL_TAC] THEN
    SUBGOAL_THEN `!f:K->real. sum ((j0:K) INSERT J) f = f j0 + sum J f`
    (LABEL_TAC "insR") THENL
     [SIMP_TAC[SUM_CLAUSES; ASSUME `FINITE(J:K->bool)`; ASSUME `~((j0:K) IN
       J)`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!c:K->int.
        ring_sum O ((j0:K) INSERT J)
          (\j. ring_mul O (ring_of_int O (c j)) ((x:K->R) j)) =
        ring_add O (ring_mul O (ring_of_int O (c j0)) (x j0))
                   (ring_sum O J (\j. ring_mul O (ring_of_int O (c j)) (x j)))`
    (LABEL_TAC "insO") THENL
     [GEN_TAC THEN
      SIMP_TAC[RING_SUM_CLAUSES; ASSUME `FINITE(J:K->bool)`;
               ASSUME `~((j0:K) IN J)`; RING_MUL; RING_OF_INT;
               ASSUME `(x:K->R) j0 IN ring_carrier O`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:int) (d:int) (u:K->int) (v:K->int).
        ring_sum O (J:K->bool)
          (\j. ring_mul O (ring_of_int O (c * u j - d * v j)) ((x:K->R) j)) =
        ring_sub O
         (ring_mul O (ring_of_int O c)
            (ring_sum O J (\j. ring_mul O (ring_of_int O (u j)) (x j))))
         (ring_mul O (ring_of_int O d)
            (ring_sum O J (\j. ring_mul O (ring_of_int O (v j)) (x j))))`
    (LABEL_TAC "lin") THENL
     [REPEAT GEN_TAC THEN
      SIMP_TAC[GSYM RING_SUM_LMUL; RING_OF_INT; RING_MUL;
               ASSUME `FINITE(J:K->bool)`;
               ASSUME `!j:K. j IN J ==> (x:K->R) j IN ring_carrier O`] THEN
      SUBGOAL_THEN
       `!(c:int) (u:K->int) (j:K).
          j IN J
          ==> ring_mul O (ring_of_int O c)
                (ring_mul O (ring_of_int O (u j)) ((x:K->R) j)) IN ring_carrier
                  O`
      (fun th -> SIMP_TAC[GSYM RING_SUM_SUB; th; ASSUME `FINITE(J:K->bool)`])
        THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; RING_OF_INT]; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) (a:A) (b:A) (c:A) (d:A) (z:A).
          a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
          d IN ring_carrier r /\ z IN ring_carrier r
          ==> ring_mul r (ring_sub r (ring_mul r a b) (ring_mul r c d)) z =
              ring_sub r (ring_mul r a (ring_mul r b z))
                         (ring_mul r c (ring_mul r d z))`) THEN
      ASM_SIMP_TAC[RING_OF_INT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:int) (d:int) (u:K->int) (v:K->int) (y:K->real).
        sum (J:K->bool) (\j. real_of_int(c * u j - d * v j) * y j) =
        real_of_int c * sum J (\j. real_of_int(u j) * y j) -
        real_of_int d * sum J (\j. real_of_int(v j) * y j)`
    (LABEL_TAC "linR") THENL
     [REPEAT GEN_TAC THEN
      SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_SUB; ASSUME `FINITE(J:K->bool)`] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[int_sub_th; int_mul_th] THEN CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(f:K->real) (A:real) (g:K->real).
        sum (J:K->bool) (\j. f j * (if j = j0 then A else g j)) =
        sum J (\j. f j * g j)`
    (LABEL_TAC "cnd") THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((j:K) = j0)` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `~((j0:K) IN J)` THEN UNDISCH_TAC `(j:K) IN J` THEN
        MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!f:K->real. sum (J:K->bool) (\j. f j * (if j = j0 then &1 else &0)) = &0`
    (LABEL_TAC "cnd0") THENL
     [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((j:K) = j0)` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO])
        THEN
      UNDISCH_TAC `~((j0:K) IN J)` THEN UNDISCH_TAC `(j:K) IN J` THEN
        MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `?s0:K->int. s0 IN (S:(K->int)->bool) /\ ~(s0 (j0:K) = &0)`
      THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `s0:K->int` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `~(real_of_int((s0:K->int) j0) = &0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
      REMOVE_THEN "IH" (MP_TAC o SPECL
       [`IMAGE (\t:K->int. \j:K. (s0:K->int) j0 * t j - t j0 * s0 j)
               (S:(K->int)->bool)`;
        `\j:K. (s0:K->int) j0 * (b:K->int) j - b j0 * s0 j`; `x:K->R`]) THEN
      REWRITE_TAC[FORALL_IN_IMAGE;
                  ASSUME `!j:K. j IN J ==> (x:K->R) j IN ring_carrier O`] THEN
      USE_THEN "lin" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "linR" (fun th -> REWRITE_TAC[th]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `y:K->real` THEN DISCH_THEN(LABEL_TAC "Y") THEN
          USE_THEN "R" (MP_TAC o SPEC
           `\j:K. if j = j0
                  then --(sum J (\j. real_of_int((s0:K->int) j) * (y:K->real)
                    j)) /
                       real_of_int(s0 j0)
                  else y j`) THEN
          USE_THEN "insR" (fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "cnd" (fun th -> REWRITE_TAC[th]) THEN
          ANTS_TAC THENL
           [X_GEN_TAC `t:K->int` THEN DISCH_TAC THEN
            USE_THEN "Y" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(t:K->int) IN
              S`))) THEN DISCH_TAC THEN
            UNDISCH_TAC `~(real_of_int((s0:K->int) j0) = &0)` THEN
            POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD;
            DISCH_TAC THEN
            UNDISCH_TAC `~(real_of_int((s0:K->int) j0) = &0)` THEN
            POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD];
          X_GEN_TAC `t:K->int` THEN DISCH_TAC THEN
          USE_THEN "O" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(t:K->int) IN
            S`))) THEN
          USE_THEN "O" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(s0:K->int) IN
            S`))) THEN
          USE_THEN "insO" (fun th -> REWRITE_TAC[th]) THEN
          MATCH_MP_TAC(RING_RULE
           `!(r:A ring) (a:A) (c:A) (z:A) (tt:A) (ss:A).
              a IN ring_carrier r /\ c IN ring_carrier r /\ z IN ring_carrier r
                /\
              tt IN ring_carrier r /\ ss IN ring_carrier r
              ==> ring_add r (ring_mul r a z) ss = ring_0 r
                  ==> ring_add r (ring_mul r c z) tt = ring_0 r
                      ==> ring_sub r (ring_mul r a tt) (ring_mul r c ss) =
                          ring_0 r`) THEN
          ASM_SIMP_TAC[RING_OF_INT; RING_SUM]];
        DISCH_TAC THEN USE_THEN "insO" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "O" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(s0:K->int) IN S`)))
          THEN
        USE_THEN "insO" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul O (ring_of_int O ((s0:K->int) j0))
            (ring_add O (ring_mul O (ring_of_int O ((b:K->int) j0)) ((x:K->R)
              j0))
               (ring_sum O J (\j:K. ring_mul O (ring_of_int O (b j)) (x j)))) =
          ring_0 O`
        MP_TAC THENL
         [ALL_TAC;
          SUBGOAL_THEN
           `ring_add O (ring_mul O (ring_of_int O ((b:K->int) j0)) ((x:K->R)
             j0))
              (ring_sum O J (\j:K. ring_mul O (ring_of_int O (b j)) (x j)))
            IN ring_carrier O`
          ASSUME_TAC THENL
           [MATCH_MP_TAC RING_ADD THEN ASM_SIMP_TAC[RING_MUL; RING_OF_INT;
             RING_SUM];
            ALL_TAC]] THENL
         [MATCH_MP_TAC(RING_RULE
           `!(r:A ring) (a:A) (c:A) (z:A) (bb:A) (ss:A).
              (a IN ring_carrier r /\ c IN ring_carrier r /\ z IN ring_carrier r
                /\
               bb IN ring_carrier r /\ ss IN ring_carrier r) /\
              ring_sub r (ring_mul r a bb) (ring_mul r c ss) = ring_0 r /\
              ring_add r (ring_mul r a z) ss = ring_0 r
              ==> ring_mul r a (ring_add r (ring_mul r c z) bb) = ring_0 r`)
                THEN
          EXISTS_TAC
           `ring_sum O J (\j:K. ring_mul O (ring_of_int O ((s0:K->int) j))
             ((x:K->R) j))` THEN
          ASM_SIMP_TAC[RING_OF_INT; RING_SUM];
          ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_INT;
            RING_OF_INT_EQ_0_CHAR_0]]];
      UNDISCH_TAC `~(?s0:K->int. s0 IN (S:(K->int)->bool) /\ ~(s0 (j0:K) = &0))`
        THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> (a ==> b)`] THEN
      DISCH_THEN(LABEL_TAC "z") THEN
      SUBGOAL_THEN `(b:K->int) j0 = &0` ASSUME_TAC THENL
       [USE_THEN "R" (MP_TAC o SPEC `\j:K. if j = j0 then &1 else &0:real`) THEN
        USE_THEN "insR" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "cnd0" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[REAL_MUL_RID; REAL_ADD_RID] THEN
        ANTS_TAC THENL
         [X_GEN_TAC `t:K->int` THEN DISCH_TAC THEN
          USE_THEN "z" (fun th -> REWRITE_TAC[MATCH_MP th
            (ASSUME `(t:K->int) IN S`)]) THEN
          REWRITE_TAC[int_of_num_th];
          REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]];
        ALL_TAC] THEN
      REMOVE_THEN "IH" (MP_TAC o SPECL
       [`S:(K->int)->bool`; `b:K->int`; `x:K->R`]) THEN
      REWRITE_TAC[ASSUME `!j:K. j IN J ==> (x:K->R) j IN ring_carrier O`] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `y:K->real` THEN DISCH_TAC THEN
          USE_THEN "R" (MP_TAC o SPEC `\j:K. if j = j0 then &0 else (y:K->real)
            j`) THEN
          USE_THEN "insR" (fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "cnd" (fun th -> REWRITE_TAC[th]) THEN
          ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID];
          X_GEN_TAC `t:K->int` THEN DISCH_TAC THEN
          USE_THEN "O" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(t:K->int) IN
            S`))) THEN
          USE_THEN "insO" (fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "z" (fun th -> REWRITE_TAC[MATCH_MP th
            (ASSUME `(t:K->int) IN S`)]) THEN
          ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_ADD_LZERO;
            RING_SUM]];
        DISCH_TAC THEN USE_THEN "insO" (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_ADD_LZERO; RING_0]]])
          in
  prove
   (`!(J:K->bool) (S:(K->int)->bool) (b:K->int) (O:R ring) (x:K->R).
       FINITE J /\ integral_domain O /\ ring_char O = 0 /\
       (!y:K->real. (!s. s IN S ==> sum J (\j. real_of_int(s j) * y j) = &0)
                    ==> sum J (\j. real_of_int(b j) * y j) = &0) /\
       (!j. j IN J ==> x j IN ring_carrier O) /\
       (!s. s IN S ==> ring_sum O J (\j. ring_mul O (ring_of_int O (s j)) (x j))
         = ring_0 O)
       ==> ring_sum O J (\j. ring_mul O (ring_of_int O (b j)) (x j)) = ring_0
         O`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `O:R ring` ILS_RING_DESCENT_CORE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `J:K->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`S:(K->int)->bool`; `b:K->int`; `x:K->R`]) THEN
    ASM_REWRITE_TAC[]);;

let INTEGER_LINEAR_SYSTEM_SPAN = prove
 (`!J:K->bool.
        FINITE J
        ==> !S:(K->real)->bool.
              (!s j. s IN S /\ j IN J ==> integer(s j))
              ==> ?n (y:num->K->real).
                    (!k j. k IN 1..n /\ j IN J ==> integer(y k j)) /\
                    (!k s. k IN 1..n /\ s IN S
                           ==> sum J (\j. s j * y k j) = &0) /\
                    (!x. (!s. s IN S
                              ==> vsum J (\j. Cx(s j) * x j) = Cx(&0))
                         ==> ?c. !j. j IN J
                                     ==> x j =
                                         vsum (1..n) (\k. c k * Cx(y k j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `J:K->bool` INTEGER_LINEAR_SYSTEM_REAL_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `S:(K->real)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:num->K->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "X"))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:K->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> sum J (\j:K. s j * Re((x:K->complex) j)) = &0 /\
            sum J (\j. s j * Im(x j)) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:K->real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:K->real`) THEN
    ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN
    ASM_SIMP_TAC[RE_VSUM; IM_VSUM; RE_MUL_CX; IM_MUL_CX];
    ALL_TAC] THEN
  USE_THEN "X" (MP_TAC o SPEC `\j:K. Re((x:K->complex) j)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` (ASSUME_TAC o BETA_RULE)) THEN
  USE_THEN "X" (MP_TAC o SPEC `\j:K. Im((x:K->complex) j)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->real` (ASSUME_TAC o BETA_RULE)) THEN
  EXISTS_TAC `\k. Cx((a:num->real) k) + (ii:complex) * Cx(b k)` THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_EQ; RE_VSUM; IM_VSUM; FINITE_NUMSEG; RE_MUL_CX;
               IM_MUL_CX; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
               IM_MUL_II] THEN
  REWRITE_TAC[REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates of homomorphisms on Gamma0(N) at the generators, and the      *)
(* integer-valued parabolic homomorphisms that span all of them.             *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HOM_COORDS = prove
 (`!N A. ~(N = 0) /\ A IN congruence_subgroup_0 N
         ==> ?e. !fhom:mat2->complex.
                   (!x y. x IN congruence_subgroup_0 N /\
                    y IN congruence_subgroup_0 N
                          ==> fhom(ring_matrix_mul integer_ring x y) =
                              fhom x + fhom y)
                   ==> fhom A = vsum (gamma0gens N)
                                     (\g. Cx(real_of_int(e g)) * fhom g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAMMA0GENS) THEN
  UNDISCH_TAC `(A:mat2) IN congruence_subgroup_0 N` THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  MATCH_MP_TAC GAMMA0_INDUCT_GENS THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    EXISTS_TAC `\g:mat2. if g = x then &1 else &0:int` THEN
    X_GEN_TAC `fhom:mat2->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; COMPLEX_MUL_LID;
                COMPLEX_MUL_LZERO] THEN
    SUBGOAL_THEN
     `vsum (gamma0gens N)
           (\g. if g = x then (fhom:mat2->complex) g else Cx(&0)) =
      vsum (gamma0gens N) (\g. if g = x then fhom x else vec 0)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    EXISTS_TAC `\g:mat2. &0:int` THEN
    X_GEN_TAC `fhom:mat2->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`congruence_subgroup_0 N`; `fhom:mat2->complex`]
           SL2Z_ADDITIVE_ID) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    X_GEN_TAC `x:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `e:mat2->int` (LABEL_TAC "e"))) THEN
    EXISTS_TAC `\g. --((e:mat2->int) g)` THEN
    X_GEN_TAC `fhom:mat2->complex` THEN DISCH_THEN(LABEL_TAC "add") THEN
    MP_TAC(ISPECL [`congruence_subgroup_0 N`; `fhom:mat2->complex`; `x:mat2`]
                  SL2Z_ADDITIVE_ADJ) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "e" (MP_TAC o SPEC `fhom:mat2->complex`) THEN
    USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[int_neg_th; CX_NEG; COMPLEX_MUL_LNEG; VSUM_NEG];
    MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u1:mat2->int` (LABEL_TAC "u1"))
                      (X_CHOOSE_THEN `u2:mat2->int` (LABEL_TAC "u2"))))) THEN
    EXISTS_TAC `\g. (u1:mat2->int) g + u2 g` THEN
    X_GEN_TAC `fhom:mat2->complex` THEN DISCH_THEN(LABEL_TAC "add") THEN
    USE_THEN "add" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(x:mat2) IN congruence_subgroup_0 N`)
            (ASSUME `(y:mat2) IN congruence_subgroup_0 N`))]) THEN
    REMOVE_THEN "u1" (MP_TAC o SPEC `fhom:mat2->complex`) THEN
    REMOVE_THEN "u2" (MP_TAC o SPEC `fhom:mat2->complex`) THEN
    USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_ADD; ASSUME `FINITE(gamma0gens N)`] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[int_add_th; CX_ADD] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

(* The same integer coordinates serve for homomorphisms into the additive    *)
(* group of any ring.                                                        *)

let GAMMA0_HOM_COORDS_RING = prove
 (`!N A. ~(N = 0) /\ A IN congruence_subgroup_0 N
         ==> ?e. (!fhom:mat2->complex.
                    (!x y. x IN congruence_subgroup_0 N /\
                     y IN congruence_subgroup_0 N
                         ==> fhom(ring_matrix_mul integer_ring x y)
                      = fhom x + fhom y)
                    ==> fhom A =
                        vsum (gamma0gens N) (\g. Cx(real_of_int(e g)) *
                      fhom g)) /\
                 (!(O:R ring) (fhom:mat2->R).
                    (!x. x IN congruence_subgroup_0 N
                     ==> fhom x IN ring_carrier O) /\
                    (!x y. x IN congruence_subgroup_0 N /\
                     y IN congruence_subgroup_0 N
                           ==> fhom(ring_matrix_mul integer_ring x y) =
                               ring_add O (fhom x) (fhom
                             y))
                    ==> fhom A = ring_sum O (gamma0gens N)
                                   (\g. ring_mul O (ring_of_int O (e g)) (fhom
                                     g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAMMA0GENS) THEN
  MP_TAC(MATCH_MP SUBGROUP_SL2Z
         (SPEC `N:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0)) THEN STRIP_TAC
    THEN
  SUBGOAL_THEN
   `!(O:R ring) (fhom:mat2->R).
      (!x. x IN congruence_subgroup_0 N ==> fhom x IN ring_carrier O) /\
      (!x y. x IN congruence_subgroup_0 N /\ y IN congruence_subgroup_0 N
             ==> fhom(ring_matrix_mul integer_ring x y) =
                 ring_add O (fhom x) (fhom y))
      ==> fhom (ring_matrix_1 integer_ring) = ring_0 O /\
          !x. x IN congruence_subgroup_0 N
              ==> fhom(mat2_adj x) = ring_neg O (fhom x)`
  (LABEL_TAC "homO") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(fhom:mat2->R) (ring_matrix_1 integer_ring) =
        ring_0 O` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP
        (CONJ (ASSUME `ring_matrix_1 integer_ring IN congruence_subgroup_0 N`)
         (ASSUME `ring_matrix_1 integer_ring IN congruence_subgroup_0 N`)) o
        SPECL
        [`(ring_matrix_1 integer_ring:mat2)`;
         `(ring_matrix_1 integer_ring:mat2)`]) THEN
      REWRITE_TAC[INTEGER_MATRIX_MUL_LID] THEN
      MATCH_MP_TAC(RING_RULE
       `!(r:A ring) (a:A). a IN ring_carrier r ==> a = ring_add r a a ==> a =
         ring_0 r`) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:mat2`; `mat2_adj x`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring x (mat2_adj x) =
        ring_matrix_1 integer_ring` SUBST1_TAC THENL
     [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN MATCH_MP_TAC SL2Z_DET THEN
      UNDISCH_TAC `(x:mat2) IN congruence_subgroup_0 N` THEN
      UNDISCH_TAC `congruence_subgroup_0 N SUBSET
          group_carrier modular_group` THEN REWRITE_TAC[SUBSET] THEN
        MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!(r:A ring) (a:A) (b:A). a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_0 r = ring_add r a b ==> b = ring_neg r a`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(A:mat2) IN congruence_subgroup_0 N` THEN
  SPEC_TAC(`A:mat2`,`A:mat2`) THEN
  MATCH_MP_TAC GAMMA0_INDUCT_GENS THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    EXISTS_TAC `\g:mat2. if g = x then &1 else &0:int` THEN CONJ_TAC THENL
     [X_GEN_TAC `fhom:mat2->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; COMPLEX_MUL_LID;
                  COMPLEX_MUL_LZERO] THEN
      SUBGOAL_THEN
       `vsum (gamma0gens N)
             (\g. if g = x then (fhom:mat2->complex) g else Cx(&0)) =
        vsum (gamma0gens N) (\g. if g = x then fhom x else vec 0)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0];
        ASM_REWRITE_TAC[VSUM_DELTA]];
      MAP_EVERY X_GEN_TAC [`O:R ring`; `fhom:mat2->R`] THEN STRIP_TAC THEN
      REMOVE_THEN "homO" (K ALL_TAC) THEN
      SUBGOAL_THEN `!g:mat2. g IN gamma0gens N ==> (fhom:mat2->R) g IN
        ring_carrier O`
      ASSUME_TAC THENL
       [UNDISCH_TAC `gamma0gens N SUBSET congruence_subgroup_0 N` THEN
        UNDISCH_TAC `!x. x IN congruence_subgroup_0 N
            ==> (fhom:mat2->R) x IN ring_carrier O`
          THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sum O (gamma0gens N)
          (\g. ring_mul O (ring_of_int O (if g = x then &1 else &0))
                 ((fhom:mat2->R) g)) =
        ring_sum O (gamma0gens N) (\g. if g = x then fhom x else ring_0 O)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; RING_MUL_LID;
          RING_MUL_LZERO];
        ASM_SIMP_TAC[RING_SUM_DELTA]]];
    EXISTS_TAC `\g:mat2. &0:int` THEN CONJ_TAC THENL
     [X_GEN_TAC `fhom:mat2->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`congruence_subgroup_0 N`; `fhom:mat2->complex`]
             SL2Z_ADDITIVE_ID) THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
      MAP_EVERY X_GEN_TAC [`O:R ring`; `fhom:mat2->R`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `!g:mat2. g IN gamma0gens N ==> (fhom:mat2->R) g IN
        ring_carrier O`
      ASSUME_TAC THENL
       [UNDISCH_TAC `gamma0gens N SUBSET congruence_subgroup_0 N` THEN
        UNDISCH_TAC `!x. x IN congruence_subgroup_0 N
            ==> (fhom:mat2->R) x IN ring_carrier O`
          THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "homO" (MP_TAC o SPECL [`O:R ring`; `fhom:mat2->R`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      REWRITE_TAC[RING_OF_INT_0] THEN
      SUBGOAL_THEN
       `ring_sum O (gamma0gens N) (\g. ring_mul O (ring_0 O) ((fhom:mat2->R) g))
         =
        ring_sum O (gamma0gens N) (\g:mat2. ring_0 O)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO];
        REWRITE_TAC[RING_SUM_0]]];
    X_GEN_TAC `x:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `e:mat2->int`
       (CONJUNCTS_THEN2 (LABEL_TAC "eC") (LABEL_TAC "eO")))) THEN
    EXISTS_TAC `\g. --((e:mat2->int) g)` THEN CONJ_TAC THENL
     [X_GEN_TAC `fhom:mat2->complex` THEN DISCH_THEN(LABEL_TAC "add") THEN
      MP_TAC(ISPECL [`congruence_subgroup_0 N`; `fhom:mat2->complex`; `x:mat2`]
                    SL2Z_ADDITIVE_ADJ) THEN
      ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "eC" (MP_TAC o SPEC `fhom:mat2->complex`) THEN
      USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[int_neg_th; CX_NEG; COMPLEX_MUL_LNEG; VSUM_NEG];
      MAP_EVERY X_GEN_TAC [`O:R ring`; `fhom:mat2->R`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `!g:mat2. g IN gamma0gens N ==> (fhom:mat2->R) g IN
        ring_carrier O`
      ASSUME_TAC THENL
       [UNDISCH_TAC `gamma0gens N SUBSET congruence_subgroup_0 N` THEN
        UNDISCH_TAC `!x. x IN congruence_subgroup_0 N
            ==> (fhom:mat2->R) x IN ring_carrier O`
          THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "homO" (MP_TAC o SPECL [`O:R ring`; `fhom:mat2->R`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "eO" (MP_TAC o SPECL [`O:R ring`; `fhom:mat2->R`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sum O (gamma0gens N)
          (\g. ring_mul O (ring_of_int O (--((e:mat2->int) g))) ((fhom:mat2->R)
            g)) =
        ring_sum O (gamma0gens N)
          (\g. ring_neg O (ring_mul O (ring_of_int O (e g)) (fhom g)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_OF_INT_NEG; RING_MUL_LNEG;
          RING_OF_INT];
        ASM_SIMP_TAC[RING_SUM_NEG; RING_MUL; RING_OF_INT]]];
    MAP_EVERY X_GEN_TAC [`x:mat2`; `y:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u1:mat2->int`
          (CONJUNCTS_THEN2 (LABEL_TAC "u1C") (LABEL_TAC "u1O")))
       (X_CHOOSE_THEN `u2:mat2->int`
          (CONJUNCTS_THEN2 (LABEL_TAC "u2C") (LABEL_TAC "u2O")))))) THEN
    EXISTS_TAC `\g. (u1:mat2->int) g + u2 g` THEN CONJ_TAC THENL
     [X_GEN_TAC `fhom:mat2->complex` THEN DISCH_THEN(LABEL_TAC "add") THEN
      USE_THEN "add" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(x:mat2) IN congruence_subgroup_0 N`)
              (ASSUME `(y:mat2) IN congruence_subgroup_0 N`))]) THEN
      REMOVE_THEN "u1C" (MP_TAC o SPEC `fhom:mat2->complex`) THEN
      REMOVE_THEN "u2C" (MP_TAC o SPEC `fhom:mat2->complex`) THEN
      USE_THEN "add" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[GSYM VSUM_ADD; ASSUME `FINITE(gamma0gens N)`] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[int_add_th; CX_ADD] THEN
      REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC [`O:R ring`; `fhom:mat2->R`] THEN STRIP_TAC THEN
      REMOVE_THEN "homO" (K ALL_TAC) THEN
      SUBGOAL_THEN `!g:mat2. g IN gamma0gens N ==> (fhom:mat2->R) g IN
        ring_carrier O`
      ASSUME_TAC THENL
       [UNDISCH_TAC `gamma0gens N SUBSET congruence_subgroup_0 N` THEN
        UNDISCH_TAC `!x. x IN congruence_subgroup_0 N
            ==> (fhom:mat2->R) x IN ring_carrier O`
          THEN
        REWRITE_TAC[SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "u1O" (MP_TAC o SPECL [`O:R ring`; `fhom:mat2->R`]) THEN
      REMOVE_THEN "u2O" (MP_TAC o SPECL [`O:R ring`; `fhom:mat2->R`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_sum O (gamma0gens N)
          (\g. ring_mul O (ring_of_int O ((u1:mat2->int) g + u2 g))
                 ((fhom:mat2->R) g)) =
        ring_sum O (gamma0gens N)
          (\g. ring_add O (ring_mul O (ring_of_int O (u1 g)) (fhom g))
                          (ring_mul O (ring_of_int O (u2 g)) (fhom g)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_OF_INT_ADD; RING_ADD_RDISTRIB;
          RING_OF_INT];
        ASM_SIMP_TAC[RING_SUM_ADD; RING_MUL; RING_OF_INT]]]]);;

let GAMMA0_PARABOLIC_HOMS_INTEGER_SPAN = prove
 (`!N. ~(N = 0)
       ==> ?n (w:num->mat2->real).
             (!k. k IN 1..n
                  ==> sl2z_parabolic_hom (congruence_subgroup_0 N)
                      (\A. Cx(w k A)) /\
                      !A. A IN congruence_subgroup_0 N ==> integer(w k A)) /\
             (!fhom. sl2z_parabolic_hom (congruence_subgroup_0 N) fhom
                     ==> ?c. !A. A IN congruence_subgroup_0 N
                                 ==> fhom A =
                                     vsum (1..n) (\k. c k * Cx(w k A)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAMMA0GENS) THEN
  MP_TAC(SPEC `N:num` GAMMA0_HOM_COORDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:mat2->mat2->int` (LABEL_TAC "e")) THEN
  MP_TAC(ISPEC `gamma0gens N` INTEGER_LINEAR_SYSTEM_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{(\g.
      real_of_int((e:mat2->mat2->int) (ring_matrix_mul integer_ring A B) g -
                      e A g - e B g)) |
     A IN congruence_subgroup_0 N /\ B IN congruence_subgroup_0 N} UNION
    {(\g. real_of_int((e:mat2->mat2->int) P g)) |
     P IN congruence_subgroup_0 N /\ sl2z_parabolic P}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `y:num->mat2->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Y")
     (LABEL_TAC "X"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`;
    `\k A. sum (gamma0gens N)
              (\j. real_of_int((e:mat2->mat2->int) A j) *
                   (y:num->mat2->real) k j)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[sl2z_parabolic_hom] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`A:mat2`; `B:mat2`] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM CX_ADD; CX_INJ] THEN
      USE_THEN "Y" (MP_TAC o SPECL
       [`k:num`;
        `\g.
            real_of_int((e:mat2->mat2->int) (ring_matrix_mul integer_ring A B)
                        g -
                         e A g - e B g)`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
        MAP_EVERY EXISTS_TAC [`A:mat2`; `B:mat2`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[int_sub_th; REAL_SUB_RDISTRIB] THEN
      ASM_SIMP_TAC[SUM_SUB] THEN REAL_ARITH_TAC;
      X_GEN_TAC `P:mat2` THEN STRIP_TAC THEN REWRITE_TAC[CX_INJ] THEN
      USE_THEN "Y" (MP_TAC o SPECL
       [`k:num`; `\g. real_of_int((e:mat2->mat2->int) P g)`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN
        EXISTS_TAC `P:mat2` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGER_SUM THEN X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC INTEGER_MUL THEN
      ASM_SIMP_TAC[INTEGER_REAL_OF_INT]];
    ALL_TAC] THEN
  X_GEN_TAC `fhom:mat2->complex` THEN REWRITE_TAC[sl2z_parabolic_hom] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "par")) THEN
  SUBGOAL_THEN
   `!X. X IN congruence_subgroup_0 N
        ==> vsum (gamma0gens N)
                 (\g. Cx(real_of_int((e:mat2->mat2->int) X g)) *
                      fhom g) = fhom X`
  (LABEL_TAC "coord") THENL
   [X_GEN_TAC `X:mat2` THEN DISCH_TAC THEN
    USE_THEN "e" (MP_TAC o SPEC `fhom:mat2->complex` o
      C MATCH_MP (ASSUME `(X:mat2) IN congruence_subgroup_0 N`)) THEN
    ANTS_TAC THENL
     [USE_THEN "add" (fun th -> REWRITE_TAC[th]);
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  USE_THEN "X" (MP_TAC o SPEC `fhom:mat2->complex`) THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `s:mat2->real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[int_sub_th; CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
      SIMP_TAC[VSUM_SUB; ASSUME `FINITE(gamma0gens N)`] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring (A:mat2) B IN
          congruence_subgroup_0 N` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GAMMA0_MUL]; ALL_TAC] THEN
      USE_THEN "coord" (fun th -> REWRITE_TAC[
        MATCH_MP th
        (ASSUME `ring_matrix_mul integer_ring (A:mat2) B IN
         congruence_subgroup_0 N`);
        MATCH_MP th (ASSUME `(A:mat2) IN congruence_subgroup_0 N`);
        MATCH_MP th (ASSUME `(B:mat2) IN congruence_subgroup_0 N`)]) THEN
      USE_THEN "add" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(A:mat2) IN congruence_subgroup_0 N`)
              (ASSUME `(B:mat2) IN congruence_subgroup_0 N`))]) THEN
      CONV_TAC COMPLEX_RING;
      USE_THEN "coord" (fun th -> REWRITE_TAC[
        MATCH_MP th (ASSUME `(P:mat2) IN congruence_subgroup_0 N`)]) THEN
      USE_THEN "par" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:num->complex` (LABEL_TAC "c"))] THEN
  EXISTS_TAC `c:num->complex` THEN X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  USE_THEN "coord" (fun th ->
    GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP th
      (ASSUME `(A:mat2) IN congruence_subgroup_0 N`))]) THEN
  TRANS_TAC EQ_TRANS
   `vsum (gamma0gens N)
         (\g. vsum (1..n) (\k. Cx(real_of_int((e:mat2->mat2->int) A g)) *
                              (c k * Cx((y:num->mat2->real) k g))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "c" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(g:mat2) IN gamma0gens N`)]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\g:mat2 k:num. Cx(real_of_int((e:mat2->mat2->int) A g)) *
                    ((c:num->complex) k * Cx((y:num->mat2->real) k g))`;
    `gamma0gens N`; `1..n`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VSUM_CX] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; ASSUME `FINITE(gamma0gens N)`] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* GENUS_LB (named hypothesis) and the Eichler-Shimura dimension: under it   *)
(* every parabolic homomorphism is eperiod f + cnj o eperiod g.              *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PARABOLIC_HOMS_MAXIMAL_SPAN = prove
 (`!N (J:A->bool) (u:A->mat2->complex) fhom.
        ~(N = 0) /\ FINITE J /\
        (!j. j IN J ==> sl2z_parabolic_hom (congruence_subgroup_0 N) (u j)) /\
        (!c.
         (!A. A IN congruence_subgroup_0 N
          ==> vsum J (\j. c j * u j A) = Cx(&0))
             ==> !j. j IN J ==> c j = Cx(&0)) /\
        &2 * gamma0_genus_formula N <= &(CARD J) /\
        sl2z_parabolic_hom (congruence_subgroup_0 N) fhom
        ==> ?c. !A. A IN congruence_subgroup_0 N
            ==> fhom A = vsum J (\j. c j * u j A)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "indep")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN `!x:A. (@y. SOME y = SOME x) = x` ASSUME_TAC THENL
   [REWRITE_TAC[option_INJ; SELECT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `~((NONE:A option) IN IMAGE SOME J)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; GSYM option_DISTINCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c A. vsum (NONE INSERT IMAGE SOME (J:A->bool))
               (\j. c j * (if j = NONE then (fhom:mat2->complex)
                           else u(@x. SOME x = j)) A) =
          c NONE * fhom A + vsum J (\j. c(SOME j) * u j A)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE] THEN
    AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[option_INJ] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_REWRITE_TAC[o_DEF; option_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `NONE INSERT IMAGE SOME (J:A->bool)`;
                 `\j:A option. if j = NONE then (fhom:mat2->complex)
                               else u(@x. SOME x = j)`]
         GAMMA0_PARABOLIC_HOMS_BOUND) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; CARD_CLAUSES; CARD_IMAGE_INJ;
               option_INJ] THEN
  REWRITE_TAC[IMP_CONJ] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[option_DISTINCT; ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC; REAL_ARITH
   `x <= &n ==> ~(&n + &1 <= x)`] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A option->complex` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(c:A option->complex) NONE = Cx(&0)` THENL
   [SUBGOAL_THEN `!x:A. x IN J ==> (c:A option->complex)(SOME x) = Cx(&0)`
    ASSUME_TAC THENL
     [USE_THEN "indep" MATCH_MP_TAC THEN X_GEN_TAC `A:mat2` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `A:mat2` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    UNDISCH_TAC `(j:A option) IN NONE INSERT IMAGE SOME J` THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN STRIP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\j:A. --((c:A option->complex)(SOME j)) / c NONE` THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `A:mat2` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((c:A option->complex) NONE = Cx(&0))` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> SUBST1_TAC(MATCH_MP (COMPLEX_FIELD
   `~(a = Cx(&0)) /\ a * f + v = Cx(&0) ==> f = --inv a * v`) th)) THEN
  REWRITE_TAC[complex_div] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; ASSUME `FINITE(J:A->bool)`] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let EICHLER_SHIMURA_PERIOD_VSUM = prove
 (`!N (B:(complex->complex)->bool) c A.
        FINITE B /\ (!f. f IN B ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
        A IN congruence_subgroup_0 N
        ==> vsum (B CROSS (:bool)) (\j. c j * eichler_shimura_period j A) =
            eperiod (\z. vsum B (\f. c(f,T) * f z)) A +
            cnj(eperiod (\z. vsum B (\f. cnj(c(f,F)) * f z)) A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:(complex->complex)->bool`; `(:bool)`;
                 `\(f:complex->complex) (b:bool).
                     (c:(complex->complex)#bool->complex)(f,b) *
                     eichler_shimura_period (f,b) A`]
         VSUM_CROSS_FST_SND) THEN
  ASM_REWRITE_TAC[FINITE_BOOL; PAIR] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`N:num`; `B:(complex->complex)->bool`;
                 `\f:complex->complex. f`;
                 `\f:complex->complex.
                    (c:(complex->complex)#bool->complex)(f,T)`;
                 `A:mat2`] EPERIOD_VSUM) THEN
  MP_TAC(ISPECL [`N:num`; `B:(complex->complex)->bool`;
                 `\f:complex->complex. f`;
                 `\f:complex->complex.
                    cnj((c:(complex->complex)#bool->complex)(f,F))`;
                 `A:mat2`] EPERIOD_VSUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CNJ_VSUM; CNJ_MUL; CNJ_CNJ; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[VSUM_UNIV_BOOL; eichler_shimura_period; FST; SND]);;

let gamma0_genus_formula_le_dim_s2 = new_definition
 `gamma0_genus_formula_le_dim_s2 N <=>
    ?B:(complex->complex)->bool.
        FINITE B /\ (!f. f IN B ==> cusp_form 2 (congruence_subgroup_0 N) f) /\
        (!c. (!z. z IN upper_halfplane ==> vsum B (\f. c f * f z) = Cx(&0))
             ==> !f. f IN B ==> c f = Cx(&0)) /\
        gamma0_genus_formula N <= &(CARD B)`;;

let GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA = prove
 (`!N fhom.
        ~(N = 0) /\ gamma0_genus_formula_le_dim_s2 N /\
        sl2z_parabolic_hom (congruence_subgroup_0 N) fhom
        ==> ?f g. cusp_form 2 (congruence_subgroup_0 N) f /\
            cusp_form 2 (congruence_subgroup_0 N) g /\
                  !A. A IN congruence_subgroup_0 N
                      ==> fhom A = eperiod f A + cnj(eperiod g A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gamma0_genus_formula_le_dim_s2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `B:(complex->complex)->bool` STRIP_ASSUME_TAC)
   ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`N:num`; `B:(complex->complex)->bool`]
    GAMMA0_EICHLER_SHIMURA_PERIODS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `(B:(complex->complex)->bool) CROSS (:bool)`;
                 `eichler_shimura_period`; `fhom:mat2->complex`]
    GAMMA0_PARABOLIC_HOMS_MAXIMAL_SPAN) THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)#bool->complex`) THEN
  EXISTS_TAC `\z. vsum B (\f. (c:(complex->complex)#bool->complex)(f,T) *
                              (f:complex->complex) z)` THEN
  EXISTS_TAC `\z. vsum B (\f. cnj((c:(complex->complex)#bool->complex)(f,F)) *
                              (f:complex->complex) z)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`; `\f:complex->complex. f`;
                   `\f:complex->complex.
                      (c:(complex->complex)#bool->complex)(f,T)`;
                   `B:(complex->complex)->bool`] CUSP_FORM_VSUM) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`; `\f:complex->complex. f`;
                   `\f:complex->complex.
                      cnj((c:(complex->complex)#bool->complex)(f,F))`;
                   `B:(complex->complex)->bool`] CUSP_FORM_VSUM) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EICHLER_SHIMURA_PERIOD_VSUM THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]]);;
the_interface := mf_parlattice_saved_interface;;
