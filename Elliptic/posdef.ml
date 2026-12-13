(* ========================================================================= *)
(* Positive definiteness of the canonical height pairing. If the points      *)
(* P(0), ..., P(r-1) of E(Q) are independent (no nontrivial integer          *)
(* relation) then the real quadratic form sum_ij x_i x_j <P_i,P_j> is        *)
(* positive definite, so the height matrix (<P_i,P_j>) is nonsingular (the   *)
(* regulator is nonzero), and conversely. On an integer vector c the form is *)
(* h^(sum_i c_i P_i), and positivity on real vectors x follows from          *)
(* Northcott finiteness by looking at the integer vectors floor(n x).        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/mwheight.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_posdef_iface = !the_interface;;
let ellport_posdef_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Floor approximations.                                                     *)
(* ------------------------------------------------------------------------- *)

let REAL_OF_INT_FLOOR = prove
 (`!z. real_of_int(int_of_real(floor z)) = floor z`,
  GEN_TAC THEN MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN REWRITE_TAC[FLOOR]);;

let REAL_ABS_FLOOR_SUB = prove
 (`!z. abs(floor z - z) <= &1`,
  GEN_TAC THEN MP_TAC(SPEC `z:real` FLOOR) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Expansion Q(t x + y) = t^2 Q(x) + 2 t B(x,y) + Q(y) and the bound         *)
(* |B(x,y)| <= m1 m2 sum |a_ij| for |x_i| <= m1, |y_i| <= m2.                *)
(* ------------------------------------------------------------------------- *)

let QUADFORM_EXPAND = prove
 (`!(a:num->num->real) r t x y.
        (!i j. i < r /\ j < r ==> a i j = a j i)
        ==> sum {i | i < r}
             (\i. sum {j | j < r}
                   (\j. (t * x i + y i) * (t * x j + y j) * a i j)) =
            t pow 2 *
            sum {i | i < r} (\i. sum {j | j < r} (\j. x i * x j * a i j)) +
            &2 * t *
            sum {i | i < r} (\i. sum {j | j < r} (\j. x i * y j * a i j)) +
            sum {i | i < r} (\i. sum {j | j < r} (\j. y i * y j * a i j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 * t * sum {i | i < r}
              (\i. sum {j | j < r} (\j. x i * y j * a i j)) =
    t * sum {i | i < r} (\i. sum {j | j < r} (\j. x i * y j * a i j)) +
    t * sum {i | i < r} (\i. sum {j | j < r}
                          (\j. y i * x j * (a:num->num->real) i j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_RING `b' = b ==> &2 * t * b = t * b + t * b'`) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  SIMP_TAC[GSYM SUM_ADD; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  BETA_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN REAL_ARITH_TAC);;

let QUADFORM_BILINEAR_BOUND = prove
 (`!(a:num->num->real) r x y m1 m2.
        (!i. i < r ==> abs(x i) <= m1) /\ (!i. i < r ==> abs(y i) <= m2)
        ==> abs(sum {i | i < r} (\i. sum {j | j < r} (\j. x i * y j * a i j)))
            <= m1 * m2 *
               sum {i | i < r} (\i. sum {j | j < r} (\j. abs(a i j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_ABS_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SUM_ABS_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS]);;

(* ------------------------------------------------------------------------- *)
(* Nonnegativity on integer vectors gives positive semidefiniteness.         *)
(* ------------------------------------------------------------------------- *)

let QUADFORM_PSD_ARITH = prove
 (`!q K M. q < &0 /\ &0 <= M
           ==> ?n. !b c. abs b <= K * M /\ abs c <= M
                         ==> &n pow 2 * q + &2 * &n * b + c < &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `--q` REAL_ARCH) THEN ASM_REWRITE_TAC[REAL_NEG_GT0] THEN
  DISCH_THEN(MP_TAC o SPEC `&2 * K * M + M + &1`) THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN EXISTS_TAC `(n:num) + 1` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  SUBGOAL_THEN
   `&0 <= (&n + &1) * (K * M - b) /\
    &0 <= (&n + &1) * (&n * --q - (&2 * K * M + M + &1)) /\
    &0 <= &n * --q /\ &0 <= &n * M`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC;
    REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC]);;

let QUADFORM_PSD_FROM_LATTICE = prove
 (`!(a:num->num->real) r.
        (!i j. i < r /\ j < r ==> a i j = a j i) /\
        (!c:num->int.
            &0 <= sum {i | i < r}
                   (\i. sum {j | j < r}
                     (\j. real_of_int(c i) * real_of_int(c j) * a i j)))
        ==> !x. &0 <= sum {i | i < r}
                       (\i. sum {j | j < r} (\j. x i * x j * a i j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:num->real` THEN
  MP_TAC(ISPECL [`\i. abs((x:num->real) i)`; `{i:num | i < r}`]
         UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `K:real`) THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`sum {i | i < r} (\i. sum {j | j < r}
       (\j. (x:num->real) i * x j * (a:num->num->real) i j))`;
    `K:real`;
    `sum {i | i < r}
      (\i. sum {j | j < r} (\j. abs((a:num->num->real) i j)))`]
   QUADFORM_PSD_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_ABS_POS];
    DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `\i. int_of_real(floor(&n * (x:num->real) i))`) THEN
  REWRITE_TAC[REAL_OF_INT_FLOOR] THEN
  MP_TAC(ISPECL [`a:num->num->real`; `r:num`; `&n:real`; `x:num->real`;
                 `\i. floor(&n * (x:num->real) i) - &n * x i`]
         QUADFORM_EXPAND) THEN
  ASM_REWRITE_TAC[REAL_ARITH `a + (b - a):real = b`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_NOT_LE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:num->num->real`; `r:num`; `x:num->real`;
                   `\i. floor(&n * (x:num->real) i) - &n * x i`;
                   `K:real`; `&1`] QUADFORM_BILINEAR_BOUND);
    MP_TAC(ISPECL [`a:num->num->real`; `r:num`;
                   `\i. floor(&n * (x:num->real) i) - &n * x i`;
                   `\i. floor(&n * (x:num->real) i) - &n * x i`;
                   `&1`; `&1`] QUADFORM_BILINEAR_BOUND)] THEN
  ASM_SIMP_TAC[REAL_ABS_FLOOR_SUB; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* For a positive semidefinite form, Q(x) = 0 implies B(x,y) = 0.            *)
(* ------------------------------------------------------------------------- *)

let QUADFORM_PSD_KERNEL = prove
 (`!(a:num->num->real) r x y.
        (!i j. i < r /\ j < r ==> a i j = a j i) /\
        (!z. &0 <= sum {i | i < r}
                     (\i. sum {j | j < r} (\j. z i * z j * a i j))) /\
        sum {i | i < r} (\i. sum {j | j < r} (\j. x i * x j * a i j)) = &0
        ==> sum {i | i < r} (\i. sum {j | j < r} (\j. x i * y j * a i j)) =
            &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. &0 <= &2 * t * sum {i | i < r}
                        (\i. sum {j | j < r} (\j. x i * y j * a i j)) +
              sum {i | i < r} (\i. sum {j | j < r}
                (\j. (y:num->real) i * y j * (a:num->num->real) i j))`
  MP_TAC THENL
   [X_GEN_TAC `t:real` THEN FIRST_X_ASSUM(MP_TAC o SPEC
      `\i. t * (x:num->real) i + (y:num->real) i`) THEN
    ASM_SIMP_TAC[QUADFORM_EXPAND; REAL_MUL_RZERO; REAL_ADD_LID];
    ALL_TAC] THEN
  SPEC_TAC(`sum {i | i < r} (\i. sum {j | j < r}
             (\j. (y:num->real) i * y j * (a:num->num->real) i j))`,
           `c:real`) THEN
  SPEC_TAC(`sum {i | i < r} (\i. sum {j | j < r}
             (\j. (x:num->real) i * (y:num->real) j *
                  (a:num->num->real) i j))`,
           `b:real`) THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b = &0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `--(c + &1) / (&2 * b)`) THEN
  MATCH_MP_TAC(REAL_ARITH `x = -- &1 ==> &0 <= x ==> F`) THEN
  UNDISCH_TAC `~(b = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The main result. If Q(x) = 0 with x nonzero, the integer vectors          *)
(* floor(n x) all satisfy Q <= sum |a_ij| but are unbounded.                 *)
(* ------------------------------------------------------------------------- *)

let QUADFORM_POSDEF_FROM_LATTICE = prove
 (`!(a:num->num->real) r.
        (!i j. i < r /\ j < r ==> a i j = a j i) /\
        (!c:num->int.
            ~(!i. i < r ==> c i = &0)
            ==> &0 < sum {i | i < r}
                      (\i. sum {j | j < r}
                        (\j. real_of_int(c i) * real_of_int(c j) * a i j))) /\
        (!B. FINITE {c:num->int |
                     (!i. r <= i ==> c i = &0) /\
                     sum {i | i < r}
                      (\i. sum {j | j < r}
                        (\j. real_of_int(c i) * real_of_int(c j) * a i j))
                     <= B})
        ==> !x. ~(!i. i < r ==> x i = &0)
                ==> &0 < sum {i | i < r}
                          (\i. sum {j | j < r} (\j. x i * x j * a i j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `!x. &0 <= sum {i | i < r}
               (\i. sum {j | j < r}
                 (\j. (x:num->real) i * x j * (a:num->num->real) i j))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QUADFORM_PSD_FROM_LATTICE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:num->int` THEN
    ASM_CASES_TAC `!i. i < r ==> (c:num->int) i = &0` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_EQ_0 THEN
    ASM_SIMP_TAC[int_of_num_th; REAL_MUL_LZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `x:num->real` THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= q /\ ~(q = &0) ==> &0 < q`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. sum {i | i < r}
         (\i. sum {j | j < r}
           (\j. (x:num->real) i * (y:num->real) j *
                (a:num->num->real) i j)) = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC QUADFORM_PSD_KERNEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `sum {i | i < r}
      (\i. sum {j | j < r} (\j. abs((a:num->num->real) i j)))`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPEC
    `\c:num->int. abs(real_of_int(c k))` UPPER_BOUND_FINITE_SET_REAL)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(SPEC `abs((x:num->real) k)` REAL_ARCH) THEN
  ASM_REWRITE_TAC[GSYM REAL_ABS_NZ] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o SPEC `b + &1`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `\i. if i < r then int_of_real(floor(&n * (x:num->real) i)) else &0`) THEN
  ASM_REWRITE_TAC[REAL_OF_INT_FLOOR; NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LE];
    TRANS_TAC REAL_LE_TRANS
     `sum {i | i < r} (\i. sum {j | j < r}
        (\j. floor(&n * (x:num->real) i) * floor(&n * x j) *
             (a:num->num->real) i j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[REAL_OF_INT_FLOOR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:num->num->real`; `r:num`; `&n:real`; `x:num->real`;
                   `\i. floor(&n * (x:num->real) i) - &n * x i`]
           QUADFORM_EXPAND) THEN
    ASM_REWRITE_TAC[REAL_ARITH `a + (b - a):real = b`; REAL_MUL_RZERO;
                    REAL_ADD_LID] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= m ==> x <= m`) THEN
    MATCH_MP_TAC(REWRITE_RULE[REAL_MUL_LID] (ISPECL
     [`a:num->num->real`; `r:num`;
      `\i. floor(&n * (x:num->real) i) - &n * x i`;
      `\i. floor(&n * (x:num->real) i) - &n * x i`; `&1`; `&1`]
     QUADFORM_BILINEAR_BOUND)) THEN
    REWRITE_TAC[REAL_ABS_FLOOR_SUB];
    MP_TAC(SPEC `&n * (x:num->real) k` REAL_ABS_FLOOR_SUB) THEN
    MP_TAC(ISPECL [`&n:real`; `(x:num->real) k`] REAL_ABS_MUL) THEN
    REWRITE_TAC[REAL_ABS_NUM] THEN
    UNDISCH_TAC `b + &1 < &n * abs((x:num->real) k)` THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integer linear combinations P(0)^c(0) * ... * P(r-1)^c(r-1) in a group.   *)
(* ------------------------------------------------------------------------- *)

let group_lincomb = define
 `(group_lincomb (G:A group) (P:num->A) (c:num->int) 0 = group_id G) /\
  (group_lincomb G P c (SUC r) =
        group_mul G (group_lincomb G P c r) (group_zpow G (P r) (c r)))`;;

let GROUP_LINCOMB = prove
 (`!G (P:num->A) c r.
        (!i. i < r ==> P i IN group_carrier G)
        ==> group_lincomb G P c r IN group_carrier G`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb; GROUP_ID] THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`];
    MATCH_MP_TAC GROUP_ZPOW THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC]);;

let GROUP_LINCOMB_ADD = prove
 (`!G (P:num->A) c d r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_mul G (group_lincomb G P c r) (group_lincomb G P d r) =
            group_lincomb G P (\i. c i + d i) r`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THENL
   [SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(P:num->A) r IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(r:num) < SUC r`]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN
  ASM_SIMP_TAC[GROUP_LINCOMB; GROUP_ZPOW]);;

let GROUP_LINCOMB_EQ_ID = prove
 (`!G (P:num->A) c d r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G) /\
        group_lincomb G P c r = group_lincomb G P d r
        ==> group_lincomb G P (\i. c i - d i) r = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `P:num->A`; `d:num->int`;
                 `\i. (c:num->int) i - d i`; `r:num`] GROUP_LINCOMB_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\i. (d:num->int) i + (c i - d i)) = c` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_RID_EQ; GROUP_LINCOMB]);;

let GROUP_LINCOMB_ZPOW = prove
 (`!G (P:num->A) c z r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_zpow G (group_lincomb G P c r) z =
            group_lincomb G P (\i. z * c i) r`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb; GROUP_ZPOW_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_MESON_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:num->A) r IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(r:num) < SUC r`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_LINCOMB; GROUP_ZPOW] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC INT_MUL_SYM);;

let GROUP_LINCOMB_POW = prove
 (`!G (P:num->A) c n r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_pow G (group_lincomb G P c r) n =
            group_lincomb G P (\i. &n * c i) r`,
  SIMP_TAC[GSYM GROUP_LINCOMB_ZPOW; GROUP_ZPOW_POW]);;

(* In an abelian group a combination is the finite group_sum                 *)
(* (Library/grouptheory.ml) over the index set {i | i < r}.                  *)

let GROUP_LINCOMB_GROUP_SUM = prove
 (`!G (P:num->A) c r.
        abelian_group G /\ (!i. i < r ==> P i IN group_carrier G)
        ==> group_lincomb G P c r =
            group_sum G {i | i < r} (\i. group_zpow G (P i) (c i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb] THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; GROUP_SUM_CLAUSES_EXISTS]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_SMT_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:num->A) r IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[ARITH_RULE `(r:num) < SUC r`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `{i | i < SUC r} = r INSERT {i:num | i < r}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
    rand o snd) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT; GROUP_ZPOW; IN_ELIM_THM;
               LT_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[abelian_group; GROUP_ZPOW; GROUP_SUM]);;

(* ------------------------------------------------------------------------- *)
(* A real pairing on a group that is additive in its first argument is       *)
(* Z-linear there, so it expands over integer linear combinations; if it is  *)
(* also symmetric the associated quadratic form is the obvious double sum.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_PAIRING_ID = prove
 (`!G (pr:A->A->real) y.
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        y IN group_carrier G
        ==> pr (group_id G) y = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_id G:A`; `group_id G:A`; `y:A`]) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN REAL_ARITH_TAC);;

let GROUP_PAIRING_POW = prove
 (`!G (pr:A->A->real) x y n.
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> pr (group_pow G x n) y = &n * pr x y`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[REAL_MUL_LZERO] THEN MATCH_MP_TAC GROUP_PAIRING_ID THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_POW; GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC]);;

let GROUP_PAIRING_INV = prove
 (`!G (pr:A->A->real) x y.
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> pr (group_inv G x) y = --(pr x y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(pr:A->A->real) (group_id G) y = &0` MP_TAC THENL
   [MATCH_MP_TAC GROUP_PAIRING_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `group_inv G x:A`; `y:A`]) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV] THEN REAL_ARITH_TAC);;

let GROUP_PAIRING_ZPOW = prove
 (`!G (pr:A->A->real) x y n.
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> pr (group_zpow G x n) y = real_of_int n * pr x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_zpow] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`; `x:A`; `y:A`;
                   `num_of_int n`] GROUP_PAIRING_POW) THEN
    ASM_SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT];
    MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`; `x:A`; `y:A`;
                   `num_of_int(--n)`] GROUP_PAIRING_POW) THEN
    MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`;
                   `group_pow G x (num_of_int(--n)):A`; `y:A`]
                  GROUP_PAIRING_INV) THEN
    ASM_SIMP_TAC[GROUP_POW; GSYM int_of_num_th; INT_OF_NUM_OF_INT;
                 INT_ARITH `~(&0:int <= n) ==> &0 <= --n`] THEN
    REWRITE_TAC[int_neg_th] THEN REAL_ARITH_TAC]);;

let GROUP_PAIRING_LINCOMB = prove
 (`!G (pr:A->A->real) (P:num->A) c y r.
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        (!i. i < r ==> P i IN group_carrier G) /\ y IN group_carrier G
        ==> pr (group_lincomb G P c r) y =
            sum {i | i < r} (\i. real_of_int(c i) * pr (P i) y)`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_lincomb; SUM_CLAUSES_NUMSEG_LT] THEN STRIP_TAC THENL
   [MATCH_MP_TAC GROUP_PAIRING_ID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < r ==> (P:num->A) i IN group_carrier G` ASSUME_TAC
  THENL [ASM_SMT_TAC[ARITH_RULE `(i:num) < r ==> i < SUC r`]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:num->A) r IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[ARITH_RULE `(r:num) < SUC r`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_LINCOMB; GROUP_ZPOW; GROUP_PAIRING_ZPOW]);;

let GROUP_PAIRING_LINCOMB_QUADRATIC = prove
 (`!G (pr:A->A->real) (P:num->A) c r.
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> pr x y = pr y x) /\
        (!i. i < r ==> P i IN group_carrier G)
        ==> pr (group_lincomb G P c r) (group_lincomb G P c r) =
            sum {i | i < r}
             (\i. sum {j | j < r}
                   (\j. real_of_int(c i) * real_of_int(c j) *
                        pr (P i) (P j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_lincomb G (P:num->A) c r IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_LINCOMB]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_PAIRING_LINCOMB] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(pr:A->A->real) (P(i:num)) (group_lincomb G P c r) =
    sum {j | j < r} (\j. real_of_int(c j) * pr (P i) (P j))`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[GSYM SUM_LMUL]] THEN
  TRANS_TAC EQ_TRANS `(pr:A->A->real) (group_lincomb G P c r) (P(i:num))` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(P:num->A) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`; `P:num->A`; `c:num->int`;
                 `(P:num->A) i`; `r:num`] GROUP_PAIRING_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  AP_TERM_TAC THEN ASM_MESON_TAC[]);;

let GROUP_PAIRING_LINCOMB_ID = prove
 (`!G (pr:A->A->real) (P:num->A) c r y.
        (!x y z. x IN group_carrier G /\ y IN group_carrier G /\
                 z IN group_carrier G
                 ==> pr (group_mul G x y) z = pr x z + pr y z) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> pr x y = pr y x) /\
        (!i. i < r ==> P i IN group_carrier G) /\ y IN group_carrier G /\
        group_lincomb G P c r = group_id G
        ==> sum {j | j < r} (\j. pr y (P j) * real_of_int(c j)) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`; `P:num->A`; `c:num->int`;
                 `y:A`; `r:num`] GROUP_PAIRING_LINCOMB) THEN
  MP_TAC(ISPECL [`G:A group`; `pr:A->A->real`; `y:A`] GROUP_PAIRING_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_MESON_TAC[REAL_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Independence of a family P(0), ..., P(r-1): no nontrivial integer         *)
(* relation. In an abelian group no nontrivial combination is then even of   *)
(* finite order.                                                             *)
(* ------------------------------------------------------------------------- *)

let group_independent = new_definition
 `group_independent (G:A group) (P:num->A) r <=>
        (!i. i < r ==> P i IN group_carrier G) /\
        !c. group_lincomb G P c r = group_id G ==> !i. i < r ==> c i = &0`;;

let GROUP_INDEPENDENT_TORSION = prove
 (`!G (P:num->A) r c n.
        abelian_group G /\ group_independent G P r /\ ~(n = 0) /\
        group_pow G (group_lincomb G P c r) n = group_id G
        ==> !i. i < r ==> c i = &0`,
  REWRITE_TAC[group_independent] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. &n * (c:num->int) i`) THEN
  ASM_SIMP_TAC[GSYM GROUP_LINCOMB_POW] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]);;

(* In an abelian group, an independent family is an injective one whose     *)
(* image is an independent set in the sense of ANT/fingen_group.ml and      *)
(* ANT/unit_theorem.ml (no nontrivial group_sum relation).                  *)

let GROUP_INDEPENDENT_SET = prove
 (`!G (P:num->A) r.
        abelian_group G
        ==> (group_independent G P r <=>
             (!i. i < r ==> P i IN group_carrier G) /\
             (!i j. i < r /\ j < r /\ P i = P j ==> i = j) /\
             !n. group_sum G (IMAGE P {i | i < r})
                   (\x. group_zpow G x (n x)) = group_id G
                 ==> !x. x IN IMAGE P {i | i < r} ==> n x = &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_independent] THEN
  ASM_CASES_TAC `!i. i < r ==> (P:num->A) i IN group_carrier G` THEN
  ASM_SIMP_TAC[GROUP_LINCOMB_GROUP_SUM] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `!i j. i < r /\ j < r /\ (P:num->A) i = P j ==> i = j`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\k:num. if k = i then &1 else if k = j then --(&1) else &0:int`) THEN
      REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [ALL_TAC;
        DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        INT_ARITH_TAC] THEN
      W(MP_TAC o INST [`{i:num,j}`,`t:num->bool`] o
        PART_MATCH (lhand o rand) GROUP_SUM_SUPERSET o lhand o snd) THEN
      ASM_SIMP_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM; IN_INSERT;
                   NOT_IN_EMPTY; DE_MORGAN_THM; GROUP_ZPOW_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_CLAUSES o
        lhand o snd) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_SING; GROUP_ZPOW; IN_SING;
                   GROUP_SUM_SING; GROUP_ZPOW_1; GROUP_ZPOW_NEG] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:A->int` THEN
    MP_TAC(ISPECL [`G:A group`; `P:num->A`;
                   `\x:A. group_zpow G x ((n:A->int) x)`; `{i:num | i < r}`]
      GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF; FORALL_IN_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i. (n:A->int)((P:num->A) i)`) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    SUBGOAL_THEN `!k. k < r ==> (@i. i < r /\ (P:num->A) i = P k) = k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `\x. (c:num->int)(@i. i < r /\ (P:num->A) i = x)`) THEN
    MP_TAC(ISPECL [`G:A group`; `P:num->A`;
                   `\x:A. group_zpow G x
                            ((c:num->int)(@i. i < r /\ (P:num->A) i = x))`;
                   `{i:num | i < r}`] GROUP_SUM_IMAGE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `group_sum G {i | i < r}
        (\x. group_zpow G ((P:num->A) x)
                ((c:num->int)(@i. i < r /\ P i = P x))) =
      group_sum G {i | i < r} (\i. group_zpow G (P i) (c i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The canonical height pairing on linear combinations.                      *)
(* ------------------------------------------------------------------------- *)

let EC_HEIGHT_PAIRING_NONE = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> !Q. ec_height_pairing(rational_field,a1,a2,a3,a4,a6) NONE Q = &0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ec_height_pairing; CONJUNCT1 ec_add; EC_CANHEIGHT_NONE] THEN
  REAL_ARITH_TAC);;

let EC_HEIGHT_PAIRING_LINCOMB = prove
 (`!a1 a2 a3 a4 a6 (P:num->(real#real)option) r.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        (!i. i < r ==> ec_curve(rational_field,a1,a2,a3,a4,a6) (P i))
        ==> !c Q. ec_curve(rational_field,a1,a2,a3,a4,a6) Q
                  ==> ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                       (group_lincomb (ec_group(rational_field,a1,a2,a3,a4,a6))
                                      P c r) Q =
                      sum {i | i < r}
                       (\i. real_of_int(c i) *
                            ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                             (P i) Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_HEIGHT_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `ec_height_pairing(rational_field,a1,a2,a3,a4,a6)`;
                 `P:num->(real#real)option`; `c:num->int`;
                 `Q:(real#real)option`; `r:num`] GROUP_PAIRING_LINCOMB) THEN
  ASM_REWRITE_TAC[IN]);;

let EC_CANHEIGHT_LINCOMB = prove
 (`!a1 a2 a3 a4 a6 (P:num->(real#real)option) r.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        (!i. i < r ==> ec_curve(rational_field,a1,a2,a3,a4,a6) (P i))
        ==> !c. ec_canheight(rational_field,a1,a2,a3,a4,a6)
                 (group_lincomb (ec_group(rational_field,a1,a2,a3,a4,a6))
                                P c r) =
                sum {i | i < r}
                 (\i. sum {j | j < r}
                       (\j. real_of_int(c i) * real_of_int(c j) *
                            ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                             (P i) (P j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_HEIGHT_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `ec_height_pairing(rational_field,a1,a2,a3,a4,a6)`;
                 `P:num->(real#real)option`; `c:num->int`; `r:num`]
                GROUP_PAIRING_LINCOMB_QUADRATIC) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:num->(real#real)option`; `c:num->int`; `r:num`]
                GROUP_LINCOMB) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Nontrivial combinations of independent points have positive height, and  *)
(* the height pairing is positive definite on their real span.               *)
(* ------------------------------------------------------------------------- *)

let EC_CANHEIGHT_INDEPENDENT_POS = prove
 (`!a1 a2 a3 a4 a6 (P:num->(real#real)option) r c.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        group_independent (ec_group(rational_field,a1,a2,a3,a4,a6)) P r /\
        ~(!i. i < r ==> c i = &0)
        ==> &0 < ec_canheight(rational_field,a1,a2,a3,a4,a6)
                  (group_lincomb (ec_group(rational_field,a1,a2,a3,a4,a6))
                                 P c r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_independent]) THEN
  ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:num->(real#real)option`; `c:num->int`; `r:num`]
                GROUP_LINCOMB) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_CANHEIGHT_POS) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_CANHEIGHT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_lincomb (ec_group(rational_field,a1,a2,a3,a4,a6))
                  (P:num->(real#real)option) c r`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_lincomb (ec_group(rational_field,a1,a2,a3,a4,a6))
                  (P:num->(real#real)option) c r`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `~(h = &0) ==> &0 <= h ==> &0 < h`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(!i. i < r ==> (c:num->int) i = &0)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPEC `ec_group(rational_field,a1,a2,a3,a4,a6)`
    GROUP_INDEPENDENT_TORSION) THEN
  MAP_EVERY EXISTS_TAC [`P:num->(real#real)option`; `n:num`] THEN
  ASM_REWRITE_TAC[]);;

let EC_HEIGHT_PAIRING_POSITIVE_DEFINITE = prove
 (`!a1 a2 a3 a4 a6 (P:num->(real#real)option) r x.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        group_independent (ec_group(rational_field,a1,a2,a3,a4,a6)) P r /\
        ~(!i. i < r ==> x i = &0)
        ==> &0 < sum {i | i < r}
                  (\i. sum {j | j < r}
                        (\j. x i * x j *
                             ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                              (P i) (P j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_HEIGHT_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_independent]) THEN
  ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `P:num->(real#real)option`; `r:num`] EC_CANHEIGHT_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o GSYM) THEN
  MP_TAC(ISPECL
   [`\i j. ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
            ((P:num->(real#real)option) i) (P j)`; `r:num`]
   QUADFORM_POSDEF_FROM_LATTICE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_CANHEIGHT_INDEPENDENT_POS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `B:real` THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{c | c IN {c:num->int | !i. r <= i ==> c i = &0} /\
           group_lincomb (ec_group(rational_field,a1,a2,a3,a4,a6))
                         (P:num->(real#real)option) c r IN
           {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                ec_canheight(rational_field,a1,a2,a3,a4,a6) Q <= B}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN
      ASM_SIMP_TAC[EC_CANHEIGHT_FINITE] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`c:num->int`; `d:num->int`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                     `P:num->(real#real)option`; `c:num->int`; `d:num->int`;
                     `r:num`] GROUP_LINCOMB_EQ_ID) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `(i:num) < r` THENL [ALL_TAC; ASM_SMT_TAC[NOT_LT]] THEN
      FIRST_ASSUM(MP_TAC o SPEC `\i. (c:num->int) i - d i` o
        check (is_imp o snd o dest_forall o concl)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:num->int` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                     `P:num->(real#real)option`; `c:num->int`; `r:num`]
                    GROUP_LINCOMB) THEN
      ASM_REWRITE_TAC[IN]]]);;

(* ------------------------------------------------------------------------- *)
(* Hence the height matrix (<P_i,P_j>) of independent points is nonsingular  *)
(* (the regulator is nonzero), and this characterizes independence.          *)
(* ------------------------------------------------------------------------- *)

let EC_HEIGHT_MATRIX_NONSINGULAR = prove
 (`!a1 a2 a3 a4 a6 (P:num->(real#real)option) r x.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        group_independent (ec_group(rational_field,a1,a2,a3,a4,a6)) P r /\
        (!i. i < r
             ==> sum {j | j < r}
                  (\j. ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
                        (P i) (P j) * x j) = &0)
        ==> !i. i < r ==> x i = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `P:num->(real#real)option`; `r:num`; `x:num->real`]
         EC_HEIGHT_PAIRING_POSITIVE_DEFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `q = &0 ==> ~(&0 < q)`) THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `(x:num->real) i *
    sum {j | j < r}
     (\j. ec_height_pairing(rational_field,a1,a2,a3,a4,a6)
           ((P:num->(real#real)option) i) (P j) * x j)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_MUL_RZERO]]);;

let EC_INDEPENDENT_HEIGHT_MATRIX = prove
 (`!a1 a2 a3 a4 a6 (P:num->(real#real)option) r.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> (group_independent (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P r <=>
             (!i. i < r ==> ec_curve(rational_field,a1,a2,a3,a4,a6) (P i)) /\
             !x. (!i. i < r
                      ==> sum {j | j < r}
                           (\j. ec_height_pairing
                                 (rational_field,a1,a2,a3,a4,a6) (P i) (P j) *
                                x j) = &0)
                 ==> !i. i < r ==> x i = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_HEIGHT_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_independent]) THEN
      ASM_REWRITE_TAC[IN] THEN MESON_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC EC_HEIGHT_MATRIX_NONSINGULAR THEN
      MAP_EVERY EXISTS_TAC
       [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
        `P:num->(real#real)option`] THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN ASM_REWRITE_TAC[group_independent; IN] THEN
    X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\j. real_of_int((c:num->int) j)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_PAIRING_LINCOMB_ID THEN
      EXISTS_TAC `ec_group(rational_field,a1,a2,a3,a4,a6)` THEN
      ASM_REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_OF_INT_CLAUSES]]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_posdef_iface;;
type_invention_error := ellport_posdef_tie;;
