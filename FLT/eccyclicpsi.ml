(* ========================================================================= *)
(* Cyclic subgroups of order n: the number of cyclic subgroups of order n of *)
(* (Z/nZ) x (Z/nZ), of a group whose n-torsion is isomorphic to (Z/nZ) x     *)
(* (Z/nZ), and of the group of points of an elliptic curve over an           *)
(* algebraically closed field of characteristic prime to n, is the Dedekind  *)
(* psi function dedekind_psi n.                                              *)
(*                                                                           *)
(* Route: a cyclic subgroup of order n of (Z/nZ) x (Z/nZ) is the set of      *)
(* multiples of a unimodular pair (x,y)                                      *)
(* (INTEGER_MOD_PROD_CYCLIC_SUBGROUP_EQ_ZMULTIPLES), and two unimodular      *)
(* pairs give the same subgroup exactly when they differ by a unit           *)
(* (INTEGER_MOD_PROD_SUBGROUP_GENERATED_UNIT_CLASS,                          *)
(* INTEGER_MOD_PROD_ZMULTIPLES_EQ_IMP_UNIT_CLASS_EQ), so these subgroups     *)
(* correspond to the points of the projective line over Z/nZ                 *)
(* (CARD_CYCLIC_SUBGROUPS_INTEGER_MOD_PROD_EQ_PROJLINE), whose number is the *)
(* index of Gamma0(n) (CARD_PROJLINE_ZMOD_EQ_GAMMA0_INDEX,                   *)
(* FLT/mf_gamma0counts.ml), that is dedekind_psi n                           *)
(* (DEDEKIND_PSI_GAMMA0_INDEX, FLT/mf_dedpsi.ml). A cyclic subgroup of       *)
(* order n lies in the n-torsion (CYCLIC_SUBGROUPS_OF_SIZE_TORSION) and an   *)
(* isomorphism preserves the count (CARD_CYCLIC_SUBGROUPS_ISOMORPHIC); for a *)
(* curve the n-torsion is (Z/nZ) x (Z/nZ) by EC_TORSION_STRUCTURE            *)
(* (Elliptic/ectors.ml).                                                     *)
(* ========================================================================= *)

needs "Elliptic/ectors.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/mf_dedpsi.ml";;

(* Cyclic subgroups of (Z/nZ) x (Z/nZ) and the projective line over Z/nZ.    *)

let INTEGER_MOD_PROD_GROUP_CARRIER_SUBGROUP_GENERATED_SING = prove
 (`!n x y.
        ~(n = 0) /\ &0 <= x /\ x < &n /\ &0 <= y /\ y < &n
        ==> group_carrier
             (subgroup_generated
               (prod_group (integer_mod_group n) (integer_mod_group n))
               {(x,y)}) =
            {((k * x) rem &n,(k * y) rem &n) | k IN (:int)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `x IN group_carrier(integer_mod_group n) /\
    y IN group_carrier(integer_mod_group n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARRIER_SUBGROUP_GENERATED_BY_SING o
    lhand o snd) THEN
  ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_PROD_GROUP; GROUP_ZPOW_INTEGER_MOD_GROUP]);;

let INTEGER_MOD_PROD_ZMULTIPLES_IMAGE = prove
 (`!n x y.
        ~(n = 0)
        ==> {((k * x) rem &n,(k * y) rem &n) | k IN (:int)} =
            IMAGE (\m. ((&m * x) rem &n,(&m * y) rem &n)) {m | m < n}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `p:int#int` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
    EXISTS_TAC `num_of_int(k rem &n)` THEN
    SUBGOAL_THEN `&(num_of_int(k rem &n)) = k rem &n` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN CONJ_TAC THENL
     [REWRITE_TAC[PAIR_EQ; INT_REM_EQ] THEN
      SUBGOAL_THEN `(k rem &n == k) (mod &n)` MP_TAC THENL
       [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
      SPEC_TAC(`k rem &n`,`r:int`) THEN CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC INT_LT_REM THEN ASM_SIMP_TAC[INT_OF_NUM_LT; LE_1]];
    DISCH_THEN(X_CHOOSE_THEN `m:num` (SUBST1_TAC o CONJUNCT1)) THEN
    MESON_TAC[]]);;

let INT_NOT_UNIMODULAR_MOD_EXISTS_ANNIHILATOR = prove
 (`!n x y.
        ~(n = 0) /\ ~(?a b. (a * x + b * y == &1) (mod &n))
        ==> ?e. 0 < e /\ e < n /\ (&n:int) divides &e * x /\
                (&n:int) divides &e * y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int(gcd(gcd(x,y),&n))) = gcd(gcd(x,y),&n)` MP_TAC
  THENL [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_GCD_POS];
         ABBREV_TAC `d = num_of_int(gcd(gcd(x,y),&n))` THEN DISCH_TAC] THEN
  SUBGOAL_THEN `&d divides x /\ &d divides y /\ (&d:int) divides &n`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 1)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(?a b. (a * x + b * y == &1) (mod (&n:int)))` THEN
    REWRITE_TAC[] THEN UNDISCH_TAC `(&1:int) = gcd(gcd(x,y),&n)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  UNDISCH_TAC `(&d:int) divides &n` THEN
  REWRITE_TAC[GSYM num_divides; divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN EXISTS_TAC `e:num` THEN
  SUBGOAL_THEN `~(e:num = 0) /\ ~(d:num = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(n:num = 0)` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  UNDISCH_TAC `n:num = d * e` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; LT_NZ] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `e:num = 1 * e`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN
    MAP_EVERY UNDISCH_TAC
     [`~(d:num = 1)`; `~(d:num = 0)`; `~(e:num = 0)`] THEN ARITH_TAC;
    UNDISCH_TAC `&d divides (x:int)` THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `&d divides (y:int)` THEN CONV_TAC INTEGER_RULE]);;

let INTEGER_MOD_PROD_ZMULTIPLES_HAS_SIZE = prove
 (`!n x y.
        ~(n = 0)
        ==> ({((k * x) rem &n,(k * y) rem &n) | k IN (:int)} HAS_SIZE n <=>
             ?a b. (a * x + b * y == &1) (mod &n))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INTEGER_MOD_PROD_ZMULTIPLES_IMAGE] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `!i j. i < n /\ j < n /\ (&i * x) rem &n = (&j * x) rem &n /\
            (&i * y) rem &n = (&j * y) rem &n ==> i = j`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\m. ((&m * x) rem &n,(&m * y) rem &n)`;
                     `{m:num | m < n}`] CARD_IMAGE_EQ_INJ) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN
      DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
                           ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `x:int`; `y:int`]
      INT_NOT_UNIMODULAR_MOD_EXISTS_ANNIHILATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e:num`; `0:num`]) THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_REM_ZERO; INT_REM_EQ_0] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`0 < e:num`; `e:num < n`] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_TAC `b:int`)) THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT] THEN
    REWRITE_TAC[IN_ELIM_THM; PAIR_EQ; INT_REM_EQ] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[num_congruent] THEN
    MAP_EVERY UNDISCH_TAC
     [`(a * x + b * y == &1) (mod (&n:int))`;
      `(&i * x == &j * x) (mod (&n:int))`;
      `(&i * y == &j * y) (mod (&n:int))`] THEN
    CONV_TAC INTEGER_RULE]);;

let INTEGER_MOD_PROD_SUBGROUP_GENERATED_UNIT_CLASS = prove
 (`!n x y.
     ~(n = 0) /\ &0 <= x /\ x < &n /\ &0 <= y /\ y < &n
     ==> group_carrier
          (subgroup_generated
            (prod_group (integer_mod_group n) (integer_mod_group n))
            {(x',y') | x',y' |
               &0 <= (x':int) /\ x' < &n /\ &0 <= (y':int) /\ y' < &n /\
               ?u. coprime(u,&n) /\ (u * x == x') (mod &n) /\
                   (u * y == y') (mod &n)}) =
         {((k * x) rem &n,(k * y) rem &n) | k IN (:int)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `x:int`; `y:int`]
    INTEGER_MOD_PROD_GROUP_CARRIER_SUBGROUP_GENERATED_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MP_TAC(SPECL [`n:num`; `x:int`; `y:int`]
      INTEGER_MOD_PROD_GROUP_CARRIER_SUBGROUP_GENERATED_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
    EXISTS_TAC `u:int` THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_REWRITE_TAC[INT_REM_UNIQUE; INT_ABS_NUM];
    MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; IN_SING; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `&1:int` THEN CONV_TAC INTEGER_RULE]);;

let INTEGER_MOD_PROD_ZMULTIPLES_EQ_IMP_UNIT_CLASS_EQ = prove
 (`!n x y x' y'.
     ~(n = 0) /\
     &0 <= x /\ x < &n /\ &0 <= y /\ y < &n /\
     &0 <= x' /\ x' < &n /\ &0 <= y' /\ y' < &n /\
     (?a b. (a * x + b * y == &1) (mod &n)) /\
     {((k * x) rem &n,(k * y) rem &n) | k IN (:int)} =
     {((k * x') rem &n,(k * y') rem &n) | k IN (:int)}
     ==> {(p,q) | p,q | &0 <= (p:int) /\ p < &n /\ &0 <= (q:int) /\ q < &n /\
                 ?u. coprime(u,&n) /\ (u * x == p) (mod &n) /\
                     (u * y == q) (mod &n)} =
         {(p,q) | p,q | &0 <= (p:int) /\ p < &n /\ &0 <= (q:int) /\ q < &n /\
                 ?u. coprime(u,&n) /\ (u * x' == p) (mod &n) /\
                     (u * y' == q) (mod &n)}`,
  let lemma1 = INTEGER_RULE
   `!u j n:int. coprime(u,n) /\ coprime(j,n) ==> coprime(u * j,n)`
  and lemma2 = INTEGER_RULE
   `!u j x x' p n:int.
      (u * x == p) (mod n) /\ (j * x' == x) (mod n)
      ==> ((u * j) * x' == p) (mod n)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:int. &0 <= z /\ z < &n ==> (&1 * z) rem &n = z`
  ASSUME_TAC THENL
   [SIMP_TAC[INT_MUL_LID; INT_REM_UNIQUE; INT_ABS_NUM;
             INTEGER_RULE `(z:int == z) (mod n)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `?k:int. (k * x == x') (mod &n) /\ (k * y == y') (mod &n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(x':int,y':int)` o MATCH_MP
     (SET_RULE `(s:A->bool) = t ==> !z. z IN t ==> z IN s`)) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV; PAIR_EQ] THEN ANTS_TAC THENL
     [EXISTS_TAC `&1:int` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:int` THEN ASM_REWRITE_TAC[INT_CONG_RREM] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?j:int. (j * x' == x) (mod &n) /\ (j * y' == y) (mod &n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(x:int,y:int)` o MATCH_MP
     (SET_RULE `(s:A->bool) = t ==> !z. z IN s ==> z IN t`)) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIV; PAIR_EQ] THEN ANTS_TAC THENL
     [EXISTS_TAC `&1:int` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[INT_CONG_RREM] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(k:int,&n) /\ coprime(j:int,&n)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a * x + b * y == &1) (mod (&n:int))`;
      `(k * x == x') (mod (&n:int))`; `(k * y == y') (mod (&n:int))`;
      `(j * x' == x) (mod (&n:int))`; `(j * y' == y) (mod (&n:int))`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `u * j:int`; EXISTS_TAC `u * k:int`] THEN
  ASM_SIMP_TAC[lemma1] THEN CONJ_TAC THEN MATCH_MP_TAC lemma2 THEN
  ASM_SMT_TAC[]);;

let INTEGER_MOD_PROD_CYCLIC_SUBGROUP_EQ_ZMULTIPLES = prove
 (`!n h.
     ~(n = 0) /\
     h subgroup_of (prod_group (integer_mod_group n) (integer_mod_group n)) /\
     cyclic_group
      (subgroup_generated
        (prod_group (integer_mod_group n) (integer_mod_group n)) h) /\
     h HAS_SIZE n
     ==> ?x y. &0 <= x /\ x < &n /\ &0 <= y /\ y < &n /\
               (?a b. (a * x + b * y == &1) (mod &n)) /\
               h = {((k * x) rem &n,(k * y) rem &n) | k IN (:int)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[cyclic_group] o check
   (fun th -> fst(dest_const(rator(concl th))) = "cyclic_group")) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `h = group_carrier(subgroup_generated
          (prod_group (integer_mod_group n) (integer_mod_group n))
          {(x:int,y:int)})`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM
     `group_carrier:(int#int)group->(int#int)->bool`) THEN
    ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SING_SUBSET;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x:int) /\ x < &n /\ &0 <= (y:int) /\ y < &n`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
      check (is_binary "subgroup_of" o concl)) THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:int`; `y:int`]) THEN
    ASM_SIMP_TAC[PROD_GROUP; IN_CROSS; INTEGER_MOD_GROUP; LE_1;
                 IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN
  UNDISCH_TAC `(h:int#int->bool) HAS_SIZE n` THEN
  ASM_SIMP_TAC[INTEGER_MOD_PROD_GROUP_CARRIER_SUBGROUP_GENERATED_SING;
               INTEGER_MOD_PROD_ZMULTIPLES_HAS_SIZE]);;

let CARD_CYCLIC_SUBGROUPS_INTEGER_MOD_PROD_EQ_PROJLINE = prove
 (`!n. ~(n = 0)
       ==> CARD {h | h subgroup_of
                       (prod_group (integer_mod_group n)
                                   (integer_mod_group n)) /\
                     cyclic_group
                      (subgroup_generated
                        (prod_group (integer_mod_group n) (integer_mod_group n))
                        h) /\
                     CARD h = n} =
           CARD {{(x',y') | x',y' |
                   &0 <= (x':int) /\ x' < &n /\ &0 <= (y':int) /\ y' < &n /\
                   ?u. coprime(u,&n) /\ (u * x == x') (mod &n) /\
                       (u * y == y') (mod &n)} |
                 x,y |
                 &0 <= (x:int) /\ x < &n /\ &0 <= (y:int) /\ y < &n /\
                 ?a b. (a * x + b * y == &1) (mod &n)}`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CARD_IMAGE_INJ_EQ THEN
  EXISTS_TAC
   `\c. group_carrier
         (subgroup_generated
           (prod_group (integer_mod_group n) (integer_mod_group n)) c)` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{c | c SUBSET group_carrier
             (prod_group (integer_mod_group n) (integer_mod_group n))}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET; FINITE_PROD_GROUP;
                 FINITE_INTEGER_MOD_GROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; PROD_GROUP;
                IN_CROSS] THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; LE_1; IN_ELIM_THM] THEN
    REWRITE_TAC[PAIR_EQ] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{((k * (x:int)) rem &n,(k * (y:int)) rem &n) | k IN (:int)}
      HAS_SIZE n`
    MP_TAC THENL
     [ASM_SIMP_TAC[INTEGER_MOD_PROD_ZMULTIPLES_HAS_SIZE] THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_MOD_PROD_SUBGROUP_GENERATED_UNIT_CLASS; HAS_SIZE] THEN
    STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC
     [GSYM INTEGER_MOD_PROD_GROUP_CARRIER_SUBGROUP_GENERATED_SING] THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; CYCLIC_GROUP_GENERATED;
                SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    X_GEN_TAC `h:int#int->bool` THEN
    GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `h:int#int->bool`]
      INTEGER_MOD_PROD_CYCLIC_SUBGROUP_EQ_ZMULTIPLES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[HAS_SIZE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier
         (prod_group (integer_mod_group n) (integer_mod_group n))` THEN
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; FINITE_PROD_GROUP;
                   FINITE_INTEGER_MOD_GROUP];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; EXISTS_IN_GSPEC] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN
      ASM_SIMP_TAC[INTEGER_MOD_PROD_SUBGROUP_GENERATED_UNIT_CLASS] THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x1:int` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `y1:int` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `x2:int` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `y2:int` THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC INTEGER_MOD_PROD_ZMULTIPLES_EQ_IMP_UNIT_CLASS_EQ THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n:num`; `x1:int`; `y1:int`]
      INTEGER_MOD_PROD_SUBGROUP_GENERATED_UNIT_CLASS) THEN
    MP_TAC(SPECL [`n:num`; `x2:int`; `y2:int`]
      INTEGER_MOD_PROD_SUBGROUP_GENERATED_UNIT_CLASS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* Cyclic subgroups of order n under isomorphisms and in the n-torsion.      *)

let CYCLIC_SUBGROUP_ISOMORPHIC_IMAGE = prove
 (`!G H (f:A->B) h n.
        group_isomorphism(G,H) f /\
        h subgroup_of G /\ cyclic_group(subgroup_generated G h) /\
        h HAS_SIZE n
        ==> IMAGE f h subgroup_of H /\
            cyclic_group(subgroup_generated H (IMAGE f h)) /\
            IMAGE f h HAS_SIZE n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_ISOMORPHIC_IMAGE_EQ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[cyclic_group] o check
     (fun th -> fst(dest_const(rator(concl th))) = "cyclic_group")) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `h = group_carrier(subgroup_generated G {z:A})`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `group_carrier:A group->A->bool`) THEN
      ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; SING_SUBSET;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `f:A->B`; `{z:A}`]
      SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM; SING_SUBSET] THEN
      ASM SET_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[IMAGE_CLAUSES; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
                CYCLIC_GROUP_GENERATED];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    REWRITE_TAC[group_monomorphism] THEN ASM SET_TAC[]]);;

let CARD_CYCLIC_SUBGROUPS_ISOMORPHIC = prove
 (`!G H (f:A->B) n.
        group_isomorphism(G,H) f /\ FINITE(group_carrier G)
        ==> CARD {k | k subgroup_of H /\
                      cyclic_group(subgroup_generated H k) /\ k HAS_SIZE n} =
            CARD {h | h subgroup_of G /\
                      cyclic_group(subgroup_generated G h) /\ h HAS_SIZE n}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(REWRITE_RULE[group_isomorphism; group_isomorphisms] th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `group_isomorphism(H,G) (g:B->A)` ASSUME_TAC THENL
   [REWRITE_TAC[group_isomorphism; group_isomorphisms] THEN
    EXISTS_TAC `f:A->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ_EQ THEN EXISTS_TAC `IMAGE (f:A->B)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{h | h SUBSET group_carrier(G:A group)}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET] THEN
    GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    X_GEN_TAC `h:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC CYCLIC_SUBGROUP_ISOMORPHIC_IMAGE THEN
    EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `IMAGE (g:B->A) k` THEN
      MP_TAC(ISPECL [`H:B group`; `G:A group`; `g:B->A`; `k:B->bool`;
                     `n:num`] CYCLIC_SUBGROUP_ISOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(k:B->bool) SUBSET group_carrier H` MP_TAC THENL
       [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      ASM SET_TAC[];
      MAP_EVERY X_GEN_TAC [`h1:A->bool`; `h2:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(h1:A->bool) SUBSET group_carrier G /\
        (h2:A->bool) SUBSET group_carrier G`
      MP_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
      ASM SET_TAC[]]]);;

let CYCLIC_SUBGROUPS_OF_SIZE_TORSION = prove
 (`!G:A group n.
        {h | h subgroup_of G /\ cyclic_group(subgroup_generated G h) /\
             h HAS_SIZE n} =
        {h | h subgroup_of
               (subgroup_generated G
                 {x | x IN group_carrier G /\ group_pow G x n = group_id G}) /\
             cyclic_group
               (subgroup_generated
                 (subgroup_generated G
                   {x | x IN group_carrier G /\ group_pow G x n = group_id G})
                 h) /\
             h HAS_SIZE n}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `h:A->bool` THEN
  ASM_CASES_TAC `(h:A->bool) subgroup_of G` THENL
   [ALL_TAC; ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV]] THEN
  ASM_CASES_TAC `(h:A->bool) HAS_SIZE n` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `h SUBSET {x:A | x IN group_carrier G /\ group_pow G x n = group_id G}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`; `z:A`]
      GROUP_POW_GROUP_ORDER) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->bool) SUBSET
    group_carrier(subgroup_generated G
      {x:A | x IN group_carrier G /\ group_pow G x n = group_id G})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `{x:A | x IN group_carrier G /\ group_pow G x n = group_id G}` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ; SUBGROUP_GENERATED_IDEMPOT]);;

let CARD_CYCLIC_SUBGROUPS_TORSION_EQ_INTEGER_MOD_PROD = prove
 (`!(G:A group) n.
        ~(n = 0) /\
        (subgroup_generated G
          {x | x IN group_carrier G /\ group_pow G x n = group_id G})
        isomorphic_group
        (prod_group (integer_mod_group n) (integer_mod_group n))
        ==> CARD {h | h subgroup_of G /\
                      cyclic_group(subgroup_generated G h) /\
                      h HAS_SIZE n} =
            CARD {h | h subgroup_of
                        (prod_group (integer_mod_group n)
                                    (integer_mod_group n)) /\
                      cyclic_group
                       (subgroup_generated
                         (prod_group (integer_mod_group n)
                                     (integer_mod_group n)) h) /\
                      CARD h = n}`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  REWRITE_TAC[isomorphic_group] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `g:int#int->A`)) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [CYCLIC_SUBGROUPS_OF_SIZE_TORSION] THEN
  MP_TAC(ISPECL
   [`prod_group (integer_mod_group n) (integer_mod_group n)`;
    `subgroup_generated (G:A group)
       {x | x IN group_carrier G /\ group_pow G x n = group_id G}`;
    `g:int#int->A`; `n:num`] CARD_CYCLIC_SUBGROUPS_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[FINITE_PROD_GROUP; FINITE_INTEGER_MOD_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `h:int#int->bool` THEN REWRITE_TAC[HAS_SIZE] THEN
  ASM_CASES_TAC
   `h subgroup_of prod_group (integer_mod_group n) (integer_mod_group n)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> (c /\ p /\ q <=> c /\ q)`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `group_carrier(prod_group (integer_mod_group n) (integer_mod_group n))` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; FINITE_PROD_GROUP;
               FINITE_INTEGER_MOD_GROUP]);;
let EC_TORSION_ISOMORPHIC_INTEGER_MOD_PROD = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> ~(n = 0) /\
            (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
              {x | x IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                   group_pow (ec_group(f,a1,a2,a3,a4,a6)) x n =
                   group_id(ec_group(f,a1,a2,a3,a4,a6))})
            isomorphic_group
            (prod_group (integer_mod_group n) (integer_mod_group n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REWRITE_TAC[IN]);;

(* The counts.                                                               *)

(* For n /= 0 the number of cyclic subgroups of order n of (Z/nZ) x (Z/nZ)   *)
(* is dedekind_psi n.                                                        *)
let CARD_CYCLIC_SUBGROUPS_INTEGER_MOD_PROD_GROUP = prove
 (`!n. ~(n = 0)
       ==> CARD {h | h subgroup_of
                       (prod_group (integer_mod_group n)
                                   (integer_mod_group n)) /\
                     cyclic_group
                      (subgroup_generated
                        (prod_group (integer_mod_group n) (integer_mod_group n))
                        h) /\
                     CARD h = n} =
           dedekind_psi n`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUPS_INTEGER_MOD_PROD_EQ_PROJLINE;
               DEDEKIND_PSI_GAMMA0_INDEX] THEN
  MATCH_MP_TAC CARD_PROJLINE_ZMOD_EQ_GAMMA0_INDEX THEN ASM_REWRITE_TAC[]);;

(* If n /= 0 and the n-torsion subgroup of a group G is isomorphic to (Z/nZ) *)
(* x (Z/nZ), then G has dedekind_psi n cyclic subgroups of order n.          *)
let CARD_CYCLIC_SUBGROUPS_TORSION_ISOMORPHIC = prove
 (`!(G:A group) n.
        ~(n = 0) /\
        (subgroup_generated G
          {x | x IN group_carrier G /\ group_pow G x n = group_id G})
        isomorphic_group
        (prod_group (integer_mod_group n) (integer_mod_group n))
        ==> CARD {h | h subgroup_of G /\
                      cyclic_group(subgroup_generated G h) /\
                      h HAS_SIZE n} = dedekind_psi n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `n:num`]
    CARD_CYCLIC_SUBGROUPS_TORSION_EQ_INTEGER_MOD_PROD) THEN
  ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUPS_INTEGER_MOD_PROD_GROUP]);;

(* For a curve (a1,...,a6) with nonzero discriminant over an algebraically   *)
(* closed field f whose characteristic does not divide n, the group of       *)
(* points has dedekind_psi n cyclic subgroups of order n.                    *)
let EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> CARD {h | h subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
                      cyclic_group
                       (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) h) /\
                      h HAS_SIZE n} = dedekind_psi n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP CARD_CYCLIC_SUBGROUPS_TORSION_ISOMORPHIC o
             MATCH_MP EC_TORSION_ISOMORPHIC_INTEGER_MOD_PROD));;
