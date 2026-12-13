(* ========================================================================= *)
(* Kummer theory of inertia cocycles over Q_p for p^N. The setting is the    *)
(* local one: c is algebraically closed and algebraic over Q_p along h, g is *)
(* a nonarchimedean absolute value on c whose unit ball is the integral      *)
(* closure of Z_p, Gc = galois_group(padic_integer_ring p,c) (h o            *)
(* padic_integer_inclusion p), and t in Gc is an inertia element when g(t y  *)
(* - y) < 1 whenever g y <= 1. zeta is a primitive p^N-th root of unity, and *)
(* each t in Gc acts on the p^N-th roots of unity as the power by some       *)
(* exponent a_t (GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT).                      *)
(*                                                                           *)
(* PADIC_INERTIA_COCYCLE_KUMMER_DECOMPOSITION (by the H^1 route on the whole *)
(* inertia group I): a cocycle cc on I, cc(s t) = cc s + a_s cc t, into a    *)
(* finite abelian group M of exponent dividing p^N, which vanishes on the    *)
(* inertia elements of an open subgroup of Gc, is cc t = sum_i k_i(t) a_i,   *)
(* where t(b_i) = zeta^k_i(t) b_i and b_i^(p^N) = p^nn_i u_i with            *)
(* inertia-fixed units u_i. M has cyclic coordinates of orders p^f           *)
(* (FINITE_ABELIAN_GROUP_PRIME_POWER_COORDINATES, from pidmodules.ml's       *)
(* PID_PRIMARY_MODULE_CYCLIC_DECOMPOSITION over the integers). On each       *)
(* coordinate, zeta_f^r(t) is a continuous cocycle of I = Gal(c/c^I)         *)
(* (PADIC_INERTIA_GALOIS_GROUP) in the units of c, so it is t(B)/B (Hilbert  *)
(* 90, GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL;                             *)
(* PADIC_INERTIA_CYCLOTOMIC_COCYCLE_KUMMER). A p^(N-f)-th root of B is the   *)
(* Kummer element, and its p^N-th power is put in the form p^nn u by         *)
(* PADIC_INERTIA_FIXED_POWER_UNIT (PADIC_INERTIA_KUMMER_RADICAND_NORMALIZE). *)
(*                                                                           *)
(* PADIC_INERTIA_KUMMER_VALUATION_COBOUNDARY: if sum_i k_i(t) d_i is a       *)
(* coboundary (a_t - 1) w on I, then sum_i nn_i d_i = 0. On each cyclic      *)
(* coordinate, a product of powers of the b_i, divided by a root of unity,   *)
(* is inertia-fixed, and its p^f-th power has valuation sum_i nn_i d_i       *)
(* (PADIC_INERTIA_KUMMER_VALUATION_CYCLIC, by                                *)
(* PADIC_INERTIA_FIXED_POWER_VALUATION_DIVIDES). With two families of        *)
(* radicands (_COBOUNDARY_2) this shows that the valuation sum of a          *)
(* decomposition depends only on the cocycle                                 *)
(* (PADIC_INERTIA_KUMMER_VALUATION_UNIQUE).                                  *)
(*                                                                           *)
(* PADIC_CORNER_KUMMER_VALUATION (for every sg in Gc): let [chi1,cc;0,chi2]  *)
(* be an upper triangular representation of Gc over a finite ring A in which *)
(* p^N = 0, with chi2 = 1 on inertia, chi1 chi2 cyclotomic, and a Kummer     *)
(* decomposition of cc on inertia. Then (chi2(sg)^2 - 1) sum_i nn_i a_i = 0. *)
(* For t in I and si = sg^-1, cc(si t sg) = lam cc t + (a_t - 1) w with lam  *)
(* = chi1(si) chi2(sg), and the Kummer exponents of b_i under si t sg are    *)
(* a_si times those of sg(b_i) under t (PADIC_INERTIA_CONJUGATE; the sg(u_i) *)
(* are units by PADIC_GALOIS_UNIT_BALL_INVARIANT). The two-family valuation  *)
(* lemma gives (lam - chi1(si) chi2(si)) sum_i nn_i a_i = 0, and chi1(si) is *)
(* a unit.                                                                   *)
(*                                                                           *)
(* PADIC_INERTIA_COCYCLE_UNIT_KUMMER: when the valuation sum vanishes, the   *)
(* radicands can be taken to be the units u_i: b_i / w^nn_i with w^(p^N) = p *)
(* (ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT), whose exponents differ from those  *)
(* of the b_i by nn_i times that of w (COORDINATES_SUM_MUL_POW). This is the *)
(* input of the flat converse.                                               *)
(*                                                                           *)
(* needs FLT/hopfkummer.ml (PADIC_INERTIA_FIXED_POWER_UNIT,                  *)
(* PADIC_INERTIA_FIXED_INTEGERS and _GALOIS,                                 *)
(* GALOIS_GROUP_FIELD_OF_FRACTIONS; its closure has flatcases.ml, for        *)
(* PADIC_INERTIA_CONJUGATE, and localfield_qbarp.ml and                      *)
(* localfield_absval.ml) and FLT/localfield_twistkummer.ml (                 *)
(* GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL; its closure has                 *)
(* localfield_brauerunr.ml, for KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP). No    *)
(* definitions, no constants.                                                *)
(* ========================================================================= *)

needs "FLT/hopfkummer.ml";;
needs "FLT/localfield_twistkummer.ml";;
needs "ANT/algmisc_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Cyclic coordinates in finite abelian groups, and sums of powers.          *)
(* ------------------------------------------------------------------------- *)

(* In an abelian group M, seen as a module over the integers, the subgroup   *)
(* generated by the span of y is the set of integer powers of y.             *)

let CARRIER_SUBGROUP_GENERATED_ZPOW_SPAN = prove
 (`!(M:X group) y.
        abelian_group M /\ y IN group_carrier M
        ==> group_carrier(subgroup_generated M
              (module_span integer_ring (M,(\n x. group_zpow M x n)) {y})) =
            {group_zpow M y a | a IN (:int)}`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARRIER_SUBGROUP_GENERATED_SUBGROUP o
    lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(ISPECL [`integer_ring`; `M:X group`; `\n (x:X). group_zpow M x
     n`]
      SUBMODULE_IMP_SUBGROUP) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
      ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SPAN_SING o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_RING]);;

(* Cyclic coordinates: a finite abelian group of exponent dividing p^N has   *)
(* elements x_1, ..., x_m of orders p^f_l with f_l <= N such that every      *)
(* element is a sum of powers of the x_l, and a sum of powers x_l^r_l is the *)
(* identity only if p^f_l divides r_l for each l                             *)
(* (PID_PRIMARY_MODULE_CYCLIC_DECOMPOSITION over integer_ring).              *)

let FINITE_ABELIAN_GROUP_PRIME_POWER_COORDINATES = prove
 (`!(M:X group) p N.
        abelian_group M /\ FINITE(group_carrier M) /\ prime p /\
        (!x. x IN group_carrier M ==> group_pow M x (p EXP N) = group_id M)
        ==> ?m (x:num->X) f.
              (!l. 1 <= l /\ l <= m
                   ==> x l IN group_carrier M /\ f l <= N /\
                       group_element_order M (x l) = p EXP (f l)) /\
              (!y. y IN group_carrier M
                   ==> ?r. y = group_sum M (1..m)
                                 (\l. group_pow M (x l) (r l))) /\
              (!r. group_sum M (1..m) (\l. group_pow M (x l) (r l)) =
                   group_id M
                   ==> !l. 1 <= l /\ l <= m ==> p EXP (f l) divides r l)`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `M:X group`; `\n (x:X). group_zpow M x n`;
                 `&p:int`] PID_PRIMARY_MODULE_CYCLIC_DECOMPOSITION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PID_INTEGER_RING; MODULE_INTEGER_RING_ZPOW] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
      ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW];
      REWRITE_TAC[ring_prime; INTEGER_RING; IN_UNIV; INTEGER_RING_UNIT;
                  INTEGER_RING_DIVIDES] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THENL [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC;
        ASM_MESON_TAC[INT_PRIME_DIVPROD; INT_PRIME]];
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN EXISTS_TAC `N:num` THEN
      ASM_SIMP_TAC[INTEGER_RING_POW; INT_OF_NUM_POW; GROUP_NPOW]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->X`
   (X_CHOOSE_THEN `n:num->num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!i k. 1 <= i /\ i <= m
                      ==> (group_pow M ((x:num->X) i) k = group_id M <=>
                           p EXP (n i) divides k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && has_const "ideal_generated" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `&k:int`) THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; INTEGER_RING; IN_UNIV;
             INTEGER_RING_DIVIDES; INTEGER_RING_POW; GROUP_NPOW;
             INT_OF_NUM_POW; GSYM num_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= m
        ==> group_element_order M ((x:num->X) i) = p EXP (n i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->X) i IN group_carrier M` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:X group`; `(x:num->X) i`] GROUP_POW_EQ_ID) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[DIVIDES_ANTISYM; DIVIDES_REFL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `x:num->X`; `n:num->num`] THEN
  SUBGOAL_THEN `2 <= (p:num)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->X) l IN group_carrier M` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[DIVIDES_EXP_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_isomorphism] o
    REWRITE_RULE[sum_module] o check (has_const "module_isomorphism")) THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; SUM_GROUP_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "onto") (LABEL_TAC "inj"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    USE_THEN "onto" (MP_TAC o SPEC `y:X` o REWRITE_RULE[EXTENSION;
      IN_IMAGE]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->X` (CONJUNCTS_THEN2 SUBST1_TAC
      MP_TAC)) THEN
    REWRITE_TAC[IN_ELIM_THM; cartesian_product] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. 1 <= i /\ i <= m ==> ?a. (z:num->X) i = group_zpow M (x i) a`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `z:num->X`)) (concl
          th))) THEN
      ASM_SIMP_TAC[IN_ELIM_THM; IN_UNIV] THEN
      SUBGOAL_THEN `(x:num->X) i IN group_carrier M` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_ZPOW_SPAN; IN_ELIM_THM;
        IN_UNIV] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num->int`) THEN
    EXISTS_TAC `\l. num_of_int((a:num->int) l rem &(p EXP n l))` THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM GROUP_NPOW] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) INT_OF_NUM_OF_INT o rand o rand o
      snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC INT_REM_POS THEN REWRITE_TAC[INT_OF_NUM_EQ; EXP_EQ_0] THEN
      ASM_SMT_TAC[PRIME_IMP_NZ];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `(x:num->X) l IN group_carrier M` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `l:num` o check (fun th ->
      is_forall(concl th) && has_const "group_element_order" th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_REM_ELEMENT_ORDER];
    ALL_TAC] THEN
  X_GEN_TAC `r:num->num` THEN DISCH_TAC THEN
  USE_THEN "inj" (MP_TAC o SPECL
   [`RESTRICTION (1..m) (\l. group_pow M ((x:num->X) l) (r l))`;
    `RESTRICTION (1..m) (\l:num. group_id M:X)`]) THEN
  ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM; cartesian_product; FINITE_RESTRICT; FINITE_NUMSEG;
             RESTRICTION_IN_EXTENSIONAL; RESTRICTION; IN_NUMSEG] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:num->X) i IN group_carrier M` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_ZPOW_SPAN; IN_ELIM_THM;
        IN_UNIV] THEN
      MESON_TAC[GROUP_NPOW];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:num->X) i IN group_carrier M` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_ZPOW_SPAN; IN_ELIM_THM;
        IN_UNIV] THEN
      EXISTS_TAC `&0:int` THEN REWRITE_TAC[GROUP_NPOW; group_pow];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `group_sum M (1..m) (\l. group_pow M ((x:num->X) l) (r
        l))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_SUM_EQ_ID THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_NUMSEG] THEN DISCH_TAC THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* A sum of powers of one element x is x to the sum of the exponents.        *)

(* Coordinates are unique: if two sums of powers of the coordinates are      *)
(* equal, the exponents agree modulo the orders.                             *)

let COORDINATES_POW_SUM_EQ = prove
 (`!(M:X group) p m (x:num->X) f r s.
        abelian_group M /\ ~(p = 0) /\
        (!l. 1 <= l /\ l <= m
             ==> x l IN group_carrier M /\
                 group_element_order M (x l) = p EXP (f l)) /\
        (!r. group_sum M (1..m) (\l. group_pow M (x l) (r l)) = group_id M
             ==> !l. 1 <= l /\ l <= m ==> p EXP (f l) divides r l) /\
        group_sum M (1..m) (\l. group_pow M (x l) (r l)) =
        group_sum M (1..m) (\l. group_pow M (x l) (s l))
        ==> !l. 1 <= l /\ l <= m ==> (r l == s l) (mod (p EXP (f l)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
    ASSUME_TAC)))) THEN
  USE_THEN "inj" (MP_TAC o SPEC
   `\l. (r:num->num) l + s l * (p EXP (f l) - 1)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!l. l IN 1..m
          ==> group_pow M ((x:num->X) l) (r l + s l * (p EXP f l - 1)) =
              group_mul M (group_pow M (x l) (r l))
                          (group_pow M (x l) (s l * (p EXP f l - 1)))`
    (fun th -> REWRITE_TAC[MATCH_MP GROUP_SUM_EQ th]) THENL
     [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_POW_ADD THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t:num->num.
        FINITE {l | l IN 1..m /\
                    ~(group_pow M ((x:num->X) l) (t l) = group_id M)} /\
        (!l. l IN 1..m ==> group_pow M (x l) (t l) IN group_carrier M)`
    ASSUME_TAC THENL
     [GEN_TAC THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
      REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_POW THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `r:num->num`)) (concl th))) THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_MUL o lhand o
      snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
      REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_POW THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:num->X) l IN group_carrier M /\
                  group_element_order M (x l) = p EXP f l`
                    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    SUBGOAL_THEN `~(p EXP f(l:num) = 0)` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
    SPEC_TAC(`p EXP f(l:num)`,`q:num`) THEN GEN_TAC THEN
    SPEC_TAC(`(s:num->num) l`,`a:num`) THEN GEN_TAC THEN
    DISCH_TAC THEN REWRITE_TAC[LEFT_SUB_DISTRIB; MULT_CLAUSES] THEN
    SUBGOAL_THEN `(a:num) + (a * q - a) = a * q` SUBST1_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `!a b:num. a <= b ==> a + (b - a) = b`) THEN
      MATCH_MP_TAC(ARITH_RULE `!a b:num. a * 1 <= b ==> a <= b`) THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `l:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `p EXP f(l:num) = (p EXP f l - 1) + 1` SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `!q:num. ~(q = 0) ==> q = (q - 1) + 1`) THEN
    ASM_REWRITE_TAC[EXP_EQ_0];
    REWRITE_TAC[ADD_SUB]] THEN
  SPEC_TAC(`p EXP f(l:num) - 1`,`d:num`) THEN GEN_TAC THEN
  CONV_TAC NUMBER_RULE);;

(* (sum_l r_l x_l) + a (sum_l s_l x_l) = sum_l (r_l + a s_l) x_l, written    *)
(* multiplicatively.                                                         *)

let COORDINATES_SUM_MUL_POW = prove
 (`!(M:X group) m (x:num->X) r s a.
        abelian_group M /\ (!l. 1 <= l /\ l <= m ==> x l IN group_carrier M)
        ==> group_mul M (group_sum M (1..m) (\l. group_pow M (x l) (r l)))
                        (group_pow M (group_sum M (1..m)
                                        (\l. group_pow M (x l) (s l))) a) =
            group_sum M (1..m) (\l. group_pow M (x l) (r l + a * s l))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(t:num->num). FINITE {l | l IN 1..m /\
                    ~(group_pow M ((x:num->X) l) (t l) = group_id M)} /\
                (!l. l IN 1..m ==> group_pow M (x l) (t l) IN group_carrier M)`
  ASSUME_TAC THENL
   [GEN_TAC THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:X group`; `1..m`;
                 `\l. group_pow M ((x:num->X) l) (s l)`; `a:num`]
    ABELIAN_GROUP_SUM_POW) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s:num->num`) THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`M:X group`; `1..m`;
                 `\l. group_pow M ((x:num->X) l) (r l)`;
                 `\l. group_pow M (group_pow M ((x:num->X) l) (s l)) a`]
    ABELIAN_GROUP_SUM_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[GROUP_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GROUP_POW_POW; GSYM GROUP_POW_ADD] THEN
  AP_TERM_TAC THEN ARITH_TAC);;

(* sum_i e_i (sum_l D_il x_l) = sum_l (sum_i D_il e_i) x_l, written          *)
(* multiplicatively.                                                         *)

let COORDINATES_DOUBLE_SUM = prove
 (`!(M:X group) m n (x:num->X) (D:num->num->num) e.
        abelian_group M /\ (!l. 1 <= l /\ l <= m ==> x l IN group_carrier M)
        ==> group_sum M (1..n)
              (\i. group_pow M (group_sum M (1..m)
                                  (\l. group_pow M (x l) (D i l))) (e i)) =
            group_sum M (1..m)
              (\l. group_pow M (x l) (nsum (1..n) (\i. D i l * e i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. group_pow M (group_sum M (1..m)
                      (\l. group_pow M ((x:num->X) l) ((D:num->num->num) i l)))
                  ((e:num->num) i) =
        group_sum M (1..m) (\l. group_pow M (x l) (D i l * e i))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `i:num` THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_POW o lhand o
      snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
      REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_POW THEN ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_POW_POW THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ABELIAN_GROUP_SUM_SWAP o lhand o
    snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ABELIAN_GROUP_SUM_POW_NSUM THEN
  ASM_SIMP_TAC[FINITE_NUMSEG]);;

(* A sum over 1..n+n' of two families placed side by side is the product of  *)
(* the two sums.                                                             *)

let GROUP_SUM_NUMSEG_CONCAT = prove
 (`!(M:X group) n n' (F:num->X) G.
        abelian_group M /\
        (!i. 1 <= i /\ i <= n ==> F i IN group_carrier M) /\
        (!j. 1 <= j /\ j <= n' ==> G j IN group_carrier M)
        ==> group_sum M (1..n+n') (\j. if j <= n then F j else G(j - n)) =
            group_mul M (group_sum M (1..n) F) (group_sum M (1..n') G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1..n+n' = (1..n) UNION (n+1..n+n')` SUBST1_TAC THENL
   [MATCH_MP_TAC NUMSEG_ADD_SPLIT THEN ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; DISJOINT_NUMSEG; IN_UNION; IN_NUMSEG] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[IN_NUMSEG];
    SUBGOAL_THEN `(n + 1..n + n') = IMAGE (\i. i + n) (1..n')` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM NUMSEG_OFFSET_IMAGE] THEN BINOP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_THEN
      SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN
    SIMP_TAC[IN_NUMSEG; o_THM; ARITH_RULE `1 <= j ==> ~(j + n <= n)`;
             ADD_SUB]]);;

(* In the additive group of a ring, the n-th power of x is n x.              *)

(* ------------------------------------------------------------------------- *)
(* Roots of unity and Kummer exponents.                                      *)
(* ------------------------------------------------------------------------- *)

(* If z^q = 1 in an integral domain, z^a depends only on a modulo q.         *)

let RING_POW_CONG_ROOT_OF_UNITY = prove
 (`!(r:A ring) z q a b.
        integral_domain r /\ z IN ring_carrier r /\ ~(z = ring_0 r) /\
        ring_pow r z q = ring_1 r /\ (a == b) (mod q)
        ==> ring_pow r z a = ring_pow r z b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `a:num`; `b:num`] RING_POW_EQ) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR] THEN DISCH_THEN(K ALL_TAC) THEN
  MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `q:num` THEN
  ASM_MESON_TAC[RING_POW_EQ_1]);;

(* If an automorphism t of a field fixes b^n, for b nonzero and zeta of      *)
(* order n, then t b = zeta^k b for some k.                                  *)

let RING_HOMOMORPHISM_KUMMER_EXPONENT_EXISTS = prove
 (`!(c:C ring) t zeta n b.
        field c /\ ring_automorphism c t /\
        zeta IN ring_carrier c /\ ring_order c zeta = n /\ ~(n = 0) /\
        b IN ring_carrier c /\ ~(b = ring_0 c) /\
        t(ring_pow c b n) = ring_pow c b n
        ==> ?k. t b = ring_mul c (ring_pow c zeta k) b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C) /\ (t:C->C) b IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `n:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE o SPEC `ring_mul c ((t:C->C) b)
    (ring_inv c b)`) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_UNIT; RING_MUL_POW] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `ring_pow c ((t:C->C) b) n = ring_pow c b n` SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(t:C->C)(ring_pow c b n)`)) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
      ASM_SIMP_TAC[RING_POW_INV] THEN MATCH_MP_TAC RING_MUL_RINV THEN
      ASM_SIMP_TAC[RING_POW; FIELD_UNIT; INTEGRAL_DOMAIN_POW_EQ_0]];
    DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC (K
      ALL_TAC))) THEN
    EXISTS_TAC `k:num` THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_UNIT; RING_MUL_LINV;
                 RING_MUL_RID]]);;

(* Exponents of roots: if bt^(p^(N-f)) = B is nonzero, t B = zeta^(p^(N-f)   *)
(* e) B and t bt = zeta^k bt, then k == e (mod p^f).                         *)

let KUMMER_ROOT_EXPONENT_CONGRUENCE = prove
 (`!(c:C ring) t zeta p N f bt B k e.
        field c /\ ring_homomorphism(c,c) t /\ prime p /\ f <= N /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        bt IN ring_carrier c /\ ring_pow c bt (p EXP (N - f)) = B /\
        ~(B = ring_0 c) /\
        t B = ring_mul c (ring_pow c zeta (p EXP (N - f) * e)) B /\
        t bt = ring_mul c (ring_pow c zeta k) bt
        ==> (k == e) (mod (p EXP f))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `B:C`)) THEN
  SUBGOAL_THEN `integral_domain(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_pow c zeta (p EXP (N - f) * k))
               (ring_pow c (bt:C) (p EXP (N - f))) =
    ring_mul c (ring_pow c zeta (p EXP (N - f) * e))
               (ring_pow c bt (p EXP (N - f)))`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `t:C->C` &&
      can (find_term ((=) `e:num`)) (concl th))) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RCANCEL_EQ; RING_POW; INTEGRAL_DOMAIN_REGULAR;
               INTEGRAL_DOMAIN_POW_EQ_0] THEN
  SUBGOAL_THEN `~(zeta:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p EXP N`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; RING_POW_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_pow c (zeta:C) (p EXP (N - f))`; `k:num`;
    `e:num`]
    RING_POW_EQ) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p EXP (N - f)`] RING_ORDER_POW) THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ; DIVIDES_EXP_LE_IMP;
               ARITH_RULE `(N:num) - f <= N`] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `p EXP N = p EXP (N - f) * p EXP f` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[DIV_MULT; EXP_EQ_0; PRIME_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* Inertia, values and radicands in the local setting.                       *)
(* ------------------------------------------------------------------------- *)

(* The inertia elements I0 of Gc form a subgroup; Gc is the Galois group     *)
(* over Q_p, and c is Galois over the fixed field of I0, with Galois group   *)
(* I0 and the subspace Krull topology (PADIC_INERTIA_FIXED_INTEGERS and      *)
(* _GALOIS, KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP).                           *)

let PADIC_INERTIA_GALOIS_GROUP = prove
 (`!p (c:C ring) h g I0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        I0 = {t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) /\
                  !y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1}
        ==> galois_group(padic_integer_ring p,c)
              (h o padic_integer_inclusion p) =
            galois_group(padic_number_field p,c) h /\
            galois_extension(padic_number_field p,c) h /\
            galois_extension(subfield_generated c (fixed_field c I0),c) I /\
            group_carrier
             (galois_group(subfield_generated c (fixed_field c I0),c) I) =
            I0 /\
            I0 subgroup_of galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p) /\
            krull_topology(subfield_generated c (fixed_field c I0),c) I =
            subtopology (krull_topology(padic_integer_ring p,c)
                           (h o padic_integer_inclusion p)) I0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN I0 <=>
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                             padic_integer_inclusion p)) /\
        !y. y IN ring_carrier c /\ (g:C->real) y <= &1
            ==> g(ring_sub c (t y) y) < &1`
  (LABEL_TAC "inI0") THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `I0:(C->C)->bool`)) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  (LABEL_TAC "gq") THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  ABBREV_TAC
   `O = {x | x IN ring_carrier c /\ (g:C->real) x <= &1 /\
             !t. t IN group_carrier
                       (galois_group(padic_integer_ring p,c)
                         ((h:((num->int->bool)#(num->int->bool)->bool)
                             ->C) o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1)
                 ==> t x = x}` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `O:C->bool`]
                   PADIC_INERTIA_FIXED_INTEGERS_GALOIS) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `O:C->bool`] PADIC_INERTIA_FIXED_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "galO") THEN
  SUBGOAL_THEN
   `I0 SUBSET group_carrier(galois_group(padic_number_field p,c)
                  (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  ASSUME_TAC THENL
   [USE_THEN "gq" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET] THEN USE_THEN "inI0" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `I0:(C->C)->bool`]
    FIXED_FIELD_GALOIS_SUBSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (galois_group(subfield_generated c (fixed_field c I0),c) I) =
    (I0:(C->C)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_GALOIS_GROUP; IN_FIXED_FIELD; I_THM] THEN
    X_GEN_TAC `t:C->C` THEN EQ_TAC THENL
     [UNDISCH_TAC `fixed_field c I0 subfield_of (c:C ring)` THEN
      DISCH_THEN(fun th -> ASSUME_TAC th THEN
        REWRITE_TAC[MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th]) THEN
      REWRITE_TAC[IN_FIXED_FIELD] THEN STRIP_TAC THEN
      USE_THEN "inI0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "galO" (fun th -> REWRITE_TAC[GSYM th]) THEN
      REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(O:C->bool) subring_of c` THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING th]) THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `(x:C) IN O` THEN EXPAND_TAC "O" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:C->C` THEN USE_THEN "inI0" (fun th -> REWRITE_TAC[th]) THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      USE_THEN "gq" (fun th -> ASM_REWRITE_TAC[th]);
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C))`
      MP_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[IN_GALOIS_GROUP]] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `fixed_field c I0 subfield_of (c:C ring)` THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD th]) THEN
      REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  USE_THEN "gq" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                         `padic_number_field p`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `I0:(C->C)->bool`)) THEN
    MATCH_MP_TAC GALOIS_GROUP_INTERMEDIATE_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`;
                   `fixed_field c (I0:(C->C)->bool)`]
      KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    REWRITE_TAC[krull_topology] THEN USE_THEN "gq" (fun th ->
      REWRITE_TAC[th])]);;

(* Elements of Gc preserve the unit ball of g, its maximal ideal and its     *)
(* units (INTEGRAL_ELEMENT_AUTOMORPHISM,                                     *)
(* NONARCHIMEDEAN_AUTOMORPHISM_UNIT_BALL).                                   *)

let PADIC_GALOIS_UNIT_BALL_INVARIANT = prove
 (`!p (c:C ring) h g s y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        s IN group_carrier(galois_group(padic_integer_ring p,c)
                            (h o padic_integer_inclusion p)) /\
        y IN ring_carrier c
        ==> (g(s y) <= &1 <=> g y <= &1) /\
            (g(s y) < &1 <=> g y < &1) /\
            (g(s y) = &1 <=> g y = &1)`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                  RING_MONOMORPHISM_FRACTIONATE];
      ASM_SMT_TAC[algebraic_extension; field_extension;
                    FIELD_EXTENSION_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism c (s:C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier c
        ==> ((g:C->real)((s:C->C) z) <= &1 <=> g z <= &1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(s:C->C) z IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
        ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier c
        ==> ((g:C->real)((s:C->C) z) < &1 <=> g z < &1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC
     NONARCHIMEDEAN_AUTOMORPHISM_UNIT_BALL THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (has_const "integral_element"))) THEN
  ASM_SIMP_TAC[REAL_ARITH `!x:real. x = &1 <=> x <= &1 /\ ~(x < &1)`]);;

(* For 0 < x < 1, x^m = x^n only if m = n.                                   *)

(* If a nonzero inertia-fixed y has y^q = p^e u for a unit u, then q divides *)
(* e: a scaled y is p^t0 w for a unit w (PADIC_INERTIA_FIXED_POWER_UNIT),    *)
(* and the values give e = t0 q up to the scaling.                           *)

let PADIC_INERTIA_FIXED_POWER_VALUATION_DIVIDES = prove
 (`!p (c:C ring) h g y q e u.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        y IN ring_carrier c /\ ~(y = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
             (!z. z IN ring_carrier c /\ g z <= &1
                  ==> g(ring_sub c (t z) z) < &1)
             ==> t y = y) /\
        u IN ring_carrier c /\ g u = &1 /\
        ring_pow c y q = ring_mul c (ring_pow c (ring_of_num c p) e) u
        ==> q divides e`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        (!z. z IN ring_carrier c /\ (g:C->real) z <= &1
             ==> g(ring_sub c (t z) z) < &1)
        ==> t (y:C) = y`
   (fun yfix ->
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "dec"))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (has_const "integral_element"))) THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                     ==> (g:C->real)(ring_mul c x y) = g x * g y`
  (LABEL_TAC "gmul") THENL
   [ASM_MESON_TAC[absolute_value]; ALL_TAC] THEN
  ABBREV_TAC `pc = ring_of_num (c:C ring) p` THEN
  SUBGOAL_THEN `(pc:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "pc" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real) pc /\ &0 < g y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[absolute_value; REAL_LT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `?s. (g:C->real) pc pow s * g y <= &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(g:C->real) pc`; `inv((g:C->real) y)`]
     REAL_ARCH_POW_INV) THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
    DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN EXISTS_TAC `s:num` THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN
    ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ; real_div; REAL_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "dec" (MP_TAC o SPEC `ring_mul c (y:C) (ring_pow c pc s)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    CONJ_TAC THENL
     [USE_THEN "gmul" (fun th -> ASM_SIMP_TAC[th; RING_POW]) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL] THEN
        ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      MP_TAC(SPEC `t:C->C` yfix) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
      EXPAND_TAC "pc" THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        th])];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num` (X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(g:C->real) pc pow t0 = g y * g pc pow s` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `g:C->real`) THEN
    USE_THEN "gmul" (fun th -> ASM_SIMP_TAC[th; RING_POW]) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) y pow q = g pc pow e` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `g:C->real` o check (fun th ->
      is_eq(concl th) && can (find_term ((=) `q:num`)) (concl th))) THEN
    USE_THEN "gmul" (fun th -> ASM_SIMP_TAC[th; RING_POW]) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(g:C->real) pc`; `t0 * q:num`; `e + s * q:num`]
    REAL_POW_EQ_EXPONENT_LT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[REAL_POW_ADD; GSYM REAL_POW_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[REAL_POW_MUL; GSYM REAL_POW_POW] THEN REAL_ARITH_TAC;
    CONV_TAC NUMBER_RULE]));;

(* If b is nonzero and b^q is inertia-fixed, then (b p^s)^q = p^nn u for     *)
(* some s, nn and an inertia-fixed unit u.                                   *)

let PADIC_INERTIA_KUMMER_RADICAND_NORMALIZE = prove
 (`!p (c:C ring) h g b q.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        b IN ring_carrier c /\ ~(b = ring_0 c) /\ ~(q = 0) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
             (!z. z IN ring_carrier c /\ g z <= &1
                  ==> g(ring_sub c (t z) z) < &1)
             ==> t(ring_pow c b q) = ring_pow c b q)
        ==> ?s nn u. u IN ring_carrier c /\ g u = &1 /\
                     (!t. t IN group_carrier(galois_group(padic_integer_ring
                       p,c)
                                               (h o padic_integer_inclusion
                                        p)) /\
                          (!z. z IN ring_carrier c /\ g z <= &1
                               ==> g(ring_sub c (t z) z) < &1)
                          ==> t u = u) /\
                     ring_pow c (ring_mul c b (ring_pow c (ring_of_num c p) s))
                       q =
                     ring_mul c (ring_pow c (ring_of_num c p) nn) u`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group(padic_integer_ring p,c)
      ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
       padic_integer_inclusion p) =
    galois_group(padic_number_field p,c) h`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC GALOIS_GROUP_FIELD_OF_FRACTIONS THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "dec"))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (has_const "integral_element"))) THEN
  SUBGOAL_THEN `!x y. x IN ring_carrier c /\ y IN ring_carrier c
                     ==> (g:C->real)(ring_mul c x y) = g x * g y`
  (LABEL_TAC "gmul") THENL
   [ASM_MESON_TAC[absolute_value]; ALL_TAC] THEN
  ABBREV_TAC `pc = ring_of_num (c:C ring) p` THEN
  SUBGOAL_THEN `(pc:C) IN ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "pc" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `y = ring_pow c (b:C) q` THEN
  UNDISCH_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        (!z. z IN ring_carrier c /\ (g:C->real) z <= &1
             ==> g(ring_sub c (t z) z) < &1)
        ==> t (y:C) = y`
   (fun yfix ->
  SUBGOAL_THEN `(y:C) IN ring_carrier c /\ ~(y = ring_0 c)`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real) pc /\ &0 < g y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[absolute_value; REAL_LT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `?s. (g:C->real) pc pow (s * q) * g y <= &1`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(g:C->real) pc`; `inv((g:C->real) y)`]
     REAL_ARCH_POW_INV) THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
    DISCH_THEN(X_CHOOSE_TAC `s:num`) THEN EXISTS_TAC `s:num` THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(g:C->real) pc pow s * g y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC(ARITH_RULE `!s q:num. s * 1 <= s * q ==> s <= s * q`) THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN
      ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ; real_div; REAL_MUL_LID]];
    ALL_TAC] THEN
  USE_THEN "dec" (MP_TAC o SPEC `ring_mul c (y:C) (ring_pow c pc (s * q))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    CONJ_TAC THENL
     [USE_THEN "gmul" (fun th -> ASM_SIMP_TAC[th; RING_POW]) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL] THEN
        ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      MP_TAC(SPEC `t:C->C` yfix) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]) THEN
      EXPAND_TAC "pc" THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        th])];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num` (X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`s:num`; `t0:num`; `w:C`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    MP_TAC(SPEC `t:C->C` yfix) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    SUBGOAL_THEN `(t:C->C) w IN ring_carrier c` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:C->C) pc = pc` ASSUME_TAC THENL
     [EXPAND_TAC "pc" THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        th]);
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o AP_TERM `t:C->C` o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_mul c (ring_pow c (pc:C) t0)
        w`)) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                       MATCH_MP RING_HOMOMORPHISM_POW th;
                                        RING_POW]) THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `ring_mul c (ring_pow c (pc:C) t0) w`)) THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`c:C ring`; `ring_pow c (pc:C) t0`]
      RING_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    EXPAND_TAC "y" THEN REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The Kummer decomposition of inertia cocycles (K1.A).                      *)
(* ------------------------------------------------------------------------- *)

(* A cocycle r of inertia modulo p^f, r(s t) == r s + a_s r t, which         *)
(* vanishes modulo p^f on the inertia elements of an open subgroup, is       *)
(* Kummer: t b = zeta^(p^(N-f) r t) b for some nonzero b (Hilbert 90 on I =  *)
(* Gal(c/c^I), GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL).                    *)

let PADIC_INERTIA_CYCLOTOMIC_COCYCLE_KUMMER = prove
 (`!p (c:C ring) h g N f zeta r U.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        f <= N /\ zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!s t a. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (s y) y) < &1) /\
                 t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1) /\
                 (!z. z IN ring_carrier c /\
                      ring_pow c z (p EXP N) = ring_1 c
                      ==> s z = ring_pow c z a)
                 ==> (r(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) ==
                      r s + a * r t) (mod (p EXP f))) /\
        U subgroup_of galois_group(padic_integer_ring p,c)
                        (h o padic_integer_inclusion p) /\
        open_in (krull_topology(padic_integer_ring p,c)
                   (h o padic_integer_inclusion p)) U /\
        (!t. t IN U /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> (r t == 0) (mod (p EXP f)))
        ==> ?b. b IN ring_carrier c /\ ~(b = ring_0 c) /\
                !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1)
                    ==> t b = ring_mul c (ring_pow c zeta (p EXP (N - f) * r t))
                                         b`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `I0 = {t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    ((h:((num->int->bool)#(num->int->bool)->
                                      bool)->C) o
                                     padic_integer_inclusion p)) /\
              !y. y IN ring_carrier c /\ (g:C->real) y <= &1
                  ==> g(ring_sub c (t y) y) < &1}` THEN
  SUBGOAL_THEN
   `!t. t IN I0 <=>
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                             padic_integer_inclusion p)) /\
        !y. y IN ring_carrier c /\ (g:C->real) y <= &1
            ==> g(ring_sub c (t y) y) < &1`
  (LABEL_TAC "inI0") THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `I0:(C->C)->bool`]
                   PADIC_INERTIA_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "I0" THEN REWRITE_TAC[];
                  ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(c:C ring) /\ integral_domain c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
     FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(zeta:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p EXP N`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; RING_POW_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (zeta:C) (p EXP N) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  ABBREV_TAC `zf = ring_pow (c:C ring) zeta (p EXP (N - f))` THEN
  SUBGOAL_THEN
   `(zf:C) IN ring_carrier c /\ ~(zf = ring_0 c) /\
    ring_pow c zf (p EXP f) = ring_1 c /\
    ring_pow c zf (p EXP N) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zf" THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW_POW] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN
    SUBGOAL_THEN `(N:num) - f + f = N` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXP_ADD] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                             padic_integer_inclusion p))
        ==> ?a. !z. z IN ring_carrier c /\ ring_pow c z (p EXP N) = ring_1 c
                    ==> t z = ring_pow c z a`
  (LABEL_TAC "expo") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p`; `t:C->C`; `zeta:C`; `p EXP N`]
      GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (fixed_field c (I0:(C->C)->
    bool))`;
                 `c:C ring`; `\t:C->C. ring_pow c (zf:C) (r t)`]
    GALOIS_CONTINUOUS_UNIT_COCYCLE_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                      padic_integer_inclusion p`;
                     `padic_integer_ring p`; `c:C ring`; `U:(C->C)->bool`]
        OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `X:C->bool` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY;
        TOPSPACE_SUBTOPOLOGY] THEN
      REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
      SUBGOAL_THEN
       `group_carrier(galois_group(padic_integer_ring p,c)
                       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                        padic_integer_inclusion p)) INTER I0 = I0`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> t INTER s = s`) THEN
        USE_THEN "inI0" (fun th -> REWRITE_TAC[SUBSET; th]) THEN MESON_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
        ALL_TAC] THEN
      X_GEN_TAC `t1:C->C` THEN DISCH_TAC THEN
      EXISTS_TAC
       `I0 INTER {s | s IN group_carrier(galois_group(padic_integer_ring p,c)
                             ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                              padic_integer_inclusion p)) /\
                      !x. x IN X ==> s x = (t1:C->C) x}` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN
        MATCH_MP_TAC OPEN_IN_POINTWISE_TOPOLOGY_AGREE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `t2:C->C` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      ABBREV_TAC `G = galois_group(padic_integer_ring p,c)
                       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                        padic_integer_inclusion p)` THEN
      SUBGOAL_THEN `(t1:C->C) IN group_carrier G /\ t2 IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `s0 = group_mul G (group_inv G t1) (t2:C->C)` THEN
      SUBGOAL_THEN `(s0:C->C) IN group_carrier G` ASSUME_TAC THENL
       [EXPAND_TAC "s0" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `(s0:C->C) IN I0` ASSUME_TAC THENL
       [EXPAND_TAC "s0" THEN ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN `(s0:C->C) IN U` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          is_binary "SUBSET" (concl th) && rand(concl th) = `U:(C->C)->
            bool`)) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:C` THEN DISCH_TAC THEN EXPAND_TAC "s0" THEN
        EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
        SUBGOAL_THEN `(t1:C->C) permutes ring_carrier c` ASSUME_TAC THENL
         [UNDISCH_TAC `(t1:C->C) IN group_carrier G` THEN EXPAND_TAC "G" THEN
          SIMP_TAC[IN_GALOIS_GROUP];
          ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[PERMUTES_INVERSES];
        ALL_TAC] THEN
      SUBGOAL_THEN `(r(s0:C->C) == 0) (mod (p EXP f))` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "inI0" (MP_TAC o SPEC `s0:C->C`) THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `t2 = group_mul G (t1:C->C) s0` SUBST1_TAC THENL
       [EXPAND_TAC "s0" THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
        ALL_TAC] THEN
      USE_THEN "expo" (fun th -> X_CHOOSE_TAC `a:num`
        (MP (SPEC `t1:C->C` th) (ASSUME `(t1:C->C) IN group_carrier G`))) THEN
      MATCH_MP_TAC RING_POW_CONG_ROOT_OF_UNITY THEN EXISTS_TAC `p EXP f` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t1:C->C`; `s0:C->C`; `a:num`] o check (fun
        th ->
        is_forall(concl th) && can (find_term ((=) `r:(C->C)->num`)) (concl th)
          &&
        length(fst(strip_forall(concl th))) = 3)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "inI0" (fun th -> MP_TAC(SPEC `t1:C->C` th) THEN
                                   MP_TAC(SPEC `s0:C->C` th)) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        UNDISCH_TAC `(r(s0:C->C) == 0) (mod (p EXP f))` THEN
        CONV_TAC NUMBER_RULE];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `u:C->C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (galois_group(subfield_generated c (fixed_field c (I0:(C->C)->
         bool)),c) I)
          t u =
        group_mul (galois_group(padic_integer_ring p,c)
                    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p)) t u`
      SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        (u:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (u y) y) < &1)`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "inI0" (fun th -> MP_TAC(SPEC `t:C->C` th) THEN
                                   MP_TAC(SPEC `u:C->C` th)) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "expo" (fun th -> X_CHOOSE_TAC `a:num`
        (MP (SPEC `t:C->C` th) (ASSUME
          `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p))`))) THEN
      FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `u:C->C`; `a:num`] o check (fun
        th ->
        is_forall(concl th) && can (find_term ((=) `r:(C->C)->num`)) (concl th)
          &&
        length(fst(strip_forall(concl th))) = 3)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      SUBGOAL_THEN
       `ring_pow c (zf:C) (r(group_mul (galois_group(padic_integer_ring p,c)
                    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p)) t u)) =
        ring_pow c zf (r t + a * r u)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_POW_CONG_ROOT_OF_UNITY THEN EXISTS_TAC `p EXP f` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD] THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `ring_pow c (ring_pow c (zf:C) (r(u:C->C))) (p EXP N) = ring_1 c`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow c (zf:C) (r(u:C->C))` o check (fun
        th ->
        is_forall(concl th) && can (find_term ((=) `a:num`)) (concl th) &&
        length(fst(strip_forall(concl th))) = 1)) THEN
      ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[MULT_SYM]];
    DISCH_THEN(X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:C` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) IN I0` ASSUME_TAC THENL
     [USE_THEN "inI0" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:C->C) b IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_MUL] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_UNIT; RING_MUL_LINV;
                 RING_MUL_RID]]);;

(* K1.A, the Kummer decomposition (see the header).                          *)

let PADIC_INERTIA_COCYCLE_KUMMER_DECOMPOSITION = prove
 (`!p (c:C ring) h g (M:X group) N zeta cc U.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!x. x IN group_carrier M ==> group_pow M x (p EXP N) = group_id M) /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> cc t IN group_carrier M) /\
        (!s t a. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (s y) y) < &1) /\
                 t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1) /\
                 (!z. z IN ring_carrier c /\
                      ring_pow c z (p EXP N) = ring_1 c
                      ==> s z = ring_pow c z a)
                 ==> cc(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) =
                     group_mul M (cc s) (group_pow M (cc t) a)) /\
        U subgroup_of galois_group(padic_integer_ring p,c)
                        (h o padic_integer_inclusion p) /\
        open_in (krull_topology(padic_integer_ring p,c)
                   (h o padic_integer_inclusion p)) U /\
        (!t. t IN U /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> cc t = group_id M)
        ==> ?n (b:num->C) nn (u:num->C) (a:num->X).
              (!i. 1 <= i /\ i <= n
                   ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                       g(u i) = &1 /\
                       (!t. t IN group_carrier
                                  (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
                            (!y. y IN ring_carrier c /\ g y <= &1
                                 ==> g(ring_sub c (t y) y) < &1)
                            ==> t(u i) = u i) /\
                       ring_pow c (b i) (p EXP N) =
                       ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                       a i IN group_carrier M) /\
              (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1) /\
                     (!i. 1 <= i /\ i <= n
                          ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
                     ==> cc t = group_sum M (1..n) (\i. group_pow M (a i) (k
                       i)))`,
  let has_const s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `I0 = {t | t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    ((h:((num->int->bool)#(num->int->bool)->
                                      bool)->C) o
                                     padic_integer_inclusion p)) /\
              !y. y IN ring_carrier c /\ (g:C->real) y <= &1
                  ==> g(ring_sub c (t y) y) < &1}` THEN
  SUBGOAL_THEN
   `!t. t IN I0 <=>
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                             padic_integer_inclusion p)) /\
        !y. y IN ring_carrier c /\ (g:C->real) y <= &1
            ==> g(ring_sub c (t y) y) < &1`
  (LABEL_TAC "inI0") THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `I0:(C->C)->bool`]
                   PADIC_INERTIA_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EXPAND_TAC "I0" THEN REWRITE_TAC[];
                  ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:X group`; `p:num`; `N:num`]
    FINITE_ABELIAN_GROUP_PRIME_POWER_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->X`
   (X_CHOOSE_THEN `f:num->num` (CONJUNCTS_THEN2 (LABEL_TAC "xl")
     (CONJUNCTS_THEN2 (LABEL_TAC "onto") (LABEL_TAC "inj")))))) THEN
  SUBGOAL_THEN
   `?R. !t. t IN I0
            ==> (cc:(C->C)->X) t =
                group_sum M (1..m) (\l. group_pow M ((x:num->X) l) (R t l))`
  (X_CHOOSE_THEN `R:(C->C)->num->num` (LABEL_TAC "Rdef")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "onto" MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "inI0" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN I0 ==> (cc:(C->C)->X) t IN group_carrier M`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:C->C` THEN USE_THEN "inI0" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. 1 <= l /\ l <= m ==> (x:num->X) l IN group_carrier M`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(r:num->num). FINITE {l | l IN 1..m /\
                    ~(group_pow M ((x:num->X) l) (r l) = group_id M)} /\
                (!l. l IN 1..m ==> group_pow M (x l) (r l) IN group_carrier M)`
  (LABEL_TAC "fin") THENL
   [GEN_TAC THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t a. s IN I0 /\ t IN I0 /\
            (!z. z IN ring_carrier c /\ ring_pow c z (p EXP N) = ring_1 c
                 ==> s z = ring_pow c z a)
            ==> !l. 1 <= l /\ l <= m
                    ==> (R (group_mul (galois_group(padic_integer_ring p,c)
                              ((h:((num->int->bool)#(num->int->bool)->bool)->C)
                                o
                               padic_integer_inclusion p)) s t) l ==
                         R s l + a * R t l) (mod (p EXP (f l)))`
  (LABEL_TAC "Rcoc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`M:X group`; `p:num`; `m:num`; `x:num->X`; `f:num->num`;
      `(R:(C->C)->num->num)
         (group_mul (galois_group(padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p)) s t)`;
      `\l. (R:(C->C)->num->num) s l + a * R t l`] COORDINATES_POW_SUM_EQ) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    SUBGOAL_THEN
     `group_mul (galois_group(padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p)) s t IN I0`
    ASSUME_TAC THENL [ASM_MESON_TAC[IN_SUBGROUP_MUL]; ALL_TAC] THEN
    USE_THEN "Rdef" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
     `group_mul (galois_group(padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p)) s t IN I0`))]) THEN
    SUBGOAL_THEN
     `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p)) /\
      (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
           ==> g(ring_sub c (s y) y) < &1) /\
      (t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p)) /\
      (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
           ==> g(ring_sub c (t y) y) < &1)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "inI0" (fun th -> MP_TAC(SPEC `s:C->C` th) THEN
                                 MP_TAC(SPEC `t:C->C` th)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p))`) (CONJ
      (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
           ==> g(ring_sub c ((s:C->C) y) y) < &1`) (CONJ
      (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p))`) (CONJ
      (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
           ==> g(ring_sub c ((t:C->C) y) y) < &1`)
      (ASSUME `!z. z IN ring_carrier c /\ ring_pow c z (p EXP N) = ring_1 c
                 ==> (s:C->C) z = ring_pow c z a`)))))]) o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
      can (find_term ((=) `cc:(C->C)->X`)) (concl th))) THEN
    USE_THEN "Rdef" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC COORDINATES_SUM_MUL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN U /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> !l. 1 <= l /\ l <= m ==> (R t l == 0) (mod (p EXP (f l)))`
  (LABEL_TAC "Rvan") THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) IN I0` ASSUME_TAC THENL
     [USE_THEN "inI0" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[CONG_0] THEN USE_THEN "inj" MATCH_MP_TAC THEN
    USE_THEN "Rdef" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(t:C->C) IN I0`))]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?B. !l. 1 <= l /\ l <= m
            ==> B l IN ring_carrier c /\ ~(B l = ring_0 c) /\
                !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        ((h:((num->int->bool)#(num->int->bool)->
                                        bool)->C) o
                                         padic_integer_inclusion p)) /\
                    (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                         ==> g(ring_sub c (t y) y) < &1)
                    ==> t(B l) =
                        ring_mul c (ring_pow c zeta (p EXP (N - f l) * R t l))
                                   (B l)`
  (X_CHOOSE_THEN `B:num->C` (LABEL_TAC "Bdef")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC PADIC_INERTIA_CYCLOTOMIC_COCYCLE_KUMMER THEN
    EXISTS_TAC `U:(C->C)->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`; `a:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(s:C->C) IN I0 /\ (t:C->C) IN I0` STRIP_ASSUME_TAC THENL
       [USE_THEN "inI0" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "Rcoc" (fun th -> MP_TAC(SPEC `l:num` (MP
        (SPECL [`s:C->C`; `t:C->C`; `a:num`] th)
        (CONJ (ASSUME `(s:C->C) IN I0`) (CONJ (ASSUME `(t:C->C) IN I0`)
          (ASSUME `!z. z IN ring_carrier c /\ ring_pow c z (p EXP N) = ring_1 c
                       ==> (s:C->C) z = ring_pow c z a`)))))) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      USE_THEN "Rvan" (fun th -> MP_TAC(SPEC `l:num` (MP (SPEC `t:C->C` th)
        (CONJ (ASSUME `(t:C->C) IN U`)
          (ASSUME `!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                       ==> g(ring_sub c ((t:C->C) y) y) < &1`))))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(c:C ring) /\ integral_domain c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
     FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bt. !l. 1 <= l /\ l <= m
             ==> bt l IN ring_carrier c /\
                 ring_pow c (bt l) (p EXP (N - f l)) = (B:num->C) l`
  (X_CHOOSE_THEN `bt:num->C` (LABEL_TAC "btdef")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (zeta:C) (p EXP N) = ring_1 c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. 1 <= l /\ l <= m
        ==> ~((bt:num->C) l = ring_0 c) /\
            !t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    ((h:((num->int->bool)#(num->int->bool)->
                                      bool)->C) o
                                     padic_integer_inclusion p)) /\
                (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
                     ==> g(ring_sub c (t y) y) < &1)
                ==> t(ring_pow c (bt l) (p EXP N)) = ring_pow c (bt l) (p EXP
                  N)`
  (LABEL_TAC "btfix") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "btdef" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `l:num` th)
      (CONJ (ASSUME `1 <= (l:num)`) (ASSUME `(l:num) <= m`)))) THEN
    USE_THEN "Bdef" (fun th -> MP_TAC(MP (SPEC `l:num` th)
      (CONJ (ASSUME `1 <= (l:num)`) (ASSUME `(l:num) <= m`)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (STRIP_ASSUME_TAC o CONJUNCT1)) THEN
    SUBGOAL_THEN
     `ring_pow c ((bt:num->C) l) (p EXP N) =
      ring_pow c (B l) (p EXP (f l))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM
       th]) THEN
      ASM_SIMP_TAC[RING_POW_POW; GSYM EXP_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `(f:num->num) l <= N` MP_TAC THENL
       [ASM_MESON_TAC[]; ARITH_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((B:num->C) l = ring_0 c)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `(B:num->C) l`)) THEN
      ASM_REWRITE_TAC[RING_POW_ZERO; EXP_EQ_0] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    USE_THEN "Bdef" (fun th -> MP_TAC(SPEC `t:C->C` (CONJUNCT2(CONJUNCT2
      (MP (SPEC `l:num` th)
          (CONJ (ASSUME `1 <= (l:num)`) (ASSUME `(l:num) <= m`))))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    SUBGOAL_THEN
     `ring_pow c (zeta:C) ((p EXP (N - (f:num->num) l) * (R:(C->C)->num->num) t
       l) *
                         p EXP f l) = ring_1 c`
    (fun th -> ASM_SIMP_TAC[th; RING_MUL_LID; RING_POW]) THEN
    SUBGOAL_THEN
     `(p EXP (N - (f:num->num) l) * (R:(C->C)->num->num) t l) * p EXP f l =
      p EXP N * R t l`
    SUBST1_TAC THENL
     [REWRITE_TAC[MULT_AC] THEN
      SUBGOAL_THEN `p EXP N = p EXP (N - (f:num->num) l) * p EXP (f(l:num))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
        SUBGOAL_THEN `(f:num->num) l <= N` MP_TAC THENL
         [ASM_MESON_TAC[]; ARITH_TAC];
        REWRITE_TAC[MULT_AC]];
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s nn u. !l. 1 <= l /\ l <= m
                 ==> (u:num->C) l IN ring_carrier c /\ (g:C->real)(u l) = &1 /\
                     (!t. t IN group_carrier(galois_group(padic_integer_ring
                       p,c)
                                    ((h:((num->int->bool)#(num->int->bool)->
                                      bool)->C) o
                                     padic_integer_inclusion p)) /\
                          (!y. y IN ring_carrier c /\ g y <= &1
                               ==> g(ring_sub c (t y) y) < &1)
                          ==> t(u l) = u l) /\
                     ring_pow c (ring_mul c ((bt:num->C) l)
                                  (ring_pow c (ring_of_num c p) (s l))) (p EXP
                                    N) =
                     ring_mul c (ring_pow c (ring_of_num c p) (nn l)) (u l)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "btdef" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `l:num` th)
      (CONJ (ASSUME `1 <= (l:num)`) (ASSUME `(l:num) <= m`)))) THEN
    USE_THEN "btfix" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `l:num` th)
      (CONJ (ASSUME `1 <= (l:num)`) (ASSUME `(l:num) <= m`)))) THEN
    MATCH_MP_TAC PADIC_INERTIA_KUMMER_RADICAND_NORMALIZE THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\l. ring_mul c ((bt:num->C) l) (ring_pow c (ring_of_num c p) (s l))`;
    `nn:num->num`; `u:num->C`; `x:num->X`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "btdef" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= m`)))) THEN
    FIRST_X_ASSUM((fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= m`)))) o check (fun
        th ->
      is_forall(concl th) && can (find_term ((=) `nn:num->num`)) (concl
        th))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:C->C) IN I0` ASSUME_TAC THENL
   [USE_THEN "inI0" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "Rdef" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(t:C->C) IN
    I0`)]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "xl" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
    (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= m`)))) THEN
  USE_THEN "btdef" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
    (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= m`)))) THEN
  USE_THEN "Bdef" (fun th -> MP_TAC(MP (SPEC `i:num` th)
    (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= m`)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (STRIP_ASSUME_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[GROUP_POW_EQ] THEN ONCE_REWRITE_TAC[CONG_SYM] THEN
  MATCH_MP_TAC KUMMER_ROOT_EXPONENT_CONGRUENCE THEN
  MAP_EVERY EXISTS_TAC [`c:C ring`; `t:C->C`; `zeta:C`; `N:num`;
                        `(bt:num->C) i`; `(B:num->C) i`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o check (fun
    th ->
    concl th = `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                      padic_integer_inclusion p))`)) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [USE_THEN "Bdef" (fun th -> MP_TAC(SPEC `t:C->C` (CONJUNCT2(CONJUNCT2
      (MP (SPEC `i:num` th)
          (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= m`))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_X_ASSUM(MP_TAC o C MP (CONJ (ASSUME `1 <= (i:num)`)
    (ASSUME `(i:num) <= m`)) o SPEC `i:num` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `k:num->num`)) (concl th))) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_POW th; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      th;
    RING_POW; RING_OF_NUM]) THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_OF_NUM] THEN
  MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
  MATCH_MP_TAC RING_MUL_RCANCEL_EQ THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_REGULAR; RING_OF_NUM;
               INTEGRAL_DOMAIN_POW_EQ_0] THEN
  ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The valuation of a Kummer relation (K1.B).                                *)
(* ------------------------------------------------------------------------- *)

(* The valuation lemma on one coordinate: if every inertia element, with     *)
(* exponents k_i on the b_i and a on the roots of unity, has sum_i D_i k_i   *)
(* == W (a + p^N - 1) (mod p^f), then p^f divides sum_i D_i nn_i.            *)

let PADIC_INERTIA_KUMMER_VALUATION_CYCLIC = prove
 (`!p (c:C ring) h g N f zeta n (b:num->C) nn (u:num->C) (D:num->num) W.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        f <= N /\ zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!i. 1 <= i /\ i <= n
             ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                 g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i) /\
                 ring_pow c (b i) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i)) /\
        (!t k a. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1) /\
                 (!i. 1 <= i /\ i <= n
                      ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i)) /\
                 (!z. z IN ring_carrier c /\
                      ring_pow c z (p EXP N) = ring_1 c
                      ==> t z = ring_pow c z a)
                 ==> (nsum (1..n) (\i. D i * k i) ==
                      W * (a + p EXP N - 1)) (mod (p EXP f)))
        ==> p EXP f divides nsum (1..n) (\i. D i * nn i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "rel")))))))))) THEN
  SUBGOAL_THEN `field(c:C ring) /\ integral_domain c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
     FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `~(zeta:C = ring_0 c) /\ ring_pow c zeta (p EXP N) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p EXP N`] RING_POW_EQ_1) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; RING_POW_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ABBREV_TAC `zl = ring_pow (c:C ring) zeta (p EXP (N - f))` THEN
  SUBGOAL_THEN
   `(zl:C) IN ring_carrier c /\ ~(zl = ring_0 c) /\
    ring_pow c zl (p EXP f) = ring_1 c /\ ring_pow c zl (p EXP N) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "zl" THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW_POW] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN
    SUBGOAL_THEN `(N:num) - f + f = N` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXP_ADD] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n ==> ~((b:num->C) i = ring_0 c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "fam" (fun th -> MP_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
     STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o CONJUNCT2)))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` ASSUME_TAC THENL
     [ASM_MESON_TAC[absolute_value; RING_0]; ALL_TAC] THEN
    UNDISCH_TAC `ring_pow c ((b:num->C) i) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i)` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; EXP_EQ_0] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(g:C->real)(ring_0 c) = &1` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `gm = ring_product c (1..n)
          (\i. ring_pow c ((b:num->C) i) (p EXP (N - f) * D i))` THEN
  ABBREV_TAC
   `Y = ring_mul c (gm:C) (ring_pow c (zl:C) (W * (p EXP N - 1)))` THEN
  ABBREV_TAC
   `U = ring_product c (1..n) (\i. ring_pow c ((u:num->C) i) (D i))` THEN
  SUBGOAL_THEN `(gm:C) IN ring_carrier c /\ ~(gm = ring_0 c)`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gm" THEN REWRITE_TAC[RING_PRODUCT] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`] THEN STRIP_TAC THEN
    USE_THEN "fam" (fun th -> MP_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
     STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o CONJUNCT2)))) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:C) IN ring_carrier c /\ (g:C->real) U = &1`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[RING_PRODUCT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_RING_PRODUCT o lhand o
      snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_NONTRIVIAL; FINITE_NUMSEG; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_POW THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC PRODUCT_EQ_1 THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "fam" (fun th -> MP_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
     STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o CONJUNCT2)))) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL; REAL_POW_ONE];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_VALUATION_DIVIDES) THEN
  MAP_EVERY EXISTS_TAC [`Y:C`; `U:C`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(Y:C) IN ring_carrier c /\ ~(Y = ring_0 c)`
    STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                    padic_integer_inclusion p`; `t:C->C`; `zeta:C`; `p EXP N`]
      GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
      DISCH_THEN(X_CHOOSE_THEN `a:num` (LABEL_TAC "texp"))] THEN
    SUBGOAL_THEN `(t:C->C)(ring_of_num c p) = ring_of_num c p` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?k. !i. 1 <= i /\ i <= n
              ==> (t:C->C)(b i) = ring_mul c (ring_pow c zeta (k i)) (b i)`
    (X_CHOOSE_THEN `k:num->num` (LABEL_TAC "kdef")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      USE_THEN "fam" (fun th -> MP_TAC(MP (SPEC `i:num` th)
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
       STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
        (MP_TAC o SPEC `t:C->C`) STRIP_ASSUME_TAC)))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_KUMMER_EXPONENT_EXISTS THEN
      EXISTS_TAC `p EXP N` THEN
      ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW; RING_OF_NUM]);
      ALL_TAC] THEN
    USE_THEN "rel" (MP_TAC o SPECL [`t:C->C`; `k:num->num`; `a:num`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "kdef" ACCEPT_TAC; USE_THEN "texp" ACCEPT_TAC];
      DISCH_TAC] THEN
    SUBGOAL_THEN `(t:C->C) zl = ring_pow c zl a` ASSUME_TAC THENL
     [USE_THEN "texp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:C->C) gm =
      ring_mul c (ring_pow c zl (nsum (1..n) (\i. (D:num->num) i * k i))) gm`
    ASSUME_TAC THENL
     [EXPAND_TAC "gm" THEN EXPAND_TAC "zl" THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_PRODUCT
          (ASSUME `ring_homomorphism(c,c) (t:C->C)`)) o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_POW THEN ASM_MESON_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[RING_POW_POW; GSYM NSUM_LMUL; FINITE_NUMSEG;
               ASSUME `(zeta:C) IN ring_carrier c`] THEN
      SIMP_TAC[RING_PRODUCT_NSUM; FINITE_NUMSEG; ASSUME `(zeta:C) IN
        ring_carrier c`] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o rand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_POW] THEN MATCH_MP_TAC RING_POW THEN ASM_MESON_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG; o_THM] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      USE_THEN "fam" (fun th -> MP_TAC(MP (SPEC `i:num` th)
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
       STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
        (STRIP_ASSUME_TAC o CONJUNCT2)))) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
        th]) THEN
      USE_THEN "kdef" (fun th -> REWRITE_TAC[MP (SPEC `i:num` th)
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`))]) THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(nsum (1..n) (\i. (D:num->num) i * k i) + a * (W * (p EXP N - 1)) ==
       W * (p EXP N - 1)) (mod (p EXP f))`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`nsum (1..n) (\i. (D:num->num) i * k i)`; `W:num`; `a:num`;
                    `p EXP N - 1`; `p EXP f`]
       (NUMBER_RULE `!S W a d q:num. (S == W * (a + d)) (mod q) /\
                                     q divides (d + 1)
                                     ==> (S + a * W * d == W * d) (mod
                                       q)`)) THEN
      REWRITE_TAC[MULT_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN `p EXP N - 1 + 1 = p EXP N /\
                    a + (p EXP N - 1) = a + p EXP N - 1`
      (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC(ARITH_RULE `!x a:num. ~(x = 0) ==> x - 1 + 1 = x /\
                                          a + (x - 1) = a + x - 1`) THEN
        ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
        ASM_SIMP_TAC[DIVIDES_EXP_LE_IMP]];
      ALL_TAC] THEN
    EXPAND_TAC "Y" THEN
    SUBGOAL_THEN
     `(t:C->C)(ring_mul c gm (ring_pow c zl (W * (p EXP N - 1)))) =
      ring_mul c (t gm) (ring_pow c (t zl) (W * (p EXP N - 1)))`
    SUBST1_TAC THENL
     [SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                 (ASSUME `ring_homomorphism(c,c) (t:C->C)`);
               MATCH_MP RING_HOMOMORPHISM_POW
                 (ASSUME `ring_homomorphism(c,c) (t:C->C)`);
               RING_POW; ASSUME `(gm:C) IN ring_carrier c`;
               ASSUME `(zl:C) IN ring_carrier c`];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(t:C->C) zl = ring_pow c zl a`;
                ASSUME `(t:C->C) gm =
                  ring_mul c (ring_pow c zl (nsum (1..n) (\i. (D:num->num) i * k
                    i)))
                    gm`] THEN
    SIMP_TAC[RING_POW_POW; ASSUME `(zl:C) IN ring_carrier c`] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_mul c (gm:C)
        (ring_pow c zl (nsum (1..n) (\i. (D:num->num) i * k i) +
                        a * (W * (p EXP N - 1))))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[RING_POW_ADD; ASSUME `(zl:C) IN ring_carrier c`] THEN
      MATCH_MP_TAC(RING_RULE
       `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                    z IN ring_carrier r
                    ==> ring_mul r (ring_mul r x y) z =
                        ring_mul r y (ring_mul r x z)`) THEN
      SIMP_TAC[RING_POW; ASSUME `(zl:C) IN ring_carrier c`;
               ASSUME `(gm:C) IN ring_carrier c`];
      AP_TERM_TAC THEN MATCH_MP_TAC RING_POW_CONG_ROOT_OF_UNITY THEN
      EXISTS_TAC `p EXP f` THEN ASM_REWRITE_TAC[]];
    EXPAND_TAC "Y" THEN ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
    SUBGOAL_THEN
     `ring_pow c (ring_pow c (zl:C) (W * (p EXP N - 1))) (p EXP f) = ring_1 c`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_POW] THEN
    EXPAND_TAC "gm" THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_POW o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_POW THEN ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    EXPAND_TAC "U" THEN
    SIMP_TAC[RING_PRODUCT_NSUM; RING_OF_NUM; FINITE_NUMSEG] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_PRODUCT_MUL o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN
      MATCH_MP_TAC RING_POW THEN ASM_MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "fam" (fun th -> MP_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
     STRIP_ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (STRIP_ASSUME_TAC o CONJUNCT2)))) THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN
    SUBGOAL_THEN `(p EXP (N - f) * (D:num->num) i) * p EXP f = p EXP N * D i`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `p EXP N = p EXP (N - f) * p EXP f` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_OF_NUM; RING_POW_POW] THEN
    REWRITE_TAC[MULT_SYM]]);;

(* K1.B, the valuation of a coboundary relation (see the header).            *)

let PADIC_INERTIA_KUMMER_VALUATION_COBOUNDARY = prove
 (`!p (c:C ring) h g (M:X group) N zeta n (b:num->C) nn (u:num->C) (d:num->X) w.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!x. x IN group_carrier M ==> group_pow M x (p EXP N) = group_id M) /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!i. 1 <= i /\ i <= n
             ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                 g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i) /\
                 ring_pow c (b i) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                 d i IN group_carrier M) /\
        w IN group_carrier M /\
        (!t k a. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                      (h o padic_integer_inclusion p)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1) /\
                 (!i. 1 <= i /\ i <= n
                      ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i)) /\
                 (!z. z IN ring_carrier c /\
                      ring_pow c z (p EXP N) = ring_1 c
                      ==> t z = ring_pow c z a)
                 ==> group_sum M (1..n) (\i. group_pow M (d i) (k i)) =
                     group_div M (group_pow M w a) w)
        ==> group_sum M (1..n) (\i. group_pow M (d i) (nn i)) = group_id M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fam") (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "rel"))))))))))))) THEN
  MP_TAC(ISPECL [`M:X group`; `p:num`; `N:num`]
    FINITE_ABELIAN_GROUP_PRIME_POWER_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->X`
   (X_CHOOSE_THEN `f:num->num` (CONJUNCTS_THEN2 (LABEL_TAC "xl")
     (CONJUNCTS_THEN2 (LABEL_TAC "onto") (LABEL_TAC "inj")))))) THEN
  SUBGOAL_THEN `!l. 1 <= l /\ l <= m ==> (x:num->X) l IN group_carrier M`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?D. !i. 1 <= i /\ i <= n
            ==> (d:num->X) i =
                group_sum M (1..m) (\l. group_pow M ((x:num->X) l) (D i l))`
  (X_CHOOSE_THEN `D:num->num->num` (LABEL_TAC "Ddef")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN USE_THEN "onto" MATCH_MP_TAC THEN
    USE_THEN "fam" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "onto" (MP_TAC o SPEC `w:X`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->num` (LABEL_TAC "Wdef")) THEN
  SUBGOAL_THEN `group_pow M (w:X) (p EXP N) = group_id M` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. group_pow M (w:X) e =
        group_sum M (1..m) (\l. group_pow M ((x:num->X) l) (W l * e))`
  (LABEL_TAC "wpow") THENL
   [X_GEN_TAC `e:num` THEN USE_THEN "Wdef" (fun th -> GEN_REWRITE_TAC
      (LAND_CONV o LAND_CONV) [th]) THEN
    MP_TAC(ISPECL [`M:X group`; `1..m`;
                   `\l. group_pow M ((x:num->X) l) (W l)`; `e:num`]
      ABELIAN_GROUP_SUM_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN
      REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_POW THEN ASM_SMT_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_POW_POW THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "Wdef" (K ALL_TAC) THEN
  SUBGOAL_THEN `SUC(p EXP N - 1) = p EXP N` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `!x:num. ~(x = 0) ==> SUC(x - 1) = x`) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv M (w:X) = group_pow M w (p EXP N - 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    SIMP_TAC[GROUP_POW; ASSUME `(w:X) IN group_carrier M`] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 group_pow)] THEN
    REWRITE_TAC[ASSUME `SUC(p EXP N - 1) = p EXP N`;
                ASSUME `group_pow M (w:X) (p EXP N) = group_id M`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. group_sum M (1..n) (\i. group_pow M ((d:num->X) i) (k i)) =
        group_sum M (1..m)
          (\l. group_pow M ((x:num->X) l)
                 (nsum (1..n) (\i. (D:num->num->num) i l * k i)))`
  (LABEL_TAC "dsum") THENL
   [X_GEN_TAC `k:num->num` THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `group_sum M (1..n)
        (\i. group_pow M (group_sum M (1..m)
               (\l. group_pow M ((x:num->X) l) ((D:num->num->num) i l))) (k
                 i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "Ddef" (fun th -> ACCEPT_TAC(MP (SPEC `i:num` th)
        (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`))));
      MATCH_MP_TAC COORDINATES_DOUBLE_SUM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "dsum" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  USE_THEN "xl" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `l:num` th)
    (CONJ (ASSUME `1 <= (l:num)`) (ASSUME `(l:num) <= m`)))) THEN
  ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `N:num`; `(f:num->num) l`; `zeta:C`; `n:num`;
                 `b:num->C`; `nn:num->num`; `u:num->C`;
                 `\i. (D:num->num->num) i l`; `(W:num->num) l`]
    PADIC_INERTIA_KUMMER_VALUATION_CYCLIC) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    USE_THEN "fam" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
      (CONJ (ASSUME `1 <= (i:num)`) (ASSUME `(i:num) <= n`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`; `a:num`] THEN STRIP_TAC THEN
  USE_THEN "rel" (MP_TAC o SPECL [`t:C->C`; `k:num->num`; `a:num`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "dsum" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[group_div; ASSUME `group_inv M (w:X) = group_pow M w (p EXP N -
    1)`] THEN
  SIMP_TAC[GSYM GROUP_POW_ADD; ASSUME `(w:X) IN group_carrier M`] THEN
  USE_THEN "wpow" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `a + (p EXP N - 1) = a + p EXP N - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `!x a:num. ~(x = 0) ==> a + (x - 1) = a + x -
     1`) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`M:X group`; `p:num`; `m:num`; `x:num->X`; `f:num->num`;
                 `\l. nsum (1..n) (\i. (D:num->num->num) i l * k i)`;
                 `\l. (W:num->num) l * (a + p EXP N - 1)`]
    COORDINATES_POW_SUM_EQ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; USE_THEN "inj" ACCEPT_TAC];
    DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[]]);;

(* K1.B for two families of radicands, on 1..n and 1..n'.                    *)

let PADIC_INERTIA_KUMMER_VALUATION_COBOUNDARY_2 = prove
 (`!p (c:C ring) h g (M:X group) N zeta n (b:num->C) nn (u:num->C) (d:num->X)
   n' (b':num->C) nn' (u':num->C) (d':num->X) w.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!x. x IN group_carrier M ==> group_pow M x (p EXP N) = group_id M) /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!i. 1 <= i /\ i <= n
             ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                 g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i) /\
                 ring_pow c (b i) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                 d i IN group_carrier M) /\
        (!j. 1 <= j /\ j <= n'
             ==> b' j IN ring_carrier c /\ u' j IN ring_carrier c /\
                 g(u' j) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u' j) = u' j) /\
                 ring_pow c (b' j) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn' j)) (u' j) /\
                 d' j IN group_carrier M) /\
        w IN group_carrier M /\
        (!t k k' a. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (h o padic_integer_inclusion p)) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    (!i. 1 <= i /\ i <= n
                         ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b
                           i)) /\
                    (!j. 1 <= j /\ j <= n'
                         ==> t(b' j) =
                             ring_mul c (ring_pow c zeta (k' j)) (b' j)) /\
                    (!z. z IN ring_carrier c /\
                         ring_pow c z (p EXP N) = ring_1 c
                         ==> t z = ring_pow c z a)
                    ==> group_mul M
                          (group_sum M (1..n) (\i. group_pow M (d i) (k i)))
                          (group_sum M (1..n') (\j. group_pow M (d' j) (k'
                            j))) =
                        group_div M (group_pow M w a) w)
        ==> group_mul M (group_sum M (1..n) (\i. group_pow M (d i) (nn i)))
                        (group_sum M (1..n') (\j. group_pow M (d' j) (nn' j))) =
            group_id M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `M:X group`; `N:num`; `zeta:C`; `(n:num) + n'`;
                 `\j. if j <= n then (b:num->C) j else (b':num->C)(j - n)`;
                 `\j. if j <= n then (nn:num->num) j else (nn':num->num)(j -
                   n)`;
                 `\j. if j <= n then (u:num->C) j else (u':num->C)(j - n)`;
                 `\j. if j <= n then (d:num->X) j else (d':num->X)(j - n)`;
                 `w:X`] PADIC_INERTIA_KUMMER_VALUATION_COBOUNDARY) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(e:num->num) e'.
      (\j. group_pow M (if j <= n then (d:num->X) j else d'(j - n))
                       (if j <= n then e j else e'(j - n))) =
      (\j. if j <= n then group_pow M (d j) (e j)
           else group_pow M (d'(j - n)) (e'(j - n)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `nn:num->num`)) (concl
            th))) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
        FIRST_X_ASSUM(MP_TAC o SPEC `j - n:num` o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `nn':num->num`)) (concl
            th))) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`; `a:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\j. group_pow M (if j <= n then (d:num->X) j else d'(j - n)) (k j)) =
      (\j. if j <= n then group_pow M (d j) (k j)
           else group_pow M (d'(j - n)) (k((j - n) + n)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_NUMSEG_CONCAT o lhand o
      snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_POW THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `t:C->C` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `k:num->num`)) (concl th) &&
        can (find_term ((=) `b':num->C`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j + n:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `k:num->num`)) (concl th) &&
        can (find_term ((=) `b':num->C`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `(j + n <= n) <=> (j = 0)`; ADD_SUB] THEN
      ASM_SIMP_TAC[ARITH_RULE `1 <= j ==> ~(j = 0)`]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_NUMSEG_CONCAT o lhand o lhand o
    snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* Two Kummer decompositions of one cocycle have the same valuation sum.     *)

let PADIC_INERTIA_KUMMER_VALUATION_UNIQUE = prove
 (`!p (c:C ring) h g (M:X group) N zeta (cc:(C->C)->X) n (b:num->C) nn
   (u:num->C) (a:num->X) n' (b':num->C) nn' (u':num->C) (a':num->X).
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!x. x IN group_carrier M ==> group_pow M x (p EXP N) = group_id M) /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!i. 1 <= i /\ i <= n
             ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                 g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i) /\
                 ring_pow c (b i) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                 a i IN group_carrier M) /\
        (!j. 1 <= j /\ j <= n'
             ==> b' j IN ring_carrier c /\ u' j IN ring_carrier c /\
                 g(u' j) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u' j) = u' j) /\
                 ring_pow c (b' j) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn' j)) (u' j) /\
                 a' j IN group_carrier M) /\
        (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!i. 1 <= i /\ i <= n
                    ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
               ==> cc t = group_sum M (1..n) (\i. group_pow M (a i) (k i))) /\
        (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!j. 1 <= j /\ j <= n'
                    ==> t(b' j) = ring_mul c (ring_pow c zeta (k j)) (b' j))
               ==> cc t = group_sum M (1..n') (\j. group_pow M (a' j) (k j)))
        ==> group_sum M (1..n) (\i. group_pow M (a i) (nn i)) =
            group_sum M (1..n') (\j. group_pow M (a' j) (nn' j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e:num->num.
      group_sum M (1..n')
        (\j. group_pow M (group_inv M ((a':num->X) j)) (e j)) =
      group_inv M (group_sum M (1..n') (\j. group_pow M (a' j) (e j)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_INV o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; IN_NUMSEG; GROUP_POW];
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      ASM_SIMP_TAC[IN_NUMSEG; GROUP_INV_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `M:X group`; `N:num`; `zeta:C`; `n:num`;
                 `b:num->C`; `nn:num->num`; `u:num->C`; `a:num->X`;
                 `n':num`; `b':num->C`; `nn':num->num`; `u':num->C`;
                 `\j. group_inv M ((a':num->X) j)`; `group_id M:X`]
    PADIC_INERTIA_KUMMER_VALUATION_COBOUNDARY_2) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `u':num->C`)) (concl th))) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`; `k':num->num`; `e:num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `group_sum M (1..n') (\j. group_pow M ((a':num->X) j) (k' j)) =
      group_sum M (1..n) (\i. group_pow M ((a:num->X) i) (k i))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(cc:(C->C)->X) t` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_SUM; GROUP_POW_ID; GROUP_DIV_REFL;
                   GROUP_ID]];
    ASM_SIMP_TAC[GSYM group_div; GROUP_DIV_EQ_ID; GROUP_SUM]]);;

(* ------------------------------------------------------------------------- *)
(* The corner identity (K1.C).                                               *)
(* ------------------------------------------------------------------------- *)

(* K1.C, the corner identity (see the header).                               *)

let PADIC_CORNER_KUMMER_VALUATION = prove
 (`!p (c:C ring) h g (A:R ring) N zeta chi1 chi2 cc n (b:num->C) nn (u:num->C)
   (a:num->R) sg.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        FINITE(ring_carrier A) /\ ring_of_num A (p EXP N) = ring_0 A /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p))
             ==> chi1 s IN ring_carrier A /\ chi2 s IN ring_carrier A /\
                 cc s IN ring_carrier A /\
                 ring_unit A (chi1 s) /\ ring_unit A (chi2 s)) /\
        (!s t. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
               t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p))
               ==> chi1(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) =
                   ring_mul A (chi1 s) (chi1 t) /\
                   chi2(group_mul (galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) s t) =
                   ring_mul A (chi2 s) (chi2 t) /\
                   cc(group_mul (galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) s t) =
                   ring_add A (ring_mul A (chi1 s) (cc t))
                              (ring_mul A (cc s) (chi2 t))) /\
        (!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                  (h o padic_integer_inclusion p)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> chi2 t = ring_1 A) /\
        (!s e. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
               (!z. z IN ring_carrier c /\
                    ring_pow c z (p EXP N) = ring_1 c
                    ==> s z = ring_pow c z e)
               ==> ring_mul A (chi1 s) (chi2 s) = ring_of_num A e) /\
        (!i. 1 <= i /\ i <= n
             ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                 g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t(u i) = u i) /\
                 ring_pow c (b i) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                 a i IN ring_carrier A) /\
        (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!i. 1 <= i /\ i <= n
                    ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
               ==> cc t = ring_sum A (1..n)
                            (\i. ring_mul A (ring_of_num A (k i)) (a i))) /\
        sg IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p))
        ==> ring_mul A (ring_sub A (ring_pow A (chi2 sg) 2) (ring_1 A))
              (ring_sum A (1..n)
                 (\i. ring_mul A (ring_of_num A (nn i)) (a i))) =
            ring_0 A`,
  let has_tm tm th = can (find_term ((=) tm)) (concl th) in
  let isfam th = is_forall(concl th) && has_tm `nn:num->num` th &&
                 has_tm `a:num->R` th in
  let iscoc th = is_forall(concl th) && has_tm `cc:(C->C)->R` th &&
                 has_tm `chi1:(C->C)->R` th in
  let iscyc th = is_forall(concl th) && has_tm `ring_of_num (A:R ring)` th &&
                 has_tm `chi1:(C->C)->R` th && not(has_tm `cc:(C->C)->R` th) in
  let isreq th = is_eq(concl th) && type_of(lhs(concl th)) = `:R` &&
                 not(has_tm `p EXP N` th) in
  let RING_FINISH_TAC =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check isreq)) THEN
    W(fun (asl,w) ->
       let th = RING_RULE w in
       (MATCH_ACCEPT_TAC th ORELSE
        (MATCH_MP_TAC th THEN ASM_SIMP_TAC[RING_SUM; RING_OF_NUM; GROUP_MUL])))
          in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `N = 0` THENL
   [UNDISCH_TAC `ring_of_num (A:R ring) (p EXP N) = ring_0 A` THEN
    ASM_REWRITE_TAC[EXP; RING_OF_NUM_1] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x:R. x IN ring_carrier A ==> x = ring_0 A` MATCH_MP_TAC THENL
     [X_GEN_TAC `x:R` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `ring_mul A (ring_1 A) (x:R)` THEN CONJ_TAC THENL
       [SIMP_TAC[RING_MUL_LID; ASSUME `(x:R) IN ring_carrier A`];
        ASM_SIMP_TAC[RING_MUL_LZERO]];
      MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_SUM] THEN
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
      MATCH_MP_TAC RING_POW THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(c:C ring) /\ integral_domain c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
     FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP N = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (zeta:C) (p EXP N) = ring_1 c` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `zeta:C`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?si:C->C.
      si IN group_carrier(galois_group(padic_integer_ring p,c) ((h:((num->int->
        bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) /\
      group_inv (galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#
        (num->int->bool)->bool)->C) o padic_integer_inclusion p)) sg = si /\
      group_mul (galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#
        (num->int->bool)->bool)->C) o padic_integer_inclusion p)) si sg =
        group_id (galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#
        (num->int->bool)->bool)->C) o padic_integer_inclusion p)) /\
      (!y. (sg:C->C)(si y) = y) /\ (!y. si((sg:C->C) y) = y)`
  (X_CHOOSE_THEN `si:C->C` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `group_inv (galois_group(padic_integer_ring p,c) ((h:((num->int->
     bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) (sg:C->
     C)` THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV] THEN
    MP_TAC(ISPECL [`galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#
      (num->int->bool)->bool)->C) o padic_integer_inclusion p)`; `sg:C->C`]
      GROUP_MUL_RINV) THEN
    MP_TAC(ISPECL [`galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#
      (num->int->bool)->bool)->C) o padic_integer_inclusion p)`; `sg:C->C`]
      GROUP_MUL_LINV) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; FUN_EQ_THM; o_THM; I_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (sg:C->C) /\ ring_homomorphism(c,c) (si:C->C) /\
    (!x. x IN ring_carrier c ==> sg x IN ring_carrier c) /\
    (!x. x IN ring_carrier c ==> si x IN ring_carrier c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p`;
                 `si:C->C`; `zeta:C`; `p EXP N`]
    GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `es:num`) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c) ((h:((num->int->
     bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> group_mul (galois_group(padic_integer_ring p,c) ((h:((num->int->
          bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) si
          (group_mul (galois_group(padic_integer_ring p,c) ((h:((num->int->
          bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) t sg)
          IN group_carrier(galois_group(padic_integer_ring p,c) ((h:((num->int->
          bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) /\
            (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c (group_mul (galois_group(padic_integer_ring
                   p,c) ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p)) si (group_mul
                   (galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#
                   (num->int->bool)->bool)->C) o padic_integer_inclusion p)) t
                   sg) y)
                                y) < &1) /\
            (!y. group_mul (galois_group(padic_integer_ring p,c) ((h:((num->
              int->bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion
              p)) si (group_mul (galois_group(padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p)) t sg) y = si(t(sg y)))`
  (LABEL_TAC "conj") THENL
   [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC;
      REWRITE_TAC[GALOIS_GROUP; o_THM]] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `c:C ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                     padic_integer_inclusion p`;
                   `t:C->C`; `zeta:C`; `p EXP N`]
      GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `et:num`) THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->
      bool)->C`; `g:C->real`; `sg:C->C`;
                   `t:C->C`; `et:num`] PADIC_INERTIA_CONJUGATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:C` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p EXP N = p * p EXP (N - 1)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT2 EXP)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]];
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
    REWRITE_TAC[absolute_value] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0 c:C` o CONJUNCT1) THEN
    REWRITE_TAC[RING_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#(num->
     int->bool)->bool)->C) o padic_integer_inclusion p)) IN
     group_carrier(galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#
     (num->int->bool)->bool)->C) o padic_integer_inclusion p)) /\
    (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
         ==> g(ring_sub c (group_id(galois_group(padic_integer_ring p,c)
           ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)) y) y) < &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN REWRITE_TAC[GALOIS_GROUP; I_THM] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi2:(C->C)->R)(group_id(galois_group(padic_integer_ring p,c)
    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion
    p))) = ring_1 A` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= n ==> (a:num->R) i IN ring_carrier A`
  (LABEL_TAC "aA") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(cc:(C->C)->R)(group_id(galois_group(padic_integer_ring p,c)
    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion
    p))) = ring_0 A` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum A (1..n) (\i. ring_mul A (ring_of_num A ((\i:num. 0) i))
                               ((a:num->R) i))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GALOIS_GROUP; I_THM; RING_POW_0] THEN
      ASM_SIMP_TAC[RING_MUL_LID];
      REWRITE_TAC[RING_OF_NUM_0] THEN
      TRANS_TAC EQ_TRANS `ring_sum A (1..n) (\i:num. ring_0 A:R)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN
        USE_THEN "aA" (fun th -> SIMP_TAC[IN_NUMSEG; RING_MUL_LZERO; th]);
        REWRITE_TAC[RING_SUM_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi1:(C->C)->R) si IN ring_carrier A /\
    (chi2:(C->C)->R) si IN ring_carrier A /\
    (cc:(C->C)->R) si IN ring_carrier A /\ chi1 sg IN ring_carrier A /\
    chi2 sg IN ring_carrier A /\ cc sg IN ring_carrier A /\
    ring_unit A (chi1 si)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul A ((cc:(C->C)->R) si) ((chi2:(C->C)->R) sg) =
    ring_neg A (ring_mul A ((chi1:(C->C)->R) si) (cc sg)) /\
    ring_mul A (chi2 si) (chi2 sg) = ring_1 A`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`si:C->C`; `sg:C->C`] o
      check (fun th -> is_forall(concl th) && has_tm `cc:(C->C)->R` th &&
                       has_tm `chi1:(C->C)->R` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LNEG_UNIQUE THEN
      ASM_SIMP_TAC[RING_MUL];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:num->R) (k:num->num) m.
      (!i. 1 <= i /\ i <= m ==> f i IN ring_carrier A)
      ==> group_sum (ring_additive_group A) (1..m)
            (\i. group_pow (ring_additive_group A) (f i) (k i)) =
          ring_sum A (1..m) (\i. ring_mul A (ring_of_num A (k i)) (f i))`
  (LABEL_TAC "conv") THENL
   [REPEAT STRIP_TAC THEN
    SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; FINITE_NUMSEG] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[IN_NUMSEG; GROUP_POW_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s (f:num->num).
      s IN ring_carrier A
      ==> ring_sum A (1..n)
            (\i. ring_mul A (ring_of_num A (f i))
                   (ring_mul A s ((a:num->R) i))) =
          ring_mul A s
            (ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (f i)) (a i)))`
  (LABEL_TAC "smul") THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [USE_THEN "aA" (fun th ->
        ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL; RING_OF_NUM; th]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "aA" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`A:R ring`; `ring_of_num A ((f:num->num) i):R`; `s:R`;
                   `(a:num->R) i`]
      (RING_RULE `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                              z IN ring_carrier r
                   ==> ring_mul r x (ring_mul r y z) =
                       ring_mul r y (ring_mul r x z)`)) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e (f:num->num).
      ring_sum A (1..n)
        (\i. ring_mul A (ring_of_num A (e * f i)) ((a:num->R) i)) =
      ring_mul A (ring_of_num A e)
        (ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (f i)) (a i)))`
  (LABEL_TAC "nmul") THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "smul" (MP_TAC o SPECL [`ring_of_num A e:R`; `f:num->num`]) THEN
    REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "aA" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MP_TAC(ISPECL [`A:R ring`; `ring_of_num A e:R`;
                   `ring_of_num A ((f:num->num) i):R`; `(a:num->R) i`]
      (RING_RULE `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                              z IN ring_carrier r
                   ==> ring_mul r (ring_mul r x y) z =
                       ring_mul r y (ring_mul r x z)`)) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->
    bool)->C`; `g:C->real`;
                 `ring_additive_group(A:R ring)`; `N:num`; `zeta:C`; `n:num`;
                 `b:num->C`; `nn:num->num`; `u:num->C`;
                 `\i. ring_mul A (ring_mul A ((chi1:(C->C)->R) si)
                                    ((chi2:(C->C)->R) sg)) ((a:num->R) i)`;
                 `n:num`; `\j. (sg:C->C)((b:num->C) j)`; `nn:num->num`;
                 `\j. (sg:C->C)((u:num->C) j)`;
                 `\j. ring_mul A (ring_neg A (ring_of_num A es))
                        ((a:num->R) j)`;
                 `ring_neg A (ring_mul A ((chi1:(C->C)->R) si)
                                ((cc:(C->C)->R) sg))`]
    PADIC_INERTIA_KUMMER_VALUATION_COBOUNDARY_2) THEN
  REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_RING_ADDITIVE_GROUP; RING_MUL_LZERO];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `i:num` o check isfam) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[RING_MUL];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `j:num` o check isfam) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->
          bool)->bool)->C`; `g:C->real`; `sg:C->C`;
                       `(u:num->C) j`] PADIC_GALOIS_UNIT_BALL_INVARIANT) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
        USE_THEN "conj" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o
          SPEC `group_mul (galois_group(padic_integer_ring p,c) ((h:((num->int->
            bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) si
            (group_mul (galois_group(padic_integer_ring p,c) ((h:((num->int->
            bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) t
            sg)` o
          check (fun th -> is_forall(concl th) && has_tm `(u:num->C) j`
            th)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `sg:C->C`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(c,c) (sg:C->C)`))] THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                      (ASSUME `ring_homomorphism(c,c) (sg:C->C)`);
                     MATCH_MP RING_HOMOMORPHISM_MUL
                      (ASSUME `ring_homomorphism(c,c) (sg:C->C)`);
                     MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                      (ASSUME `ring_homomorphism(c,c) (sg:C->C)`);
                     RING_OF_NUM; RING_POW];
        ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_OF_NUM]];
      ASM_SIMP_TAC[RING_MUL; RING_NEG];
      MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`; `k':num->num`; `e:num`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_OF_NUM;
        GROUP_POW_RING_ADDITIVE_GROUP] THEN
      SUBGOAL_THEN `(chi2:(C->C)->R) t = ring_1 A` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(cc:(C->C)->R) t =
        ring_sum A (1..n) (\i. ring_mul A (ring_of_num A (k i)) ((a:num->R) i))`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(chi1:(C->C)->R) t = ring_of_num A e` ASSUME_TAC THENL
       [SUBGOAL_THEN `(chi1:(C->C)->R) t IN ring_carrier A` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `e:num`] o check iscyc) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RID];
        ALL_TAC] THEN
      USE_THEN "conj" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN
       `!j. 1 <= j /\ j <= n
            ==> group_mul (galois_group(padic_integer_ring p,c) ((h:((num->int->
              bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) si
              (group_mul (galois_group(padic_integer_ring p,c) ((h:((num->int->
              bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) t
              sg) ((b:num->C) j) =
                ring_mul c (ring_pow c zeta (es * k' j)) (b j)`
      ASSUME_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
          is_forall(concl th) && has_tm `k':num->num` th)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC `j:num` o check isfam) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                      (ASSUME `ring_homomorphism(c,c) (si:C->C)`);
                     MATCH_MP RING_HOMOMORPHISM_POW
                      (ASSUME `ring_homomorphism(c,c) (si:C->C)`);
                     RING_POW; RING_POW_POW];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(cc:(C->C)->R)(group_mul (galois_group(padic_integer_ring p,c)
         ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p)) si (group_mul
         (galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#(num->int->
         bool)->bool)->C) o padic_integer_inclusion p)) t sg)) =
        ring_mul A (ring_of_num A es)
          (ring_sum A (1..n)
             (\j. ring_mul A (ring_of_num A (k' j)) ((a:num->R) j)))`
      ASSUME_TAC THENL
       [USE_THEN "nmul" (fun th -> REWRITE_TAC[GSYM th]) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_mul (galois_group(padic_integer_ring p,c) ((h:((num->
        int->bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p)) t
        sg IN group_carrier(galois_group(padic_integer_ring p,c) ((h:((num->
        int->bool)#(num->int->bool)->bool)->C) o padic_integer_inclusion p))`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`si:C->C`; `group_mul
        (galois_group(padic_integer_ring p,c) ((h:((num->int->bool)#(num->int->
        bool)->bool)->C) o padic_integer_inclusion p)) t sg`] o
        check iscoc) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `sg:C->C`] o check iscoc) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      RING_FINISH_TAC];
    ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_OF_NUM;
      GROUP_POW_RING_ADDITIVE_GROUP] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul A ((chi1:(C->C)->R) si) ((chi2:(C->C)->R) si) = ring_of_num A es`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`si:C->C`; `es:num`] o check iscyc) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_unit A ((chi1:(C->C)->R) si)` THEN
      REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`A:R ring`; `(chi1:(C->C)->R) si`; `(chi2:(C->C)->R) sg`;
                   `(chi2:(C->C)->R) si`; `ring_of_num A es:R`; `y:R`;
                   `ring_sum A (1..n)
                      (\i. ring_mul A (ring_of_num A (nn i)) ((a:num->R) i))`]
     (RING_RULE
       `!r c1 s2 i2 E y V:A.
          c1 IN ring_carrier r /\ s2 IN ring_carrier r /\
          i2 IN ring_carrier r /\ E IN ring_carrier r /\
          y IN ring_carrier r /\ V IN ring_carrier r /\
          ring_add r (ring_mul r (ring_mul r c1 s2) V)
                     (ring_mul r (ring_neg r E) V) = ring_0 r /\
          ring_mul r c1 i2 = E /\ ring_mul r i2 s2 = ring_1 r /\
          ring_mul r c1 y = ring_1 r
          ==> ring_mul r (ring_sub r (ring_pow r s2 2) (ring_1 r)) V =
              ring_0 r`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM; RING_OF_NUM]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Unit radicands (K1.D).                                                    *)
(* ------------------------------------------------------------------------- *)

(* K1.D, unit radicands when the valuation sum vanishes (see the header).    *)

let PADIC_INERTIA_COCYCLE_UNIT_KUMMER = prove
 (`!p (c:C ring) h g (M:X group) N zeta (cc:(C->C)->X) n (b:num->C) nn
   (u:num->C) (a:num->X).
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        abelian_group M /\
        zeta IN ring_carrier c /\ ring_order c zeta = p EXP N /\
        (!i. 1 <= i /\ i <= n
             ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
                 ring_pow c (b i) (p EXP N) =
                 ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
                 a i IN group_carrier M) /\
        (!t k. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               (!i. 1 <= i /\ i <= n
                    ==> t(b i) = ring_mul c (ring_pow c zeta (k i)) (b i))
               ==> cc t = group_sum M (1..n) (\i. group_pow M (a i) (k i))) /\
        group_sum M (1..n) (\i. group_pow M (a i) (nn i)) = group_id M
        ==> ?b'. (!i. 1 <= i /\ i <= n
                      ==> b' i IN ring_carrier c /\
                          ring_pow c (b' i) (p EXP N) = u i) /\
                 (!t k. t IN group_carrier
                              (galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
                        (!y. y IN ring_carrier c /\ g y <= &1
                             ==> g(ring_sub c (t y) y) < &1) /\
                        (!i. 1 <= i /\ i <= n
                             ==> t(b' i) =
                                 ring_mul c (ring_pow c zeta (k i)) (b' i))
                        ==> cc t =
                            group_sum M (1..n) (\i. group_pow M (a i) (k i)))`,
  let has_tm tm th = can (find_term ((=) tm)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring) /\ integral_domain c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
     FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p EXP N = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num c p = ring_0 (c:C ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->
     bool)->C`; `g:C->real`]
      PADIC_INERTIA_FIXED_POWER_UNIT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_of_num c p:C`; `p EXP N`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(w:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `w:C`; `p EXP N`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v = ring_inv c (w:C)` THEN
  SUBGOAL_THEN
   `(v:C) IN ring_carrier c /\ ring_mul c v w = ring_1 c /\
    ring_pow c v (p EXP N) = ring_inv c (ring_of_num c p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; RING_POW_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_mul c (ring_pow c (v:C) m) (ring_pow c w m) = ring_1 c /\
        ring_mul c (ring_pow c (ring_of_num c p) m)
                   (ring_pow c (ring_inv c (ring_of_num c p)) m) = ring_1 c`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; RING_OF_NUM;
                              FIELD_MUL_RINV; RING_POW_ONE];
    ALL_TAC] THEN
  EXISTS_TAC `\i. ring_mul c ((b:num->C) i) (ring_pow c (v:C) (nn i))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && has_tm `nn:num->num` th &&
      has_tm `a:num->X` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_MUL_POW] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[RING_POW_MUL] THEN
    MP_TAC(ISPECL [`c:C ring`; `ring_pow c (ring_of_num c p) (nn(i:num)):C`;
                   `ring_pow c (ring_inv c (ring_of_num c p)) (nn(i:num)):C`;
                   `(u:num->C) i`]
      (RING_RULE `!r x y z:A. ring_mul r x y = ring_1 r
                   ==> ring_mul r (ring_mul r x z) y = z`)) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `k:num->num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C) /\ ring_automorphism c t`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM;
     GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `t:C->C`; `zeta:C`; `p EXP N`; `w:C`]
    RING_HOMOMORPHISM_KUMMER_EXPONENT_EXISTS) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                (ASSUME `ring_homomorphism(c,c) (t:C->C)`)] THEN
  DISCH_THEN(X_CHOOSE_TAC `k0:num`) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `\i. (k:num->num) i + k0 * nn i`] o
    check (fun th -> is_forall(concl th) && has_tm `cc:(C->C)->X` th)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && has_tm `nn:num->num` th &&
      has_tm `a:num->X` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && has_tm `k:num->num` th &&
      has_tm `v:C` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `(b:num->C) i =
      ring_mul c (ring_mul c (b i) (ring_pow c (v:C) (nn i)))
                 (ring_pow c w (nn i))`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th] THEN
               GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [MP_TAC(ISPECL [`c:C ring`; `ring_pow c (v:C) (nn(i:num))`;
                     `ring_pow c (w:C) (nn(i:num))`; `(b:num->C) i`]
        (RING_RULE `!r x y z:A. ring_mul r x y = ring_1 r
                     ==> z = ring_mul r (ring_mul r z x) y`)) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_mul c ((b:num->C) i) (ring_pow c (v:C) (nn(i:num)))`;
                   `ring_pow c (w:C) (nn(i:num))`]
      (MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(c,c) (t:C->C)`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; DISCH_THEN
      SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(c,c) (t:C->C)`)] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_MUL; RING_POW_ADD] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b x y:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r a x) (ring_mul r b y) =
            ring_mul r (ring_mul r a b) (ring_mul r x y)`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`M:X group`; `n:num`; `a:num->X`; `k:num->num`;
                 `nn:num->num`; `k0:num`] COORDINATES_SUM_MUL_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[GROUP_POW_ID; GROUP_MUL_RID; GROUP_SUM]);;
