(* ========================================================================= *)
(* The level groups: Gamma_H(M) inside Gamma_0(M), the upper group           *)
(* Gamma^0(l), the map cohcarrier_conj_upper and finite index, on SL2(Z) and *)
(* congruence subgroups. The carrier H1 = Hom(Gamma_H(M), A) and its         *)
(* operators follow. The file needs Library/sl2z.ml.                         *)
(*                                                                           *)
(*   cohcarrier_gamma_h, COHCARRIER_GAMMA0_UNITS,                            *)
(*   COHCARRIER_GAMMA_H_SUBGROUP and COHCARRIER_GAMMA_H_NORMAL:              *)
(*   Gamma_H(M).                                                             *)
(*                                                                           *)
(*   cohcarrier_gamma0_upper, cohcarrier_conj_upper and                      *)
(*   COHCARRIER_CONJ_UPPER_HOMOMORPHISM: the upper group and the upper       *)
(*   conjugation.                                                            *)
(*                                                                           *)
(*   COHCARRIER_GAMMA_H_UPPER_FINITE_INDEX: finite index.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

needs "Library/sl2z.ml";;

(* ------------------------------------------------------------------------- *)
(* The level groups. cohcarrier_gamma_h M H: the m in congruence_subgroup_0  *)
(* M whose entry d = m$2$2, cast to Z/M, lies in H, a subgroup of the unit   *)
(* group of integer_mod_ring M. The theorems are IN_COHCARRIER_GAMMA_H_MAT2, *)
(* COHCARRIER_GAMMA_H_SUBSET_GAMMA0, COHCARRIER_GAMMA_H_TOP and              *)
(* COHCARRIER_GAMMA_H_NORMAL. COHCARRIER_GAMMA0_UNITS: m |-> d mod M is a    *)
(* homomorphism from Gamma_0(M) to the unit group, so Gamma_H(M) is a        *)
(* subgroup of SL2(Z) (COHCARRIER_GAMMA_H_SUBGROUP).                         *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_gamma_h = new_definition
 `cohcarrier_gamma_h M (H:int->bool) =
        {m:int^2^2 | m IN congruence_subgroup_0 M /\
                     ring_of_int (integer_mod_ring M) (m$2$2) IN H}`;;

let IN_COHCARRIER_GAMMA_H_MAT2 = prove
 (`!M (H:int->bool) a b c d.
        ring_mat2 a b c d IN cohcarrier_gamma_h M H <=>
        a * d - b * c = &1 /\ &M divides c /\ d rem &M IN H`,
  REWRITE_TAC[cohcarrier_gamma_h; IN_ELIM_THM; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT; INTEGER_MOD_RING_OF_INT; CONJ_ASSOC]);;

let COHCARRIER_GAMMA_H_SUBSET_GAMMA0 = prove
 (`!M (H:int->bool). cohcarrier_gamma_h M H SUBSET congruence_subgroup_0 M`,
  REWRITE_TAC[cohcarrier_gamma_h] THEN SET_TAC[]);;

let COHCARRIER_GAMMA0_UNITS = prove
 (`!M. group_homomorphism
        (subgroup_generated (special_linear_group integer_ring)
           (congruence_subgroup_0 M),
         unit_group(integer_mod_ring M))
        (\m:int^2^2. ring_of_int (integer_mod_ring M) (m$2$2))`,
  GEN_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0;
           CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_ELIM_THM;
              RING_MAT2_COMPONENT; SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REPEAT DISCH_TAC THEN
    REWRITE_TAC[INTEGER_MOD_RING_UNIT; RING_OF_INT] THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INT_REM_DIV] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    REPEAT DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
    REPEAT DISCH_TAC THEN
    REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL] THEN
    SUBGOAL_THEN
     `ring_of_int (integer_mod_ring M) c = ring_0 (integer_mod_ring M)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR];
      ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_OF_INT; RING_MUL]]);;

let COHCARRIER_GAMMA_H_SUBGROUP = prove
 (`!M (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> cohcarrier_gamma_h M H subgroup_of
            special_linear_group integer_ring`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
       (congruence_subgroup_0 M):(int^2^2)group`;
    `unit_group(integer_mod_ring M)`;
    `\m:int^2^2. ring_of_int (integer_mod_ring M) (m$2$2)`;
    `H:int->bool`] SUBGROUP_OF_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[COHCARRIER_GAMMA0_UNITS] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ; GSYM cohcarrier_gamma_h] THEN
  SIMP_TAC[]);;

let COHCARRIER_GAMMA_H_TOP = prove
 (`!M. cohcarrier_gamma_h M (group_carrier(unit_group(integer_mod_ring M))) =
       congruence_subgroup_0 M`,
  GEN_TAC THEN REWRITE_TAC[cohcarrier_gamma_h] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:int^2^2. x IN s ==> P x) ==> {x | x IN s /\ P x} = s`) THEN
  X_GEN_TAC `m:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPEC `M:num` COHCARRIER_GAMMA0_UNITS) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `m:int^2^2` o CONJUNCT1) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0]);;

let COHCARRIER_GAMMA_H_NORMAL = prove
 (`!M (H:int->bool) s g.
        s IN congruence_subgroup_0 M /\ g IN cohcarrier_gamma_h M H
        ==> group_mul (special_linear_group integer_ring) s
             (group_mul (special_linear_group integer_ring) g
               (group_inv (special_linear_group integer_ring) s))
            IN cohcarrier_gamma_h M H`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
               IN_COHCARRIER_GAMMA_H_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(&M:int) divides c` THEN
    UNDISCH_TAC `(&M:int) divides c'` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c * (a' * --b + b' * a) + d * (c' * --b + d' * a)) rem &M = d' rem &M`
  SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  UNDISCH_TAC `(&M:int) divides c` THEN UNDISCH_TAC `(&M:int) divides c'` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Taylor-Wiles levels. cohcarrier_tw_level                                  *)
(* N Q = N * nproduct Q I, the level of N and a set Q of auxiliary primes.   *)
(* cohcarrier_tw_units p M V (the group H_Q): the units u of Z/M such that   *)
(* for every v in V some power u pow c with c coprime to p is 1 mod v, i.e.  *)
(* u mod v is a p'-element; a subgroup of the unit group when every v in V   *)
(* divides M (COHCARRIER_TW_UNITS_SUBGROUP). cohcarrier_tw_diamonds_at M V:  *)
(* the units d with d == 1 mod (M DIV nproduct V I), the diamonds at V; a    *)
(* subgroup when nproduct V I divides M                                      *)
(* (COHCARRIER_TW_DIAMONDS_AT_SUBGROUP).                                     *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_tw_level = new_definition
 `cohcarrier_tw_level N (Q:num->bool) = N * nproduct Q I`;;

let cohcarrier_tw_units = new_definition
 `cohcarrier_tw_units p M (V:num->bool) =
    {u:int | u IN group_carrier(unit_group(integer_mod_ring M)) /\
             !v. v IN V ==> ?c. coprime(c,p) /\ (u pow c == &1) (mod &v)}`;;

let cohcarrier_tw_diamonds_at = new_definition
 `cohcarrier_tw_diamonds_at M (V:num->bool) =
    {d:int | d IN group_carrier(unit_group(integer_mod_ring M)) /\
             (d == &1) (mod &(M DIV nproduct V I))}`;;

let COHCARRIER_TW_UNITS_SUBGROUP = prove
 (`!(p:num) (M:num) (V:num->bool).
        (!v:num. v IN V ==> v divides M)
        ==> cohcarrier_tw_units p M V subgroup_of
            unit_group(integer_mod_ring M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_divides] THEN DISCH_TAC THEN
  REWRITE_TAC[subgroup_of; cohcarrier_tw_units; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SET_TAC[];
    REWRITE_TAC[GROUP_ID];
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&v:int) divides &M` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `1` THEN
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_POW_1; COPRIME_1] THEN
    SUBGOAL_THEN `(&1 rem &M == &1:int) (mod &M)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `(&v:int) divides &M` THEN CONV_TAC INTEGER_RULE;
    X_GEN_TAC `x:int` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&v:int) divides &M` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:int) IN group_carrier(unit_group(integer_mod_ring M))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
    REWRITE_TAC[INTEGER_MOD_RING; INT_REM_EQ] THEN
    DISCH_THEN(MP_TAC o SPEC `c:num` o MATCH_MP INT_CONG_POW) THEN
    REWRITE_TAC[INT_POW_MUL; INT_POW_ONE] THEN
    UNDISCH_TAC `((x:int) pow c == &1) (mod &v)` THEN
    UNDISCH_TAC `(&v:int) divides &M` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "y"))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(&v:int) divides &M` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "x" (MP_TAC o SPEC `v:num`) THEN
    REMOVE_THEN "y" (MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c * d:num` THEN ASM_REWRITE_TAC[COPRIME_LMUL] THEN
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN
    SUBGOAL_THEN `((x:int) pow (c * d) == &1) (mod &v) /\
                  ((y:int) pow (c * d) == &1) (mod &v)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ONCE_REWRITE_TAC[MULT_SYM]] THEN
      REWRITE_TAC[GSYM INT_POW_POW] THENL
       [UNDISCH_TAC `((x:int) pow c == &1) (mod &v)` THEN
        DISCH_THEN(MP_TAC o SPEC `d:num` o MATCH_MP INT_CONG_POW);
        UNDISCH_TAC `((y:int) pow d == &1) (mod &v)` THEN
        DISCH_THEN(MP_TAC o SPEC `c:num` o MATCH_MP INT_CONG_POW)] THEN
      REWRITE_TAC[INT_POW_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(((x:int) * y) rem &M == x * y) (mod &M)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `c * d:num` o MATCH_MP INT_CONG_POW) THEN
    REWRITE_TAC[INT_POW_MUL] THEN
    MAP_EVERY UNDISCH_TAC
     [`((x:int) pow (c * d) == &1) (mod &v)`;
      `((y:int) pow (c * d) == &1) (mod &v)`;
      `(&v:int) divides &M`] THEN
    CONV_TAC INTEGER_RULE]);;

let COHCARRIER_TW_DIAMONDS_AT_SUBGROUP = prove
 (`!(M:num) (V:num->bool).
        nproduct V I divides M
        ==> cohcarrier_tw_diamonds_at M V subgroup_of
            unit_group(integer_mod_ring M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&(M DIV nproduct (V:num->bool) I):int) divides &M`
  MP_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
      [SYM(REWRITE_RULE[DIVIDES_DIV_MULT] th)]) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; cohcarrier_tw_diamonds_at; IN_ELIM_THM] THEN
  SPEC_TAC(`M DIV nproduct (V:num->bool) I`,`m:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [SET_TAC[];
    REWRITE_TAC[GROUP_ID];
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN
    SUBGOAL_THEN `(&1 rem &M == &1:int) (mod &M)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `(&m:int) divides &M` THEN CONV_TAC INTEGER_RULE;
    X_GEN_TAC `x:int` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC `(x:int) IN group_carrier(unit_group(integer_mod_ring M))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
    REWRITE_TAC[INTEGER_MOD_RING; INT_REM_EQ] THEN
    UNDISCH_TAC `(x:int == &1) (mod &m)` THEN
    UNDISCH_TAC `(&m:int) divides &M` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN
    SUBGOAL_THEN `(((x:int) * y) rem &M == x * y) (mod &M)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:int == &1) (mod &m)`; `(y:int == &1) (mod &m)`;
      `(&m:int) divides &M`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The upper group and the upper conjugation. cohcarrier_gamma0_upper l: the *)
(* m in SL2(Z) with l | m$1$2, a subgroup                                    *)
(* (COHCARRIER_GAMMA0_UPPER_SUBGROUP). cohcarrier_conj_upper l: ring_mat2 a  *)
(* b c d |-> ring_mat2 a (b div l) (c * l) d. It maps Gamma_H(M) n           *)
(* Gamma^0(l) into Gamma_H(M) (COHCARRIER_CONJ_UPPER_IN_GAMMA_H), is         *)
(* multiplicative on Gamma^0(l) (COHCARRIER_CONJ_UPPER_MUL), and so is a     *)
(* homomorphism (COHCARRIER_CONJ_UPPER_HOMOMORPHISM).                        *)
(* ------------------------------------------------------------------------- *)

let cohcarrier_gamma0_upper = new_definition
 `cohcarrier_gamma0_upper l =
        {m:int^2^2 | m IN group_carrier(special_linear_group integer_ring) /\
                     &l divides m$1$2}`;;

let cohcarrier_conj_upper = new_definition
 `cohcarrier_conj_upper l (m:int^2^2) =
        ring_mat2 (m$1$1) (m$1$2 div &l) (m$2$1 * &l) (m$2$2)`;;

let IN_COHCARRIER_GAMMA0_UPPER_MAT2 = prove
 (`!l a b c d.
        ring_mat2 a b c d IN cohcarrier_gamma0_upper l <=>
        a * d - b * c = &1 /\ &l divides b`,
  REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM;
              IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2; RING_MAT2_COMPONENT]);;

let COHCARRIER_CONJ_UPPER_MAT2 = prove
 (`!l a b c d.
        cohcarrier_conj_upper l (ring_mat2 a b c d) =
        ring_mat2 a (b div &l) (c * &l) d`,
  REWRITE_TAC[cohcarrier_conj_upper; RING_MAT2_COMPONENT]);;

let COHCARRIER_GAMMA0_UPPER_SUBGROUP = prove
 (`!l. cohcarrier_gamma0_upper l subgroup_of
       special_linear_group integer_ring`,
  GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_gamma0_upper] THEN SET_TAC[];
    REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
                IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    SIMP_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
             IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[FORALL_RING_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
                SPECIAL_LINEAR_GROUP_INTEGER_MAT2] THEN
    CONV_TAC INTEGER_RULE]);;

let COHCARRIER_CONJ_UPPER_IN_GAMMA_H = prove
 (`!M (H:int->bool) l g.
        ~(l = 0) /\ g IN cohcarrier_gamma_h M H /\
        g IN cohcarrier_gamma0_upper l
        ==> cohcarrier_conj_upper l g IN cohcarrier_gamma_h M H`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
              COHCARRIER_CONJ_UPPER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `beta:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&l:int) divides b`)) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&1:int`)) THEN
    CONV_TAC INT_RING;
    UNDISCH_TAC `(&M:int) divides c` THEN CONV_TAC INTEGER_RULE]);;

let COHCARRIER_CONJ_UPPER_MUL = prove
 (`!l g h.
        ~(l = 0) /\ g IN cohcarrier_gamma0_upper l /\
        h IN cohcarrier_gamma0_upper l
        ==> cohcarrier_conj_upper l
              (group_mul (special_linear_group integer_ring) g h) =
            group_mul (special_linear_group integer_ring)
              (cohcarrier_conj_upper l g) (cohcarrier_conj_upper l h)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`;
                       `a':int`; `b':int`; `c':int`; `d':int`] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `beta':int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&l:int) divides b'`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `beta:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&l:int) divides b`)) THEN
  REWRITE_TAC[SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              COHCARRIER_CONJ_UPPER_MAT2] THEN
  SUBGOAL_THEN
   `a * (&l * beta') + (&l * beta) * d' = &l * (a * beta' + beta * d'):int`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_RING);;

let COHCARRIER_CONJ_UPPER_HOMOMORPHISM = prove
 (`!M (H:int->bool) l.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> group_homomorphism
             (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l),
              subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H))
             (cohcarrier_conj_upper l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP;
               COHCARRIER_GAMMA0_UPPER_SUBGROUP; SUBGROUP_OF_INTER;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_IN_GAMMA_H; COHCARRIER_CONJ_UPPER_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Finite index.                                                             *)
(* FINITE_LEFT_COSETS_SUBGROUP_SUPERSET: if h SUBSET k are subgroups and h   *)
(* has finite index, the left cosets of k by the elements of any subset of   *)
(* the group are finitely many. COHCARRIER_GAMMA_H_UPPER_FINITE_INDEX: for   *)
(* M, l nonzero, Gamma_H(M) n Gamma^0(l) has finite index in Gamma_H(M), in  *)
(* the form of GROUP_COHOMOLOGY_CORESTRICTION_1, since it contains the       *)
(* principal congruence subgroup Gamma(l M)                                  *)
(* (INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT).                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_LEFT_COSETS_SUBGROUP_SUPERSET = prove
 (`!G h k (g:A->bool).
        h subgroup_of G /\ k subgroup_of G /\ h SUBSET k /\
        g SUBSET group_carrier G /\ FINITE(group_cosets G h)
        ==> FINITE {left_coset G x k | x IN g}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {left_coset G x h | x | x IN group_carrier(G:A group)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `h:A->bool`] CARD_EQ_LEFT_RIGHT_COSETS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP CARD_FINITE_CONG) THEN
    ASM_REWRITE_TAC[GSYM group_cosets];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\X. left_coset G (@y:A. y IN X) k)
                    {left_coset G x h | x |
                     x IN group_carrier(G:A group)}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `left_coset G x (h:A->bool)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  ABBREV_TAC `y = @y:A. y IN left_coset G x h` THEN
  SUBGOAL_THEN `(y:A) IN left_coset G x h` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN
    ASM_MESON_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN left_coset G x k /\ y IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:A) IN left_coset G x h` THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    ASM_SMT_TAC[SUBSET; GROUP_MUL; subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `k:A->bool`; `x:A`; `y:A`] LEFT_COSETS_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[IN_LEFT_COSET_SELF]);;

let COHCARRIER_GAMMA_H_UPPER_FINITE_INDEX = prove
 (`!M (H:int->bool) l.
        ~(M = 0) /\ ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring M)
        ==> FINITE
             {left_coset
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h M H)) g
                (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper l) |g|
              g IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h M H))}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LEFT_COSET_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `principal_congruence_subgroup (l * M)` THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
               SUBGROUP_OF_INTER; INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT;
               MULT_EQ_0; PRINCIPAL_CONGRUENCE_SUBGROUP;
               NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP]] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2; IN_INTER;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_COHCARRIER_GAMMA_H_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(&l * &M:int) divides c` THEN CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN `d rem &M = group_id(unit_group(integer_mod_ring M))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING; INT_REM_EQ] THEN
      UNDISCH_TAC `(d:int == &1) (mod (&l * &M))` THEN CONV_TAC INTEGER_RULE;
      ASM_MESON_TAC[subgroup_of]];
    UNDISCH_TAC `(&l * &M:int) divides b` THEN CONV_TAC INTEGER_RULE]);;
